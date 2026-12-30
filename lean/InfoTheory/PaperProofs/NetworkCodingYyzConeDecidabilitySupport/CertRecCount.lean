import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecGraph
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

open Finset

def copies (n : ℕ) (R : ℕ → ℕ → Prop) (i : ℕ) : ℕ :=
  ∑ j ∈ range n, if R i j then 1 else 0

def product (n : ℕ) (R : ℕ → ℕ → Prop) := ∏ i ∈ range n, copies n R i

def better (n a b : ℕ) (R S : ℕ → ℕ → Prop) :=
  2^(a*n) * (product n R * product n S)^b <
    (n^n * product n (fun i j => R i j ∧ S i j))^b

abbrev PR (R : α → ℕ → ℕ → Prop) :=
  PrimrecPred (fun z : (α × ℕ) × ℕ => R z.1.1 z.1.2 z.2)

lemma prim_range {n : α → ℕ} (hn : Primrec n)
    (f : α → ℕ → ℕ) {z : ℕ} {op : ℕ → ℕ → ℕ} (hop : Primrec₂ op)
    {g : α → ℕ → ℕ} (hg : Primrec₂ g)
    (h0 : ∀ x, f x 0 = z) (hs : ∀ x k, f x (k+1) = op (f x k) (g x k)) :
    Primrec fun x => f x (n x) := by
  have h : Primrec₂ (fun (x : α) (p : ℕ × ℕ) => op p.2 (g x p.1)) :=
    (hop.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine ((Primrec.nat_rec (Primrec.const z) h).comp Primrec.id hn).of_eq fun x => ?_
  induction n x with
  | zero => exact (h0 x).symm
  | succ k ih => rw [hs,← ih]; rfl

lemma prim_product {n : α → ℕ} {R : α → ℕ → ℕ → Prop} (hn : Primrec n) (hR : PR R) :
    Primrec (fun x => product (n x) (R x)) := by
  have hm : Primrec₂ (fun x => copies (n x) (R x)) := by
    have h : PrimrecPred (fun z : (α × ℕ) × ℕ => R z.1.1 z.1.2 z.2) := hR
    exact (prim_range (hn.comp Primrec.fst)
      (fun z k => copies k (R z.1) z.2) (z := 0) Primrec.nat_add
      (Primrec.ite h (Primrec.const 1) (Primrec.const 0)).to₂
      (by simp [copies]) (by intros; exact sum_range_succ _ _)).to₂
  exact prim_range hn (fun x k => ∏ i ∈ range k, copies (n x) (R x) i)
    (z := 1) Primrec.nat_mul hm (by simp) (by intros; exact prod_range_succ _ _)

lemma prim_better {n a b : α → ℕ} {R S : α → ℕ → ℕ → Prop}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) (hR : PR R) (hS : PR S) :
    PrimrecPred fun x => better (n x) (a x) (b x) (R x) (S x) := by
  have h : PR (fun x i j => R x i j ∧ S x i j) := PrimrecPred.and hR hS
  exact Primrec.nat_lt.comp
    (Primrec.nat_mul.comp (power.comp (Primrec.const 2) (Primrec.nat_mul.comp ha hn))
      (power.comp (Primrec.nat_mul.comp (prim_product hn hR) (prim_product hn hS)) hb))
    (power.comp (Primrec.nat_mul.comp (power.comp hn hn) (prim_product hn h)) hb)

variable {n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq Y] [DecidableEq Z]

theorem product_eq (e : Fin n ≃ X) (f : X → Y) {R : ℕ → ℕ → Prop}
    (h : ∀ i j : Fin n, R i.val j.val ↔ f (e j) = f (e i)) :
    product n R = weight f := by
  rw [product,← Fin.prod_univ_eq_prod_range,weight,← e.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  rw [copies,← Fin.sum_univ_eq_sum_range]
  trans ∑ x : X, if f x = f (e i) then 1 else 0
  · rw [← e.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : f (e j) = f (e i)
    · simp [he,(h i j).mpr he]
    simp [he,mt (h i j).mp he]
  simp [Cert.multiplicity]

theorem better_iff (e : Fin n ≃ X) (f : X → Y) (g : X → Z) (a b : ℕ)
    {R S : ℕ → ℕ → Prop}
    (hR : ∀ i j : Fin n, R i.val j.val ↔ f (e j) = f (e i))
    (hS : ∀ i j : Fin n, S i.val j.val ↔ g (e j) = g (e i)) :
    better n a b R S ↔ strict f g a b = true := by
  have h : ∀ i j : Fin n, R i.val j.val ∧ S i.val j.val ↔
      (f (e j),g (e j)) = (f (e i),g (e i)) := by
    intro i j; simp only [Prod.mk.injEq,hR i j,hS i j]
  have he : Fintype.card X = n := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  unfold better strict
  rw [decide_eq_true_eq,he,product_eq e f hR,product_eq e g hS,
    product_eq e (fun x => (f x,g x)) h]

open Lean in
run_cmd do
  for n in #[``copies, ``product, ``better, ``PR, ``prim_range, ``prim_product, ``prim_better, ``product_eq, ``better_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
