import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSBase
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

def Closed (A : Finset (Fin K → F)) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ c : F, x + c • (y-z) ∈ A

lemma affine (γ : F) (x y z : Fin K → F) (c : F) (i : Fin N) :
    folded γ K W N (x + c • (y-z)) i =
      folded γ K W N x i + c • (folded γ K W N y i - folded γ K W N z i) := by
  funext j
  simp only [folded, eval_poly, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, sub_mul, mul_assoc, sum_add_distrib, sum_sub_distrib, mul_sum, mul_sub]

lemma fiber_closed {A : Finset (Fin K → F)} (ha : Closed A) (γ : F) (i : Fin N)
    (b : Fin W → F) : Closed (A.filter (fun p => folded γ K W N p i = b)) := by
  intro x hx y hy z hz c
  simp only [mem_filter] at *
  exact ⟨ha x hx.1 y hy.1 z hz.1 c,by rw [affine,hx.2,hy.2,hz.2,sub_self,smul_zero,add_zero]⟩

lemma fiber_card [Fintype F] {A : Finset (Fin K → F)} (ha : Closed A)
    {γ : F} {i : Fin N} {y z : Fin K → F} (hy : y ∈ A) (hz : z ∈ A)
    (hne : folded γ K W N y i ≠ folded γ K W N z i) (b : Fin W → F) {d : ℕ}
    (hc : A.card ≤ Fintype.card F^(d+1)) :
    (A.filter (fun p => folded γ K W N p i = b)).card ≤ Fintype.card F^d := by
  let T := A.filter (fun p => folded γ K W N p i = b)
  let L : (Fin K → F) × F → Fin K → F := fun a => a.1 + a.2 • (y-z)
  have hl : (T ×ˢ (univ : Finset F)).card ≤ A.card := by
    apply card_le_card_of_injOn L
    · rintro ⟨x,c⟩ hx
      exact ha x (mem_filter.mp (mem_product.mp hx).1).1 y hy z hz c
    rintro ⟨x,c⟩ hx ⟨v,e⟩ hv he
    change x + c • (y-z) = v + e • (y-z) at he
    have h := congrArg (fun p => folded γ K W N p i) he
    rw [affine,affine,(mem_filter.mp (mem_product.mp hx).1).2,
      (mem_filter.mp (mem_product.mp hv).1).2] at h
    have heq := smul_left_injective F (sub_ne_zero.mpr hne) (add_left_cancel h)
    subst e
    exact Prod.ext (add_right_cancel he) rfl
  rw [card_product, card_univ] at hl
  rw [pow_succ] at hc
  exact le_of_mul_le_mul_right (hl.trans hc) Fintype.card_pos

lemma incidences {γ : F} (S : Fin N → Finset (Fin W → F)) (B : Finset (Fin K → F)) :
    ∑ p ∈ B, (Pass.agree (folded γ K W N p) S : ℝ) =
    ∑ i, ((B.filter (fun p => folded γ K W N p i ∈ S i)).card:ℝ) := by
  simp only [Pass.agree,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  split_ifs <;> rfl

lemma by_value {γ : F} (S : Fin N → Finset (Fin W → F)) (B : Finset (Fin K → F))
    (i : Fin N) :
      (B.filter (fun p => folded γ K W N p i ∈ S i)).card =
      ∑ b ∈ S i, (B.filter (fun p => folded γ K W N p i = b)).card := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo (fun p => folded γ K W N p i)
      (B.filter (fun p => folded γ K W N p i ∈ S i)) (S i) from
        fun _ h => (mem_filter.mp h).2)]
    refine sum_congr rfl fun b hb => congrArg Finset.card ?_
    ext p
    simp only [mem_filter]
    grind
open Lean in
run_cmd do
  for n in #[``Closed, ``affine, ``fiber_closed, ``fiber_card, ``incidences, ``by_value] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
