import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedScore

namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {I A : Type} [Fintype A] [Fintype I] {m : ℕ}

/-- Enumerated order breaks ties deterministically. -/
def pick (f : A → ℕ) (z : A) : List A → A
  | [] => z
  | a::l => pick f (if f a < f z then a else z) l

lemma pick_min (f : A → ℕ) (z : A) (l : List A) :
    f (pick f z l) ≤ f z ∧ ∀ a ∈ l, f (pick f z l) ≤ f a := by
  induction l generalizing z with
  | nil => simp [pick]
  | cons a l ih =>
    rw [pick]
    let b := if f a < f z then a else z
    have h₁ : f b ≤ f z := by unfold b; split <;> omega
    have h₂ : f b ≤ f a := by unfold b; split <;> omega
    have hh := ih b
    exact ⟨hh.1.trans h₁,fun x hx => (List.mem_cons.mp hx).elim
      (fun h => h.symm ▸ hh.1.trans h₂) (fun h => hh.2 x h)⟩

variable (T : Tests m I A) (z : A) (l : List A)

def step (r : Fin m → A) (k : Fin m) : Fin m → A :=
  Function.update r k (pick (fun a => score T (Function.update r k a) (k.val+1)) z l)

def sweep : ℕ → (Fin m → A)
  | 0 => fun _ => z
  | k+1 =>
    let r := sweep k
    if h : k < m then step T z l r ⟨k,h⟩ else r

lemma step_bound (hl : ∀ a, a ∈ l) (r : Fin m → A) (k : Fin m) :
    Fintype.card A * score T (step T z l r k) (k.val+1) ≤ score T r k.val := by
  let f := fun a => score T (Function.update r k a) (k.val+1)
  have h : ∑ _a : A, f (pick f z l) ≤ ∑ a, f a :=
    Finset.sum_le_sum fun a _ => (pick_min f z l).2 a (hl a)
  rw [← score_step T r k]
  simpa [step,f] using h

lemma sweep_bound (hl : ∀ a, a ∈ l) (k : ℕ) (hk : k ≤ m) :
    Fintype.card A ^ k * score T (sweep T z l k) k ≤ ∑ i, T.count i ^ m := by
  induction k with
  | zero => simp [score_zero]
  | succ k ih =>
    have he : k < m := hk
    let r := sweep T z l k
    rw [sweep,dif_pos he,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (step_bound T z l hl r ⟨k,he⟩)).trans (ih he.le)

theorem avoid (hl : ∀ a, a ∈ l) (h : (∑ i, T.count i ^ m) < Fintype.card A ^ m) :
    ∀ i, ¬ ∀ j, T.hit i j (sweep T z l m j) := by
  apply terminal
  by_contra! hbad
  have h₁ := Nat.mul_le_mul_left (Fintype.card A ^ m) hbad
  rw [mul_one] at h₁
  exact h.not_ge (h₁.trans (sweep_bound T z l hl m le_rfl))


open Lean in
run_cmd do
  for n in #[``pick_min, ``step_bound, ``sweep_bound, ``avoid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
