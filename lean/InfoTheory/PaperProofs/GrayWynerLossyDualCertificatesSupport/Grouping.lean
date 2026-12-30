import Mathlib.Algebra.BigOperators.Field
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Splitting
import Mathlib.Analysis.Convex.Topology
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset
namespace Split
variable {X : Type} [Fintype X] {q : X → ℝ}

/-- Disintegrate the labels of a splitting under a deterministic map.
Even an empty fiber gets a normalized kernel, with outer weight zero. -/
theorem factor (s : Split q) {m : ℕ} (label : Fin s.n → Fin m) :
    ∃ (b : Fin m → ℝ) (v : Fin m → Fin s.n → ℝ),
      b ∈ simplex (Fin m) ∧ (∀ j, v j ∈ simplex (Fin s.n)) ∧
      ∀ j i, b j * v j i = if label i = j then s.w i else 0 := by
  let p := fun (j : Fin m) (i : Fin s.n) => if label i = j then s.w i else 0
  have hp (j i) : 0 ≤ p j i := by unfold p;split;exact s.weights.1 i;exact le_rfl
  let b := fun j => ∑ i, p j i
  have hb : b ∈ simplex (Fin m) := by
    refine ⟨fun j => sum_nonneg fun i _ => hp j i,?_⟩
    unfold b
    rw [sum_comm]
    simpa [p] using s.weights.2
  let v := fun j i => if b j = 0 then s.w i else p j i / b j
  refine ⟨b,v,hb,?_,?_⟩
  · intro j
    by_cases h : b j = 0
    · rw [show v j = s.w by ext i;simp [v,h]]
      exact s.weights
    refine ⟨fun i => ?_,?_⟩
    · simpa [v,h] using div_nonneg (hp j i) (hb.1 j)
    · simp only [v,h,ite_false,← sum_div]
      exact div_self h
  · intro j i
    change b j * v j i = p j i
    unfold v
    split
    next h =>
      rw [h,zero_mul]
      exact ((sum_eq_zero_iff_of_nonneg (fun i _ => hp j i)).mp h i (mem_univ _)).symm
    next h => exact mul_div_cancel₀ _ h

theorem group (s : Split q) {m : ℕ} (label : Fin s.n → Fin m) :
    ∃ (b : Fin m → ℝ) (r : Fin m → X → ℝ) (v : ∀ j, Split (r j)),
      b ∈ simplex (Fin m) ∧ (∑ j, b j • r j) = q ∧
      ∀ f : Fin m → (X → ℝ) → ℝ,
        (∑ j, b j * (v j).avg (f j)) = ∑ i, s.w i * f (label i) (s.r i) := by
  obtain ⟨b,w,hb,hw,he⟩ := s.factor label
  let r := fun j => ∑ i, w j i • s.r i
  let v : ∀ j, Split (r j) := fun j => ⟨s.n,w j,s.r,hw j,s.rows,rfl⟩
  have h (f : Fin m → (X → ℝ) → ℝ) :
      (∑ j, b j * (v j).avg (f j)) = ∑ i, s.w i * f (label i) (s.r i) := by
    simp only [v,avg,mul_sum,← mul_assoc,he,ite_mul,zero_mul]
    change (∑ j : Fin m, ∑ i : Fin s.n, if label i = j then s.w i * f j (s.r i) else 0) = _
    rw [sum_comm]
    simp
  refine ⟨b,r,v,hb,?_,h⟩
  ext x
  simpa [sum_apply,r,v,avg] using (h (fun _ p => p x)).trans (s.coordinate x)

end Split

open Lean in
run_cmd do
  for n in #[``Split.factor, ``Split.group] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
