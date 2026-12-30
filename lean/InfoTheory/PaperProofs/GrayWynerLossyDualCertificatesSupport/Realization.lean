import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Posterior
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset
variable {X : Type} [Fintype X] {q : X → ℝ}

namespace Split

/-- Realize a posterior splitting as an encoder even at zero-probability inputs. -/
def encoder (s : Split q) (x : X) (i : Fin s.n) :=
  if q x = 0 then s.w i else s.w i * s.r i x / q x

theorem encoder_simplex (s : Split q) (x : X) : s.encoder x ∈ simplex (Fin s.n) := by
  by_cases h : q x = 0
  · rw [show s.encoder x = s.w by funext i; simp [encoder,h]]
    exact s.weights
  · refine ⟨fun i => ?_,?_⟩
    · simpa [encoder,h] using div_nonneg (mul_nonneg (s.weights.1 i) ((s.rows i).1 x))
        (s.own.1 x)
    · simp only [encoder,h,ite_false,← sum_div,s.coordinate,div_self h]

theorem encoder_joint (s : Split q) (x : X) (i : Fin s.n) :
    q x * s.encoder x i = s.w i * s.r i x := by
  unfold encoder
  split
  next h =>
    rw [h,zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (s.weights.1 j)
      ((s.rows j).1 x))).mp ((s.coordinate x).trans h) i (mem_univ _)).symm
  next h => exact mul_div_cancel₀ _ h

/-- Disintegrate any finite joint law with source marginal q.
For a null label, use the prior as its posterior. -/
theorem disintegrate (hq : q ∈ simplex X) {n : ℕ} (p : Fin n → X → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ x, ∑ i, p i x = q x) :
    ∃ (w : Fin n → ℝ) (r : Fin n → X → ℝ),
      w ∈ simplex (Fin n) ∧ (∀ i, r i ∈ simplex X) ∧
      (∑ i, w i • r i) = q ∧ (∀ i x, w i * r i x = p i x) := by
  let w := fun i => ∑ x, p i x
  have hw : w ∈ simplex (Fin n) := by
    refine ⟨fun i => sum_nonneg (fun x _ => hp i x),?_⟩
    unfold w
    rw [sum_comm]
    simp only [hm]
    exact hq.2
  let r := fun i x => if w i = 0 then q x else p i x / w i
  have hr (i) : r i ∈ simplex X := by
    by_cases h : w i = 0
    · simpa [r,h] using hq
    refine ⟨fun x => ?_,?_⟩
    · simpa [r,h] using div_nonneg (hp i x) (hw.1 i)
    · simp only [r,h,ite_false,← sum_div]
      exact div_self h
  have he (i x) : w i * r i x = p i x := by
    unfold r
    split
    next h =>
      rw [h,zero_mul]
      exact ((sum_eq_zero_iff_of_nonneg (fun y _ => hp i y)).mp h x (mem_univ _)).symm
    next h => exact mul_div_cancel₀ _ h
  refine ⟨w,r,hw,hr,?_,he⟩
  ext x
  rw [Finset.sum_apply]
  exact (sum_congr rfl (fun i _ => he i x)).trans (hm x)

end Split

open Lean in
run_cmd do
  for n in #[``Split.encoder_simplex, ``Split.encoder_joint, ``Split.disintegrate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
