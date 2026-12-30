import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

namespace Support
open Finset
variable {J : Type} [Fintype J] {n : ℕ}

/-- A linear dependence on probability vectors is automatically affine.
Choose its sign to make the objective decrease when we subtract it. -/
theorem direction (v : Fin n → J → ℝ) (cost : Fin n → ℝ)
    (mass : (J → ℝ) →ₗ[ℝ] ℝ) (h : ∀ i, mass (v i) = 1)
    (hn : Fintype.card J < n) :
    ∃ g : Fin n → ℝ, (∑ i, g i • v i) = 0 ∧ (∑ i, g i) = 0 ∧
      0 ≤ ∑ i, g i * cost i ∧ ∃ i, 0 < g i := by
  have hd : ¬LinearIndependent ℝ v := by
    intro hl
    exact hn.not_ge (by simpa using hl.fintype_card_le_finrank)
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  have hs : ∑ j, g j = 0 := by
    simpa [map_sum,map_smul,h] using congrArg mass hg
  have pos (f : Fin n → ℝ) (hf : ∑ j, f j = 0) (hi' : f i ≠ 0) : ∃ j, 0 < f j := by
    obtain ⟨j,_,hj⟩ := exists_pos_of_sum_zero_of_exists_nonzero f hf ⟨i,mem_univ _,hi'⟩
    exact ⟨j,hj⟩
  rcases le_total 0 (∑ j, g j * cost j) with hle|hle
  · exact ⟨g,hg,hs,hle,pos g hs hi⟩
  · have hs' : ∑ j, -g j = 0 := by rw [sum_neg_distrib,hs,neg_zero]
    refine ⟨fun j => -g j,?_,hs',?_,pos _ hs' (neg_ne_zero.mpr hi)⟩
    · simp [neg_smul,sum_neg_distrib,hg]
    · simpa only [neg_mul,sum_neg_distrib,neg_nonneg] using hle

theorem descend (v : Fin n → J → ℝ) (cost w : Fin n → ℝ)
    (mass : (J → ℝ) →ₗ[ℝ] ℝ) (h : ∀ i, mass (v i) = 1)
    (hn : Fintype.card J < n) (hw : w ∈ stdSimplex ℝ (Fin n)) :
    ∃ k ∈ stdSimplex ℝ (Fin n), (∑ i, k i • v i) = (∑ i, w i • v i) ∧
      (∑ i, k i * cost i) ≤ (∑ i, w i * cost i) ∧ ∃ i, k i = 0 := by
  classical
  obtain ⟨g,hg,hs,hc,i,hi⟩ := direction v cost mass h hn
  let s := univ.filter fun j => 0 < g j
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image (fun j => w j / g j)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hp := (mem_filter.mp ha).2
  let t := w a / g a
  have ht : 0 ≤ t := div_nonneg (hw.1 a) hp.le
  refine ⟨fun j => w j - t * g j,⟨?_,?_⟩,?_,?_,a,?_⟩
  · intro j
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (g j) with hj|hj
    · exact (le_div_iff₀ hj).mp (hmin _ (mem_filter.mpr ⟨mem_univ _,hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hj).trans (hw.1 j)
  · rw [sum_sub_distrib,← mul_sum,hs,hw.2,mul_zero,sub_zero]
  · simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hg,smul_zero,sub_zero]
  · simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    exact sub_le_self _ (mul_nonneg ht hc)
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
end Support

open Lean in
run_cmd do
  for n in #[``Support.direction, ``Support.descend] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
