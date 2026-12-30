import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.Basic

/-! Absolute convergence of the signed inverse and of the actual thinning
series. Apply to context matrices with the maximum row-sum norm. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {d t : ℝ} {Q : A}

def resolvent (t : ℝ) (Q : A) : A := ∑' k : ℕ, (t • Q) ^ k

theorem parameter_bound (hd : 0 ≤ d) (hd' : d < 1/4) (ht : t = -d/(1-d)) :
    |t| < 1/3 := by
  rw [ht, abs_div, abs_neg, abs_of_nonneg hd, abs_of_pos (by linarith : 0 < 1-d)]
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

theorem small_resolvent (ht : |t| < 1/3) (hq : ‖Q‖ ≤ 1) :
    Summable (fun k : ℕ => ‖(t • Q) ^ k‖) ∧
    resolvent t Q * (1 - t • Q) = 1 ∧ (1 - t • Q) * resolvent t Q = 1 ∧
    ‖resolvent t Q‖ ≤ 3/2 ∧ ‖signedStep t (resolvent t Q) Q‖ < 2 := by
  have htq : ‖t • Q‖ < 1/3 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans_lt ht
  have hx : ‖t • Q‖ < 1 := by linarith
  have hr : resolvent t Q * (1 - t • Q) = 1 := geom_series_mul_neg _ hx
  refine ⟨summable_norm_geometric_of_norm_lt_one hx, hr, mul_neg_geom_series _ hx, ?_⟩
  have hu : ‖resolvent t Q‖ ≤ 3/2 := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at hr
    have hh := norm_add_le (1 : A) (resolvent t Q * (t • Q))
    rw [← hr, norm_one] at hh
    have hb := (norm_mul_le (resolvent t Q) (t • Q)).trans
      (mul_le_mul_of_nonneg_left htq.le (norm_nonneg _))
    linarith
  refine ⟨hu, ?_⟩
  have hn : ‖1-t‖ < 4/3 := by
    have hh := norm_sub_le (1:ℝ) t
    rw [norm_one, Real.norm_eq_abs t] at hh
    linarith
  rw [signedStep, norm_smul]
  have hb := (norm_mul_le (resolvent t Q) Q).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hq).trans hu)
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (1-t))]

theorem gap_series (hd : 0 ≤ d) (hd' : d < 1/4) (ht : t = -d/(1-d)) (hq : ‖Q‖ ≤ 1) :
    let B := signedStep t (resolvent t Q) Q
    Summable (fun k : ℕ => ‖(d • B) ^ k‖) ∧ resolvent d B = 1 - t • Q := by
  let B := signedStep t (resolvent t Q) Q
  obtain ⟨_,hr,hl,_,hb⟩ := small_resolvent (parameter_bound hd hd' ht) hq
  have hx : ‖d • B‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    change d * ‖signedStep t (resolvent t Q) Q‖ < 1
    linarith [mul_le_mul_of_nonneg_left hb.le hd]
  refine ⟨summable_norm_geometric_of_norm_lt_one hx, ?_⟩
  have hh : (1 - d • B) * resolvent d B = 1 := mul_neg_geom_series _ hx
  rw [show 1 - d • B = resolvent t Q from resolvent_identity (by linarith) ht hr] at hh
  exact (left_inv_eq_right_inv hl hh).symm

open Lean in
run_cmd do
  for nm in #[``parameter_bound, ``small_resolvent, ``gap_series] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
