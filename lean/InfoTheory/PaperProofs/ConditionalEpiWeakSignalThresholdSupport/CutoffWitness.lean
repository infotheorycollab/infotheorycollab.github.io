import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CutoffLaw
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PositiveTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real Potential Weak Ent CR
open scoped RealInnerProductSpace ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P W : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure W]

def supNorm {F : Type*} [NormedAddCommGroup F] (f : E → F) :=
  sSup (Set.range fun x => ‖f x‖)

theorem norm_le_supNorm {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (hs : HasCompactSupport f) (x : E) :
    ‖f x‖ ≤ supNorm f := by
  have hc := (hs.isCompact_range hf).image continuous_norm
  have hb : BddAbove (Set.range fun x => ‖f x‖) := by
    have h := hc.bddAbove
    rw [← Set.range_comp] at h
    exact h
  exact le_csSup hb (Set.mem_range_self x)

theorem objective_positive_test_norms {C : E →L[ℝ] E} (hc : C.IsPositive) {φ : E → E}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hobj : 0 < objective Q C φ) :
    0 < supNorm φ ∧ 0 < supNorm (fderiv ℝ φ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hpos : ∃ x, fderiv ℝ φ x ≠ 0 := by
    classical
    by_contra! hzero
    have hle : objective Q C φ ≤ 0 := by
      apply integral_nonpos
      intro x
      show 2 * traceTerm C φ x - ⟪φ x, C (φ x)⟫ ≤ 0
      have h0 : traceTerm C φ x = 0 := by simp [traceTerm, hzero x]
      rw [h0, mul_zero, zero_sub]
      exact neg_nonpos.mpr (hc.inner_nonneg_right _)
    exact (not_lt_of_ge hle) hobj
  obtain ⟨x,hx⟩ := hpos
  have hnonzero : ∃ y, φ y ≠ 0 := by
    classical
    by_contra! hz
    have he : φ = 0 := funext hz
    exact hx (by rw [he]; simp)
  obtain ⟨y,hy⟩ := hnonzero
  exact ⟨(norm_pos_iff.mpr hy).trans_le (norm_le_supNorm hφ.continuous hs y),
    (norm_pos_iff.mpr hx).trans_le (norm_le_supNorm hD.continuous (hs.fderiv ℝ) x)⟩

theorem moment_positive_of_trace {C : E →L[ℝ] E} (hC : Moments W C)
    (ht : 0 < LinearMap.trace ℝ E C.toLinearMap)
    {p : ℝ} (hp : 0 < p) (hM : Integrable (fun x => ‖x‖^p) W) :
    0 < moment W p := by
  by_contra! hn
  have hz : moment W p = 0 := hn.antisymm (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _)
  have hAE := (integral_eq_zero_iff_of_nonneg (fun _ => rpow_nonneg (norm_nonneg _) _) hM).mp hz
  have hsq : (∫ x, ‖x‖^2 ∂W) = 0 := by
    rw [show (0:ℝ) = ∫ _x : E, (0:ℝ) ∂W by simp]
    apply integral_congr_ae
    filter_upwards [hAE] with x hx
    have hx' : ‖x‖ = 0 := by
      by_contra hne
      exact (rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hx
    simp [hx']
  rw [hC.total] at hsq
  exact ht.ne' hsq

theorem positive_rateK {p B D H : ℝ} (hB : 0 < B) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    0 < rateK p B D H := by
  unfold rateK coeff
  have h₁ := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hD)
    (rpow_nonneg (by positivity : 0 ≤ 2 * B) (p-2))
  have h₂ := mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) (mul_nonneg
    (rpow_nonneg (by positivity : 0 ≤ 2 * D) (3-p)) (rpow_nonneg (by positivity : 0 ≤ H/2) (p-2)))
  have h₃ : 0 < (2:ℝ)^p * exp 1 / 3 * B^p := by positivity
  exact add_pos_of_nonneg_of_pos (add_nonneg h₁ h₂) h₃

theorem cutoff_for_tests {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hq : finiteLaw Q) (hp : finiteLaw P) (hw : finiteLaw W)
    (hC : Moments (center W) S.toLinearMap.toContinuousLinearMap)
    (ht : 0 < LinearMap.trace ℝ E S.toLinearMap)
    {V : E → ℝ} (hV : Law V Q) {A : E →L[ℝ] E} (hA : Upper V A)
    {p : ℝ} (hp₂ : 2 < p) (hp₃ : p ≤ 3)
    (hpM : Integrable (fun x => ‖x‖^p) (center W))
    {φ ψ : E → E} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hsφ : HasCompactSupport φ) (hsψ : HasCompactSupport ψ)
    (hx : 0 < objective Q S.toLinearMap.toContinuousLinearMap φ)
    (hy : 0 < objective P S.toLinearMap.toContinuousLinearMap ψ) :
    let C := S.toLinearMap.toContinuousLinearMap
    let τ := LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap)
    let δ := power Q * power P *
      ((objective Q C φ + objective P C ψ)/finrank ℝ E) - power W * power (Q ∗ P)
    let B₁ := supNorm φ
    let B₂ := supNorm ψ
    let D₁ := supNorm (fderiv ℝ φ)
    let D₂ := supNorm (fderiv ℝ ψ)
    let H₁ := supNorm (fderiv ℝ (fderiv ℝ φ))
    let H₂ := supNorm (fderiv ℝ (fderiv ℝ ψ))
    let A₁ := (rateK p B₁ D₁ H₁ + rateK p B₂ D₂ H₂) * moment (center W) p
    let A₂ := 2*(B₁*D₁+B₂*D₂)*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap)
    let t₀ := cutoff (finrank ℝ E) τ (power Q * power P) (power W * power (Q ∗ P)) A₁ A₂ p δ
    0 < δ → 0 < t₀ ∧ ∀ t > 0, t ≤ t₀ → δ/4 ≤ commonGap Q P W t := by
  let C := S.toLinearMap.toContinuousLinearMap
  have hCpos : C.IsPositive := C.isPositive_toLinearMap_iff.mpr hs
  have hn : C ≠ 0 := positive_equiv_ne_zero S
  obtain ⟨hB₁,hD₁⟩ := objective_positive_test_norms hCpos hφ hsφ hx
  obtain ⟨hB₂,hD₂⟩ := objective_positive_test_norms hCpos hψ hsψ hy
  have hφ' : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hψ' : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hφ'' : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) := hφ'.fderiv_right (by simp)
  have hψ'' : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) := hψ'.fderiv_right (by simp)
  have hH₁ := norm_le_supNorm hφ''.continuous ((hsφ.fderiv ℝ).fderiv ℝ)
  have hH₂ := norm_le_supNorm hψ''.continuous ((hsψ.fderiv ℝ).fderiv ℝ)
  have he₁ := positive_rateK (p := p) hB₁ hD₁.le ((norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hH₁ 0))
  have he₂ := positive_rateK (p := p) hB₂ hD₂.le ((norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (hH₂ 0))
  have hA₁ := mul_pos (add_pos he₁ he₂) (moment_positive_of_trace hC ht (by linarith) hpM)
  have hA₂ := mul_pos (mul_pos (mul_pos (by norm_num : 0 < (2:ℝ))
    (add_pos (mul_pos hB₁ hD₁) (mul_pos hB₂ hD₂))) (norm_pos_iff.mpr hn)) (sqrt_pos.mpr ht)
  exact explicit_cutoff_law hq hp hw hC hCpos hn hV hA hp₂ hp₃ hpM hφ hψ hB₁ hB₂
    (norm_le_supNorm hφ.continuous hsφ) (norm_le_supNorm hψ.continuous hsψ)
    (norm_le_supNorm hφ'.continuous (hsφ.fderiv ℝ)) (norm_le_supNorm hψ'.continuous (hsψ.fderiv ℝ))
    hH₁ hH₂ hA₁ hA₂

open Lean in
run_cmd do
  for n in #[``norm_le_supNorm, ``objective_positive_test_norms, ``moment_positive_of_trace,
      ``positive_rateK, ``cutoff_for_tests] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
