import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExitSlope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The area and symmetric influence inputs for the polynomial BEC decay argument. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set MeasureTheory
open scoped Topology

theorem area_ge_exit_rectangle {h : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc 0 1)
    (hf : Continuous h) (hm : MonotoneOn h (Icc 0 1))
    (hn : ∀ p ∈ Icc 0 1, 0 ≤ h p) :
    (1-b) * h b ≤ ∫ p in (0:ℝ)..1, h p := by
  have hpos : 0 ≤ ∫ p in (0:ℝ)..b, h p :=
    intervalIntegral.integral_nonneg hb.1 (fun p hp => hn p ⟨hp.1, hp.2.trans hb.2⟩)
  have hline : (∫ _ in b..(1:ℝ), h b) ≤ ∫ p in b..1, h p :=
    intervalIntegral.integral_mono_on hb.2 (continuous_const.intervalIntegrable b 1)
      (hf.intervalIntegrable b 1) (fun p hp => hm hb ⟨hb.1.trans hp.1, hp.2⟩ hp.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hline
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b 1)]
  linarith

/-- The analytic part of polynomial BEC decay. The assumed area equality
is the EXIT area theorem, and the influence premise is the symmetric
variance inequality with total influence replaced by the Russo derivative. -/
theorem polynomial_exit_decay {N : ℕ → ℕ} {h : ℕ → ℝ → ℝ}
    {R : ℝ} (hR : R ∈ Ioo 0 1) (hN : Tendsto N atTop atTop)
    (hArea : Tendsto (fun m => ∫ p in (0:ℝ)..1, h m p) atTop (𝓝 R))
    (hdiff : ∀ m, Differentiable ℝ (h m))
    (hmono : ∀ m, MonotoneOn (h m) (Icc 0 1))
    (hrange : ∀ m, ∀ p ∈ Icc (0:ℝ) 1, h m p ∈ Icc 0 1)
    {K : ℝ} (hK : 0 < K)
    (hinf : ∀ m, ∀ p ∈ Ioo (0:ℝ) 1, h m p ∈ Ioo 0 1 →
      0 < deriv (h m) p ∧ deriv (h m) p ≤ (N m : ℝ) - 1 ∧
      h m p * (1 - h m p) * (1 + Real.log (((N m : ℝ)-1) / deriv (h m) p) / 2)
        ≤ 2 * K * deriv (h m) p)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 (1-R)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop, ε₀ * h m ε₀ ≤ (N m : ℝ) ^ (-δ) := by
  let b := (ε₀ + 1 - R)/2
  have hlb : ε₀ < b := by dsimp [b]; linarith [hε₀.2]
  have hb1 : b < 1 - R := by dsimp [b]; linarith [hε₀.2]
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨by linarith [hε₀.1], by linarith [hR.1]⟩
  let η := (1-b-R)/(2*(1-b))
  have hbpos : 0 < 1-b := by linarith [hR.1]
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hη1 : η ≤ 1 := by
    dsimp [η]
    apply (div_le_iff₀ (show 0 < 2*(1-b) by positivity)).2
    linarith [hR.1]
  let α := exitSlopeConstant K * η * (b-ε₀)
  have hα : 0 < α :=
    mul_pos (mul_pos (exitSlopeConstant_pos hK) hη) (sub_pos.mpr hlb)
  refine ⟨α/2, half_pos hα, ?_⟩
  have hAreabound : ∀ᶠ m in atTop, (∫ p in (0:ℝ)..1, h m p) ≤ (R+1-b)/2 :=
    hArea.eventually (eventually_le_nhds (by linarith : R < (R+1-b)/2))
  filter_upwards [hAreabound, hN.eventually_ge_atTop 4] with m hm h4
  let M : ℝ := (N m : ℝ) - 1
  have h4' : (4 : ℝ) ≤ N m := by exact_mod_cast h4
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hbarea := area_ge_exit_rectangle hb (hdiff m).continuous (hmono m)
    (fun p hp => (hrange m p hp).1)
  have hcap : h m b ≤ 1 - η := by
    have hηeq : (1-b) * (1-η) = (R+1-b)/2 := by
      dsimp [η]
      field_simp [hbpos.ne'] <;> ring
    exact (mul_le_mul_iff_right₀ hbpos).1 ((hbarea.trans hm).trans_eq hηeq.symm)
  have hi p (hp : p ∈ Icc ε₀ b) : p ∈ Ioo (0:ℝ) 1 :=
    ⟨hε₀.1.trans_le hp.1, hp.2.trans_lt (by linarith [hR.1])⟩
  have hconf p (hp : p ∈ Icc ε₀ b) : h m p ∈ Icc 0 (1-η) :=
    ⟨(hrange m p (Ioo_subset_Icc_self (hi p hp))).1,
      (hmono m (Ioo_subset_Icc_self (hi p hp)) hb hp.2).trans hcap⟩
  have hbound p (hp : p ∈ Icc ε₀ b) :
      (exitSlopeConstant K * Real.log M) * (h m p * (1-h m p)) ≤ deriv (h m) p := by
    have hpm := hi p hp
    have hg := hconf p hp
    by_cases hp0 : h m p = 0
    · rw [hp0, zero_mul, mul_zero]
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hpm.1 hpm.2)]
      exact (hmono m).derivWithin_nonneg
    · have hhp : 0 < h m p := lt_of_le_of_ne hg.1 (Ne.symm hp0)
      have hhp' : h m p < 1 := hg.2.trans_lt (by linarith)
      obtain ⟨hI, hIM, ht⟩ := hinf m p hpm ⟨hhp, hhp'⟩
      exact symmetric_influence_slope hK hM hI hIM hhp.le hhp'.le ht
  have hh := exit_power_decay hlb.le hM (exitSlopeConstant_pos hK).le hη.le hη1
    (fun p _ => hdiff m p) hconf hbound
  have hroot : Real.sqrt (N m : ℝ) ≤ M := by
    have hNm : 0 ≤ (N m : ℝ) := by positivity
    have hN2 : 0 ≤ ((N m : ℝ) - 4) ^ 2 := sq_nonneg _
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · dsimp [M]
      nlinarith
  calc
    _ ≤ h m ε₀ := by
      have hε₀1 : ε₀ ≤ 1 := by linarith [hε₀.2, hR.1]
      simpa using mul_le_mul_of_nonneg_right hε₀1 (hconf ε₀ ⟨le_rfl, hlb.le⟩).1
    _ ≤ M ^ (-α) := hh
    _ ≤ (Real.sqrt (N m : ℝ)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) h4')) hroot (neg_nonpos.mpr hα.le)
    _ = (N m : ℝ) ^ (-(α/2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring

open Lean in
run_cmd do
  for name in #[``area_ge_exit_rectangle, ``polynomial_exit_decay] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
