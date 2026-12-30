import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Filter Topology Real

noncomputable def scale (d ρ : ℝ) := (d*ρ^2)^(1/5:ℝ)
noncomputable def block (d ρ : ℝ) := 1/(scale d ρ*ρ^2)
noncomputable def runLength (d ρ : ℝ) := scale d ρ/ρ^2
noncomputable def displacement (d ρ : ℝ) := √(d*block d ρ)

theorem scale_pow {d ρ : ℝ} (hd : 0 < d) :
    scale d ρ ^ 5 = d*ρ^2 := by
  simpa [scale, one_div] using Real.rpow_inv_natCast_pow
    (show 0 ≤ d*ρ^2 by positivity) (show (5:ℕ) ≠ 0 by decide)

theorem displacement_eq {d ρ : ℝ} (hd : 0 < d) (hr : 0 < ρ) :
    displacement d ρ = scale d ρ ^ 2 / ρ^2 := by
  have ht : 0 < scale d ρ := by unfold scale; positivity
  unfold displacement block
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  field_simp
  linarith [scale_pow (ρ := ρ) hd]

theorem displacement_ratio {d ρ : ℝ} (hd : 0 < d) (hr : 0 < ρ) :
    displacement d ρ = (d/ρ^3)^(2/5:ℝ) := by
  rw [displacement_eq hd hr]
  unfold scale
  rw [Real.mul_rpow hd.le (sq_nonneg _), ← Real.rpow_natCast_mul hr.le,
    mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hr.le,
    Real.div_rpow hd.le (by positivity), ← Real.rpow_natCast_mul hr.le]
  norm_num
  rw [
    show ρ^2 = ρ^(4/5:ℝ)*ρ^(6/5:ℝ) by
      rw [← Real.rpow_add hr, show (4/5:ℝ)+6/5 = (2:ℕ) by norm_num, Real.rpow_natCast]]
  field_simp

theorem scales_exact {d ρ : ℝ} (hd : 0 < d) (hr : 0 < ρ) :
    displacement d ρ / runLength d ρ = scale d ρ ∧
    runLength d ρ / block d ρ = scale d ρ^2 ∧
    ρ^2 * displacement d ρ = runLength d ρ / block d ρ ∧
    ρ^4 * block d ρ * runLength d ρ = 1 ∧
    1 / block d ρ = d^(1/5:ℝ)*ρ^(12/5:ℝ) := by
  have ht : 0 < scale d ρ := by unfold scale; positivity
  rw [displacement_eq hd hr]
  unfold runLength block
  refine ⟨by field_simp, by field_simp, by field_simp, by field_simp, ?_⟩
  unfold scale
  rw [one_div_one_div, Real.mul_rpow hd.le (sq_nonneg _), ← Real.rpow_natCast_mul hr.le,
    mul_assoc, ← Real.rpow_natCast (x := ρ) (n := 2), ← Real.rpow_add hr]
  norm_num

theorem scales_tendsto {ι : Type*} {l : Filter ι} {d ρ : ι → ℝ}
    (hh : ∀ᶠ i in l, 0 < d i ∧ d i < 1 ∧ 0 < ρ i)
    (hr : Tendsto ρ l (𝓝 0)) (hd : Tendsto (fun i => d i/ρ i^3) l atTop) :
    Tendsto (fun i => scale (d i) (ρ i)) l (𝓝 0) ∧
    Tendsto (fun i => displacement (d i) (ρ i)) l atTop ∧
    Tendsto (fun i => runLength (d i) (ρ i)) l atTop ∧
    Tendsto (fun i => block (d i) (ρ i)) l atTop := by
  have h0 : Tendsto (fun i => d i*ρ i^2) l (𝓝 0) := by
    refine squeeze_zero' (hh.mono fun i hi => mul_nonneg hi.1.le (sq_nonneg _))
      (hh.mono fun i hi => mul_le_of_le_one_left (sq_nonneg _) hi.2.1.le) ?_
    simpa using hr.pow 2
  have ht := h0.rpow_const_nhds_zero (show (0:ℝ) < 1/5 by norm_num)
  have hw : Tendsto (fun i => displacement (d i) (ρ i)) l atTop :=
    ((tendsto_rpow_atTop (show (0:ℝ) < 2/5 by norm_num)).comp hd).congr'
      (hh.mono fun i hi => (displacement_ratio hi.1 hi.2.2).symm)
  refine ⟨ht, hw, ?_, ?_⟩
  · apply tendsto_atTop_mono' l _ hw
    filter_upwards [hh, ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hti
    rw [displacement_eq hi.1 hi.2.2]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    change scale (d i) (ρ i) < 1 at hti
    have hp : 0 < scale (d i) (ρ i) := by
      have := hi.1
      have := hi.2.2
      unfold scale
      positivity
    nlinarith
  · apply tendsto_atTop_mono' l _ hw
    filter_upwards [hh, ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hti
    rw [displacement_eq hi.1 hi.2.2]
    change scale (d i) (ρ i) < 1 at hti
    have hp : 0 < scale (d i) (ρ i) := by
      have := hi.1
      have := hi.2.2
      unfold scale
      positivity
    have hri := hi.2.2
    unfold block
    field_simp
    nlinarith [pow_le_one₀ hp.le hti.le (n := 3)]

run_cmd do
  for result in #[``scale_pow, ``displacement_eq, ``displacement_ratio, ``scales_exact,
      ``scales_tendsto] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
