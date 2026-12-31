module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ReleasedSuffix
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Fixed-rate transfer from SC error and list error to confidence. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers

open MeasureTheory Filter Topology
open scoped Classical

/-- An admissible comparison keeps one child per active parent.
Maximizing the retained weight implies the discarded mass is at most the
sum of the smaller-child masses, also in the presence of ties. -/
theorem discard_comparison {P : Type*} (active : Finset P) (w : P → Bool → ℝ)
    (L : ℕ) (budget : active.card ≤ L) (retained : ℝ)
    (best : ∀ t : Finset (P × Bool), t.card ≤ L → (∀ a ∈ t, a.1 ∈ active) →
      ∑ a ∈ t, w a.1 a.2 ≤ retained) :
    (∑ p ∈ active, (w p false + w p true)) - retained ≤
      ∑ p ∈ active, min (w p false) (w p true) := by
  let child (p : P) := (p, decide (w p false < w p true))
  have h := best (active.image child) (Finset.card_image_le.trans budget)
    (by rintro a ha; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha; exact hp)
  rw [Finset.sum_image (by intro a _ b _ e; exact congrArg Prod.fst e)] at h
  apply (sub_le_iff_le_add').mpr
  apply le_trans _ (add_le_add_left h _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : w p false < w p true
  · simp [child, hp, min_eq_left hp.le, add_comm]
  · simp [child, hp, min_eq_right (le_of_not_gt hp)]

namespace Densities
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
  (d : Densities μ ι)

theorem confidence (symm : ∀ i, (∫ y, d.released i y ∂μ) = ∫ y, d.actual i y ∂μ)
    (sc : Ω → ℝ) (isc : Integrable sc μ)
    (winner : ∀ y, sc y ≤ (d.X y).A + (d.X y).M) :
    (∫ y, (1-(d.X y).est)*(d.X y).T ∂μ) ≤
      (∫ y, (d.X y).T - sc y ∂μ) + 2 * ∫ y, (d.X y).M ∂μ := by
  have heq : (∫ y, (d.X y).H ∂μ) = ∫ y, (d.X y).M ∂μ := by
    simp_rw [← d.released_sum, ← d.actual_sum]
    rw [integral_finsetSum _ (fun i _ => d.ir i), integral_finsetSum _ (fun i _ => d.ia i)]
    simp_rw [symm]
  have il : Integrable (fun y => (1-(d.X y).est)*(d.X y).T) μ := by
    simp_rw [sub_mul, one_mul]
    exact d.iT.sub (d.iEstMul d.iT)
  calc
    _ ≤ ∫ y, ((d.X y).T - sc y) + (d.X y).M + (d.X y).H ∂μ := by
      apply integral_mono il (((d.iT.sub' isc).add d.iM).add d.iH)
      intro y
      simp only [Pi.add_apply]
      have h := (d.X y).bias_density
      have ha := (d.X y).mass_q
      have hp := mul_nonneg (d.X y).boxEst.1 (d.X y).hm
      have hu := mul_le_of_le_one_left (d.X y).hh (d.X y).boxEst.2
      linarith only [h, ha, hp, hu, winner y]
    _ = _ := by
      have i : Integrable (fun y => ((d.X y).T - sc y) + (d.X y).M) μ :=
        (d.iT.sub isc).add d.iM
      rw [integral_add i d.iH, integral_add (d.iT.sub' isc) d.iM, heq]
      ring

theorem rejection (s : Set Ω) (hs : MeasurableSet s) (τ : ℝ)
    (outside : ∀ y ∉ s, (d.X y).est < 1-τ)
    (norm : (∫ y, (d.X y).T ∂μ) = 1) :
    τ * (1-∫ y in s, (d.X y).T ∂μ) ≤ ∫ y, (1-(d.X y).est)*(d.X y).T ∂μ := by
  have il : Integrable (fun y => (1-(d.X y).est)*(d.X y).T) μ := by
    simp_rw [sub_mul, one_mul]
    exact d.iT.sub (d.iEstMul d.iT)
  have h := integral_add_compl hs d.iT
  rw [norm] at h
  rw [show 1 - (∫ y in s, (d.X y).T ∂μ) = ∫ y in sᶜ, (d.X y).T ∂μ by linarith,
      ← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := sᶜ) il
    (Eventually.of_forall fun y => mul_nonneg (sub_nonneg.mpr (d.X y).boxEst.2) (d.X y).ht))
  apply integral_mono_ae (d.iT.const_mul τ).integrableOn il.integrableOn
  filter_upwards [ae_restrict_mem hs.compl] with y hy
  exact mul_le_mul_of_nonneg_right (by linarith [outside y hy]) (d.X y).ht

end Densities

def threshold (γ x : ℝ) := (2:ℝ)^(-(x^γ))

theorem fast_tail {β γ : ℝ} (hg : 0 < γ) (h : γ < β) :
    Tendsto (fun x : ℝ => x * threshold β x / threshold γ x) atTop (𝓝 0) := by
  have hb := hg.trans h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    β⁻¹ (Real.log 2 / 2) (by positivity)).comp (tendsto_rpow_atTop hb)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    unfold threshold
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop 2)] with x hx hh
  change 2 ≤ x^(β-γ) at hh
  have h1 : 2 * x^γ ≤ x^β := by
    rwa [Real.rpow_sub hx, le_div_iff₀ (by positivity : 0 < x^γ)] at hh
  change x * threshold β x / threshold γ x ≤ (x^β)^β⁻¹ * Real.exp (-(Real.log 2 / 2) * x^β)
  rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hb.ne', Real.rpow_one, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hx.le
  unfold threshold
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      ← Real.exp_sub, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h1 hl.le]


open Asymptotics

theorem threshold_pos (γ x : ℝ) : 0 < threshold γ x := by
  unfold threshold
  positivity

/-- The rate parameter enters through eventual finite-block inequalities.
Only eventual positivity is needed for the conditional error. -/
theorem transfer {β γ : ℝ} (hg : 0 < γ) (h : γ < β) (N A gap : ℕ → ℝ)
    (hN : Tendsto N atTop atTop)
    (box : ∀ m, A m ≤ 1 ∧ 0 ≤ gap m)
    (conf : ∀ᶠ m in atTop, threshold γ (N m) * (1-A m) ≤ 3/2 * (N m * threshold β (N m)))
    (miss : ∀ᶠ m in atTop, 0 < A m → gap m * A m ≤ N m * threshold β (N m)) :
    Tendsto A atTop (𝓝 1) ∧ gap =o[atTop] (fun m => threshold γ (N m)) := by
  have ht : Tendsto (fun m => N m * threshold β (N m) / threshold γ (N m)) atTop (𝓝 0) :=
    (fast_tail hg h).comp hN
  have ha : Tendsto (fun m => 1-A m) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => 3/2 * (N m * threshold β (N m) / threshold γ (N m))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (3/2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun m => sub_nonneg.mpr (box m).1
    filter_upwards [conf] with m hm
    rw [← mul_div_assoc, le_div_iff₀ (threshold_pos _ _), mul_comm (1-A m)]
    exact hm
  have hp : Tendsto A atTop (𝓝 1) := by simpa using ha.const_sub 1
  refine ⟨hp, (isLittleO_iff_tendsto fun m hm => False.elim ((threshold_pos γ (N m)).ne' hm)).mpr ?_⟩
  have hup := ht.div hp one_ne_zero
  rw [zero_div] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall fun m => div_nonneg (box m).2 (threshold_pos _ _).le
  filter_upwards [miss, hp.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with m hm hA
  change 0 < A m at hA
  change gap m / threshold γ (N m) ≤ N m * threshold β (N m) / threshold γ (N m) / A m
  rw [le_div_iff₀ hA, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hm hA) (threshold_pos _ _).le

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
