import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.TiltedOptimality
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.SupportingLine

/-! The slope of any upper supporting line is obtained by holding the optimal bias fixed. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Real Set Filter
open scoped BigOperators Topology

private lemma tiltedAlpha_mem {β : Type*} [Fintype β] (W : DMC Bool β)
    (s : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 1) (y : β) :
    tiltedAlpha W s q y ∈ Icc 0 1 := by
  unfold tiltedAlpha
  split_ifs with hm
  · exact ⟨le_rfl, zero_le_one⟩
  have ha : 0 ≤ q * (W.trans false y) ^ (1 / s) :=
    mul_nonneg hq.1.le (Real.rpow_nonneg (W.nonneg false y) _)
  have hb : 0 ≤ (1 - q) * (W.trans true y) ^ (1 / s) :=
    mul_nonneg (sub_nonneg.mpr hq.2.le) (Real.rpow_nonneg (W.nonneg true y) _)
  have hp : 0 < tiltedM W s q y := lt_of_le_of_ne (add_nonneg ha hb) (fun he => hm he.symm)
  exact ⟨div_nonneg ha hp.le, (div_le_one hp).2 (le_add_of_nonneg_right hb)⟩

private lemma mul_log_ratio_add {α q : ℝ} (hα : α ∈ Icc 0 1) :
    α * Real.log (α / q) + (1 - α) * Real.log ((1 - α) / (1 - q)) =
      Real.log 2 * D2 α q := by
  have h₂ : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hterm (x y : ℝ) (hx : 0 ≤ x) :
      x * Real.log (x / y) = Real.log 2 * (if x ≤ 0 then 0 else x * log2 (x / y)) := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · rw [if_neg h.not_ge]
      unfold log2
      field_simp [h₂]
  unfold D2
  rw [mul_add, ← hterm α q hα.1, ← hterm (1 - α) (1 - q) (sub_nonneg.mpr hα.2)]

private lemma hasDerivAt_tiltedPower {s₀ x : ℝ} (hs₀ : 0 < s₀) (hx : 0 ≤ x)
    (hr : HasDerivAt (fun s : ℝ => s₀ / s) (-1 / s₀) s₀) :
    HasDerivAt (fun s : ℝ => x ^ (s₀ / s)) (Real.log x * (-1 / s₀) * x) s₀ := by
  rcases hx.eq_or_lt with h | h
  · subst x
    have hc := hasDerivAt_const s₀ (0 : ℝ)
    have hev : (fun s : ℝ => (0 : ℝ) ^ (s₀ / s)) =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs₀] with s hs
      exact Real.zero_rpow (ne_of_gt (div_pos hs₀ hs))
    simpa using hc.congr_of_eventuallyEq hev
  · simpa only [div_self hs₀.ne', Real.rpow_one] using hr.const_rpow h

private lemma hasDerivAt_tiltedSummand {s₀ q α : ℝ}
    (hs₀ : 0 < s₀) (hq : q ∈ Ioo 0 1) (hα : α ∈ Icc 0 1) :
    HasDerivAt (fun s : ℝ => (q * (α / q) ^ (s₀ / s) +
      (1 - q) * ((1 - α) / (1 - q)) ^ (s₀ / s)) ^ s)
      (-(Real.log 2 * D2 α q)) s₀ := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq.2
  have hr : HasDerivAt (fun s : ℝ => s₀ / s) (-1 / s₀) s₀ := by
    exact ((hasDerivAt_const s₀ s₀).fun_div (hasDerivAt_id s₀) hs₀.ne').congr_deriv
      (by simp only [id]; field_simp [hs₀.ne'] <;> ring)
  have ha := hasDerivAt_tiltedPower hs₀ (div_nonneg hα.1 hq.1.le) hr
  have hb := hasDerivAt_tiltedPower hs₀ (div_nonneg (sub_nonneg.mpr hα.2) hq'.le) hr
  have hz :
      q * (α / q) ^ (s₀ / s₀) + (1 - q) * ((1 - α) / (1 - q)) ^ (s₀ / s₀) = 1 := by
    rw [div_self hs₀.ne', Real.rpow_one, Real.rpow_one]
    field_simp [hq.1.ne', hq'.ne'] <;> ring
  have hpos : 0 < q * (α / q) ^ (s₀ / s₀) + (1 - q) * ((1 - α) / (1 - q)) ^ (s₀ / s₀) := by
    rw [hz]
    exact zero_lt_one
  have h := ((ha.const_mul q).fun_add (hb.const_mul (1 - q))).rpow (hasDerivAt_id s₀) hpos
  simp only [id, hz, Real.one_rpow, Real.log_one, mul_one, mul_zero, add_zero] at h
  refine h.congr_deriv ?_
  rw [← mul_log_ratio_add hα]
  field_simp [hs₀.ne', hq.1.ne', hq'.ne'] <;> ring

/-- At an interior minimizing input the fixed-input derivative equals the expected
posterior binary divergence. -/
theorem hasDerivAt_tiltedGallager {β : Type*} [Fintype β] (W : DMC Bool β)
    {s₀ q : ℝ} (hs₀ : 1 < s₀) (hq : q ∈ Ioo 0 1)
    (hmin : IsMinOn (tiltedPartition W s₀) (Icc 0 1) q) :
    HasDerivAt (fun s => -log2 (tiltedPartition W s q))
      (∑ y : β, tiltedQ0 W s₀ q (tiltedPartition W s₀ q) y *
        D2 (tiltedAlpha W s₀ q y) q) s₀ := by
  let Z := tiltedPartition W s₀ q
  let Q := tiltedQ0 W s₀ q Z
  let α := tiltedAlpha W s₀ q
  have hs₀' : 0 < s₀ := zero_lt_one.trans hs₀
  have hZ : 0 < Z := tiltedPartition_pos W hs₀' hq
  have hq' : q ∈ Icc 0 1 := Ioo_subset_Icc_self hq
  have hforward := tilted_laws_of_minimizer W hs₀ hq hmin
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ Finset.univ) =>
    (hasDerivAt_tiltedSummand hs₀' hq (tiltedAlpha_mem W s₀ hq y)).const_mul (Q y)).const_mul Z
  have heq : (fun s => tiltedPartition W s q) =ᶠ[𝓝 s₀]
      fun s => Z * ∑ y : β, Q y *
        (q * (α y / q) ^ (s₀ / s) + (1 - q) * ((1 - α y) / (1 - q)) ^ (s₀ / s)) ^ s := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs
    exact hforward.2.2.2.2 s q hs hq'
  have hpart := hd.congr_of_eventuallyEq heq
  have hlog := ((hpart.log hZ.ne').div_const (Real.log 2)).neg
  have h₂ : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  change HasDerivAt (fun s => -log2 (tiltedPartition W s q))
    (∑ y : β, Q y * D2 (α y) q) s₀
  refine hlog.congr_deriv ?_
  change -(Z * (∑ y : β, Q y * -(Real.log 2 * D2 (α y) q)) / Z / Real.log 2) =
    ∑ y : β, Q y * D2 (α y) q
  have hsum : (∑ y : β, Q y * -(Real.log 2 * D2 (α y) q)) =
      -Real.log 2 * ∑ y : β, Q y * D2 (α y) q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsum]
  field_simp [hZ.ne', h₂] <;> ring

private lemma gallagerZ_eq_tiltedPartition {β : Type*} [Fintype β] (W : DMC Bool β)
    (s : ℝ) (P : ProbDist Bool) :
    gallagerZ W s P = tiltedPartition W s (P.pmf false) := by
  have hsum := P.sum_one
  rw [Fintype.sum_bool] at hsum
  have htrue : P.pmf true = 1 - P.pmf false := by linarith
  unfold gallagerZ tiltedPartition tiltedM
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool, htrue, add_comm]

private lemma AW_eq_at_tiltedMin {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) {s q : ℝ} (hs : 1 < s) (hq : q ∈ Ioo 0 1)
    (hmin : IsMinOn (tiltedPartition W s) (Icc 0 1) q) :
    AW W (s - 1) = -log2 (tiltedPartition W s q) := by
  have hq' : q ∈ Icc 0 1 := Ioo_subset_Icc_self hq
  have hs' : 0 ≤ s - 1 := sub_nonneg.mpr hs.le
  let P₀ := ProbDist.bernoulli (1 - q) (sub_nonneg.mpr hq'.2) (by linarith [hq'.1])
  have hp₀ : gallagerE0 W (s - 1) P₀ = -log2 (tiltedPartition W s q) := by
    unfold gallagerE0
    rw [show 1 + (s - 1) = s by ring, tiltedPartition_eq_gallagerZ W s hq']
  have hpos := tiltedPartition_pos W (zero_lt_one.trans hs) hq
  have hmem : -log2 (tiltedPartition W s q) ∈
      {v : ℝ | ∃ P : ProbDist Bool, v = gallagerE0 W (s - 1) P} := ⟨P₀, hp₀.symm⟩
  unfold AW
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup ?_ hmem)
  · rintro _ ⟨P, rfl⟩
    have hsum := P.sum_one
    rw [Fintype.sum_bool] at hsum
    have hP : P.pmf false ∈ Icc 0 1 := ⟨P.nonneg false, by linarith [P.nonneg true]⟩
    have hle := isMinOn_iff.mp hmin (P.pmf false) hP
    unfold gallagerE0 log2
    rw [show 1 + (s - 1) = s by ring, gallagerZ_eq_tiltedPartition]
    exact neg_le_neg (div_le_div_of_nonneg_right (Real.log_le_log hpos hle)
      (Real.log_pos one_lt_two).le)
  · refine ⟨supportingMid W (s - 1), ?_⟩
    rintro v ⟨P, rfl⟩
    exact gallagerE0_le_supportingMid W hW hs' P

/-- Proposition 2(1), supporting-line clause: if an upper supporting line exists,
its slope is the derivative of the contacting fixed-input exponent. -/
theorem tilted_supportingLine_slope {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) {s₀ q slope : ℝ} (hs₀ : 1 < s₀) (hq : q ∈ Ioo 0 1)
    (hmin : IsMinOn (tiltedPartition W s₀) (Icc 0 1) q)
    (hline : ∀ ρ : ℝ, 0 ≤ ρ → AW W ρ ≤ AW W (s₀ - 1) + slope * (ρ - (s₀ - 1))) :
    slope = ∑ y : β, tiltedQ0 W s₀ q (tiltedPartition W s₀ q) y *
      D2 (tiltedAlpha W s₀ q y) q := by
  let fixed := fun s => -log2 (tiltedPartition W s q)
  let line := fun s => AW W (s₀ - 1) + slope * (s - s₀)
  let t := ∑ y : β, tiltedQ0 W s₀ q (tiltedPartition W s₀ q) y * D2 (tiltedAlpha W s₀ q y) q
  have hcontact : AW W (s₀ - 1) = fixed s₀ := AW_eq_at_tiltedMin W hW hs₀ hq hmin
  have hfixed : HasDerivAt fixed t s₀ := hasDerivAt_tiltedGallager W hs₀ hq hmin
  have hline' : HasDerivAt line slope s₀ := by
    simpa [line, id] using ((hasDerivAt_const s₀ (AW W (s₀ - 1))).fun_add
      (((hasDerivAt_id s₀).sub_const s₀).const_mul slope))
  have hmax : IsLocalMax (fun s => fixed s - line s) s₀ := by
    show ∀ᶠ s in 𝓝 s₀, fixed s - line s ≤ fixed s₀ - line s₀
    filter_upwards [Ioi_mem_nhds hs₀] with s hs
    have hs' : 0 ≤ s - 1 := sub_nonneg.mpr (show 1 < s from hs).le
    have hq' : q ∈ Icc 0 1 := Ioo_subset_Icc_self hq
    let P := ProbDist.bernoulli (1 - q) (sub_nonneg.mpr hq'.2) (by linarith [hq'.1])
    have hP : gallagerE0 W (s - 1) P = fixed s := by
      unfold gallagerE0 fixed
      rw [show 1 + (s - 1) = s by ring, tiltedPartition_eq_gallagerZ W s hq']
    have hle : fixed s ≤ AW W (s - 1) := by
      unfold AW
      refine le_csSup ?_ ⟨P, hP.symm⟩
      refine ⟨supportingMid W (s - 1), ?_⟩
      rintro v ⟨P', rfl⟩
      exact gallagerE0_le_supportingMid W hW hs' P'
    have hupper := hle.trans (hline (s - 1) hs')
    rw [show s - 1 - (s₀ - 1) = s - s₀ by ring] at hupper
    simpa [line, hcontact] using (sub_nonpos.mpr hupper)
  have hz := hmax.deriv_eq_zero
  rw [(hfixed.fun_sub hline').deriv] at hz
  exact (sub_eq_zero.mp hz).symm

run_cmd do
  for result in #[``hasDerivAt_tiltedGallager, ``tilted_supportingLine_slope] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
