import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredBellmanConvexity
import Mathlib.Analysis.Convex.Slope

/-! A positive cutoff-independent crossing penalty for retained finite edges. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private def logBranch (v z a x : ℝ) : ℝ := v + (x - a) * (Real.log (x - a) + z)

private theorem continuous_logBranch (v z a : ℝ) : Continuous (logBranch v z a) := by
  have heq : logBranch v z a = fun x => v + (x - a) * Real.log (x - a) + (x - a) * z := by
    funext x
    unfold logBranch
    ring
  rw [heq]
  exact (continuous_const.add (Real.continuous_mul_log.comp (continuous_id.sub continuous_const))).add
    ((continuous_id.sub continuous_const).mul_const z)

private theorem hasDerivAt_logBranch (v z a : ℝ) {x : ℝ} (hx : a < x) :
    HasDerivAt (logBranch v z a) (Real.log (x - a) + z + 1) x := by
  have hshift := (hasDerivAt_id x).sub_const a
  have h := (Real.hasDerivAt_mul_log (sub_ne_zero.mpr hx.ne')).comp x hshift
  have h' := (h.const_add v).add (hshift.mul_const z)
  convert h' using 1
  · funext t
    unfold logBranch
    simp only [Function.comp_apply, id_eq, Pi.add_apply]
    ring
  · simp only [id_eq, one_mul]
    ring

private theorem logBranchDifference_tangent {a b X Y v₁ v₂ z₁ z₂ : ℝ}
    (hba : b < a) (haX : a < X) (hXY : X < Y) :
    logBranch v₁ z₁ a X - logBranch v₂ z₂ b X +
        (Real.log (X - a) - Real.log (X - b) + z₁ - z₂) * (Y - X) ≤
      logBranch v₁ z₁ a Y - logBranch v₂ z₂ b Y := by
  let f (x : ℝ) := logBranch v₁ z₁ a x - logBranch v₂ z₂ b x
  let d (x : ℝ) := Real.log (x - a) - Real.log (x - b) + z₁ - z₂
  have hc : ContinuousOn f (Set.Icc X Y) :=
    ((continuous_logBranch v₁ z₁ a).sub (continuous_logBranch v₂ z₂ b)).continuousOn
  have hd (x : ℝ) (hx : x ∈ Set.Ioo X Y) : HasDerivAt f (d x) x := by
    have ha := haX.trans hx.1
    convert (hasDerivAt_logBranch v₁ z₁ a ha).sub (hasDerivAt_logBranch v₂ z₂ b (hba.trans ha)) using 1
    unfold d
    ring
  obtain ⟨ξ, hξ, hξderiv⟩ := exists_hasDerivAt_eq_slope f d hXY hc hd
  have hdiv : (X - a) / (X - b) ≤ (ξ - a) / (ξ - b) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hba.trans haX)) (sub_pos.mpr (hba.trans (haX.trans hξ.1)))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hba.le) (sub_nonneg.mpr hξ.1.le)]
  have hlog := Real.log_le_log (div_pos (sub_pos.mpr haX) (sub_pos.mpr (hba.trans haX))) hdiv
  rw [Real.log_div (sub_pos.mpr haX).ne' (sub_pos.mpr (hba.trans haX)).ne',
    Real.log_div (sub_pos.mpr (haX.trans hξ.1)).ne' (sub_pos.mpr (hba.trans (haX.trans hξ.1))).ne'] at hlog
  have hD : d X ≤ d ξ := by unfold d; linarith
  rw [hξderiv] at hD
  have hh := (le_div_iff₀ (sub_pos.mpr hXY)).mp hD
  change f X + d X * (Y - X) ≤ f Y
  linarith

/-- The curvature of `x log x` on a triple gives a strictly positive
penalty for a fixed crossing, with no dependence on the dual potentials. -/
def crossingPenalty (Y X a b : ℝ) : ℝ :=
  let r := (Y - X) / (X - a)
  let d := (X * Real.log X - a * Real.log a) / (X - a) -
    (a * Real.log a - b * Real.log b) / (a - b)
  r * (d * ((X - a) * (a - b) / (X - b))) / (2 + r)

private theorem jump_mul_log_pos {X a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (haX : a < X) :
    0 < (X * Real.log X - a * Real.log a) / (X - a) -
      (a * Real.log a - b * Real.log b) / (a - b) :=
  sub_pos.mpr (Real.strictConvexOn_mul_log.slope_strict_mono_adjacent hb
    (hb.trans (hba.trans haX).le) hba haX)

theorem crossingPenalty_pos {Y X a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (haX : a < X) (hXY : X < Y) :
    0 < crossingPenalty Y X a b := by
  have hr : 0 < (Y - X) / (X - a) := div_pos (sub_pos.mpr hXY) (sub_pos.mpr haX)
  have hd := jump_mul_log_pos hb hba haX
  unfold crossingPenalty
  exact div_pos (mul_pos hr (mul_pos hd (div_pos (mul_pos (sub_pos.mpr haX) (sub_pos.mpr hba))
    (sub_pos.mpr (hba.trans haX))))) (by linarith)

private theorem crossing_margin_real {Y X a b VY VX Va Vb za zb : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (haX : a < X) (hXY : X < Y)
    (hXA : logBranch Vb zb b X ≤ VX) (hYA : logBranch Va za a Y ≤ VY)
    (hPhi : (Va - a * Real.log a - (Vb - b * Real.log b)) / (a - b) ≤
      (VX - X * Real.log X - (Va - a * Real.log a)) / (X - a)) :
    crossingPenalty Y X a b ≤ max (VY - logBranch Vb zb b Y) (VX - logBranch Va za a X) := by
  let d := (X * Real.log X - a * Real.log a) / (X - a) -
    (a * Real.log a - b * Real.log b) / (a - b)
  let r := (Y - X) / (X - a)
  let g := ((VX - Va) / (X - a) - (VX - Vb) / (X - b)) * (X - a)
  let m := VX - logBranch Va za a X
  let s := VY - logBranch Vb zb b Y
  have h₁ := sub_pos.mpr haX
  have h₂ := sub_pos.mpr hba
  have h₃ := sub_pos.mpr (hba.trans haX)
  have hr : 0 < r := div_pos (sub_pos.mpr hXY) h₁
  have hGap : d ≤ (VX - Va) / (X - a) - (Va - Vb) / (a - b) := by
    unfold d
    simp only [sub_div] at hPhi ⊢
    linarith
  have hg_eq : g = ((VX - Va) / (X - a) - (Va - Vb) / (a - b)) *
      ((X - a) * (a - b) / (X - b)) := by
    unfold g
    field_simp [h₁.ne', h₂.ne', h₃.ne']
    ring
  have hg : d * ((X - a) * (a - b) / (X - b)) ≤ g := by
    rw [hg_eq]
    exact mul_le_mul_of_nonneg_right hGap (div_nonneg (mul_nonneg h₁.le h₂.le) h₃.le)
  have hAtX : -m ≤ logBranch Va za a X - logBranch Vb zb b X := by unfold m; linarith
  have hLog : (g - m) / (X - a) ≤ Real.log (X - a) - Real.log (X - b) + za - zb := by
    have hBa : (logBranch Va za a X - Va) / (X - a) = Real.log (X - a) + za := by
      unfold logBranch
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h₁.ne']
    have hBb : (logBranch Vb zb b X - Vb) / (X - b) = Real.log (X - b) + zb := by
      unfold logBranch
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h₃.ne']
    have heq : (g - m) / (X - a) = (logBranch Va za a X - Va) / (X - a) -
        (VX - Vb) / (X - b) := by
      unfold g m
      field_simp [h₁.ne', h₃.ne']
      ring
    rw [heq, hBa]
    have hbnd := div_le_div_of_nonneg_right (sub_le_sub_right hXA Vb) h₃.le
    rw [hBb] at hbnd
    linarith
  have hTan := logBranchDifference_tangent (a := a) (b := b) (v₁ := Va) (v₂ := Vb)
    (z₁ := za) (z₂ := zb) hba haX hXY
  have hLin := mul_le_mul_of_nonneg_right hLog (sub_nonneg.mpr hXY.le)
  have hmul : (g - m) / (X - a) * (Y - X) = r * (g - m) := by unfold r; ring
  rw [hmul] at hLin
  have hLow : r * g ≤ s + (1 + r) * m := by unfold s; nlinarith
  have hMax : s + (1 + r) * m ≤ (2 + r) * max s m := by
    linarith [le_max_left s m, mul_le_mul_of_nonneg_left (le_max_right s m) (by linarith : 0 ≤ 1 + r)]
  change r * (d * ((X - a) * (a - b) / (X - b))) / (2 + r) ≤ max s m
  exact (div_le_iff₀ (by linarith : 0 < 2 + r)).mpr (by
    have h := (mul_le_mul_of_nonneg_left hg hr.le).trans (hLow.trans hMax)
    simpa only [mul_comm (2 + r)] using h)

/-- Both dual slacks of a crossing cannot be small. The bound depends only
on its four grid values, so it stays fixed when the cutoff moves past them. -/
theorem censored_crossing_penalty {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ}
    (V z : ℕ → ℝ) (hs : ∀ i j, i < j → j ≤ n + 1 → 0 ≤ censoredBellmanSlack q n V z i j)
    (ht : ∀ i, 1 ≤ i → i ≤ n → ∃ l, i < l ∧ l ≤ n + 1 ∧ censoredBellmanSlack q n V z i l = 0)
    {i h j k : ℕ} (hih : i < h) (hhj : h < j) (hjk : j < k) (hk : k ≤ n + 1) :
    crossingPenalty (censoredGrid q n i) (censoredGrid q n h) (censoredGrid q n j) (censoredGrid q n k) ≤
      max (censoredBellmanSlack q n V z i k) (censoredBellmanSlack q n V z h j) := by
  have hb : 0 ≤ censoredGrid q n k := by unfold censoredGrid; split_ifs <;> first | exact (xGrid_pos hq1 _).le | rfl
  exact crossing_margin_real hb (censoredGrid_strictAnti hq0 hq1 hjk hk)
    (censoredGrid_strictAnti hq0 hq1 hhj (by omega)) (censoredGrid_strictAnti hq0 hq1 hih (by omega))
    (sub_nonneg.mp (hs h k (by omega) hk)) (sub_nonneg.mp (hs i j (by omega) (by omega)))
    (censoredPotential_secant_mono hq0 hq1 V z hs ht hhj hjk hk)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``crossingPenalty_pos, ``censored_crossing_penalty] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
