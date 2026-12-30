import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TimedAuxiliary

/-! A common finite-block rate loss for both streams. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The union error used in the randomized Fano estimates is a probability. -/
theorem fadingRandomizedError_le_one {A B : ℕ} [NeZero A] [NeZero B]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (C : Kernel (Fin A × Fin B) X) [IsMarkovKernel C]
    (W : Kernel X (Y × Y)) [IsMarkovKernel W] (d : Y → Fin A) (e : Y → Fin B) :
    fadingRandomizedError C W d e ≤ 1 := by
  have h (a : Fin A) (b : Fin B) :
      (W ∘ₖ C) (a,b) {z | d z.1 ≠ a ∨ e z.2 ≠ b} ≤ 1 := prob_le_one
  have hh := lintegral_mono (μ := fadingUniform A) fun a =>
    lintegral_mono (μ := fadingUniform B) (h a)
  simpa only [fadingRandomizedError, lintegral_const, measure_univ, one_mul] using hh

/-- Joint Fano slack per symbol, with the ceiling overhead included. -/
noncomputable def fadingRateLoss (N r e : ℝ) : ℝ :=
  2 * Real.log 2 / N + e * (r + 2 * Real.log 2 / N)

/-- Clip each rate at zero after subtracting the same Fano slack. -/
noncomputable def fadingClippedRates (N e : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  let δ := fadingRateLoss N (r.1 + r.2) e
  (max 0 (r.1 - δ), max 0 (r.2 - δ))

private theorem clip_aux {N D r : ℝ} (hn : 0 < N) (hd : 0 ≤ D)
    {I : ℝ≥0∞} (h : ENNReal.ofReal (N*r) ≤ I + ENNReal.ofReal D) :
    ENNReal.ofReal (max 0 (r - D / N)) ≤ I / ENNReal.ofReal N := by
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le,
    show r - D / N = (N*r-D) / N by field_simp <;> ring,
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_sub _ hd]
  exact ENNReal.div_le_div_right (tsub_le_iff_right.mpr h) _

/-- Both rates remain nonnegative, and the weak rate and sum obey the
normalized inequalities even when one message is inactive. -/
theorem fading_clip_bounds {N R₁ R₂ : ℝ} (hn : 0 < N) (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂)
    {e : ℝ≥0∞} (he : e ≤ 1) {I J H : ℝ≥0∞}
    (h : let L := ENNReal.ofReal (Real.log 2)
         let δ := (L + L) + e * (ENNReal.ofReal (N*(R₁+R₂)) + (L + L))
         ENNReal.ofReal (N*R₂) ≤ I + L + e * (ENNReal.ofReal (N*R₂) + L) ∧
         ENNReal.ofReal (N*(R₁+R₂)) ≤ J + δ ∧
         ENNReal.ofReal (N*(R₁+R₂)) ≤ H + δ) :
    let q := fadingClippedRates N e.toReal (R₁,R₂)
    0 ≤ q.1 ∧ 0 ≤ q.2 ∧ ENNReal.ofReal q.2 ≤ I / ENNReal.ofReal N ∧
    ENNReal.ofReal (q.1+q.2) ≤ J / ENNReal.ofReal N ∧
    ENNReal.ofReal (q.1+q.2) ≤ H / ENNReal.ofReal N := by
  intro q
  let l := Real.log 2
  let L := ENNReal.ofReal l
  let D := (l + l) + e.toReal * (N*(R₁+R₂) + (l + l))
  have hl : 0 ≤ l := Real.log_nonneg (by norm_num)
  have hd : 0 ≤ D := by unfold D; positivity
  have hd' : ENNReal.ofReal D =
      (L + L) + e * (ENNReal.ofReal (N*(R₁+R₂)) + (L + L)) := by
    unfold D L
    rw [ENNReal.ofReal_add (add_nonneg hl hl) (mul_nonneg ENNReal.toReal_nonneg
      (add_nonneg (mul_nonneg hn.le (add_nonneg h₁ h₂)) (add_nonneg hl hl))),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top he),
      ENNReal.ofReal_add (mul_nonneg hn.le (add_nonneg h₁ h₂)) (add_nonneg hl hl),
      ENNReal.ofReal_add hl hl]
  have hδ : fadingRateLoss N (R₁+R₂) e.toReal = D / N := by
    unfold fadingRateLoss D l
    field_simp
    <;> ring
  obtain ⟨hw,ha,hb⟩ := h
  have hw' : ENNReal.ofReal (N*R₂) ≤ I + ENNReal.ofReal D := by
    rw [hd', ← add_assoc]
    refine hw.trans (add_le_add (add_le_add le_rfl le_self_add)
      (mul_le_mul_right (add_le_add ?_ le_self_add) _))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) hn.le)
  have hs : q.1 + q.2 ≤ max 0 ((R₁+R₂) - D / N) := by
    have hn' := div_nonneg hd hn.le
    dsimp only [q, fadingClippedRates]
    rw [hδ]
    simp only [max_def]
    split_ifs <;> linarith
  have ha' : ENNReal.ofReal (N*(R₁+R₂)) ≤ J + ENNReal.ofReal D := by rwa [hd']
  have hb' : ENNReal.ofReal (N*(R₁+R₂)) ≤ H + ENNReal.ofReal D := by rwa [hd']
  refine ⟨le_max_left _ _, le_max_left _ _, ?_,
    (ENNReal.ofReal_le_ofReal hs).trans (clip_aux hn hd ha'),
    (ENNReal.ofReal_le_ofReal hs).trans (clip_aux hn hd hb')⟩
  dsimp only [q, fadingClippedRates]
  rw [hδ]
  exact clip_aux hn hd hw'

open Lean in
run_cmd do
  for result in #[``fadingRandomizedError_le_one, ``fading_clip_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
