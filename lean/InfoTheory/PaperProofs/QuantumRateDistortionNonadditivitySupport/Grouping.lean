import InfoTheory.Known.Entropy
import InfoTheory.Bridge.MrsGerber

/-!
# Grouping and min-entropy bounds for finite spectra

Elementary Shannon-entropy facts used for Lemma 1(4) and for the case `s ≥ q` of the converse.
All entropies are in bits through `negPLogP`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real

theorem negPLogP_nonneg' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ negPLogP x := by
  rw [Known.negPLogP_eq_negMulLog h0]
  exact div_nonneg (negMulLog_nonneg h0 h1) (log_pos one_lt_two).le

/-- Subadditivity of `-x log x` on `[0, ∞)`. -/
theorem negPLogP_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negPLogP (x + y) ≤ negPLogP x + negPLogP y := by
  rw [Known.negPLogP_eq_negMulLog (add_nonneg hx hy), Known.negPLogP_eq_negMulLog hx,
    Known.negPLogP_eq_negMulLog hy, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (log_pos one_lt_two).le
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → -a * log (a + b) ≤ -a * log a := by
    intro a b ha hb
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    · have := log_le_log h (by linarith : a ≤ a + b)
      nlinarith
  simp only [negMulLog]
  have e : -(x + y) * log (x + y) = -x * log (x + y) + -y * log (y + x) := by
    rw [add_comm y x]; ring
  rw [e]
  exact add_le_add (key x y hx hy) (key y x hy hx)

/-- Grouping a finite family into a single mass cannot increase entropy. -/
theorem negPLogP_sum_le {ι : Type*} (T : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ T, 0 ≤ y i) :
    negPLogP (∑ i ∈ T, y i) ≤ ∑ i ∈ T, negPLogP (y i) :=
  Finset.le_sum_of_subadditive_on_pred negPLogP (fun x => 0 ≤ x) (by simp [negPLogP])
    (fun x y hx hy => negPLogP_add_le hx hy) (fun x y hx hy => add_nonneg hx hy) y hy

/-- Min-entropy bound: if every mass is at most `m`, the entropy is at least `-(∑ y) log₂ m`. -/
theorem sum_negPLogP_ge_min {ι : Type*} (T : Finset ι) (y : ι → ℝ) {m : ℝ} (hm : 0 < m)
    (hy : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ m) :
    (∑ i ∈ T, y i) * (-log2 m) ≤ ∑ i ∈ T, negPLogP (y i) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h0, h1⟩ := hy i hi
  rcases h0.eq_or_lt with h | h
  · simp [← h, negPLogP]
  · rw [negPLogP, if_neg (not_le.mpr h), log2, log2]
    have := log_le_log h h1
    have hl := log_pos one_lt_two
    have : log (y i) / log 2 ≤ log m / log 2 := div_le_div_of_nonneg_right this hl.le
    nlinarith

/-- Binary entropy is monotone on `[0, 1/2]`. -/
theorem binaryEntropy_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binaryEntropy x ≤ binaryEntropy y :=
  InfoTheory.Bridge.binaryEntropy_strictMonoOn.monotoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy

/-- `negPLogP (s * x) = s · negPLogP x + x · negPLogP s` for nonnegative `s, x`. -/
theorem negPLogP_mul' {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    negPLogP (s * x) = s * negPLogP x + x * negPLogP s := by
  rw [Known.negPLogP_eq_negMulLog (mul_nonneg hs hx), Known.negPLogP_eq_negMulLog hs,
    Known.negPLogP_eq_negMulLog hx, negMulLog_mul]
  ring

/-- **Spectral case `s ≥ q`.** If a probability vector has largest mass `1 - s` with
`q ≤ s` and `0 ≤ q ≤ 1/2`, its entropy is at least `h(q)`. -/
theorem entropy_ge_of_top {ι : Type*} [Fintype ι] [DecidableEq ι] (ev : ι → ℝ)
    (h0 : ∀ i, 0 ≤ ev i) (h1 : ∑ i, ev i = 1) (i₁ : ι) (hmax : ∀ i, ev i ≤ ev i₁) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hs : q ≤ 1 - ev i₁) :
    binaryEntropy q ≤ ∑ i, negPLogP (ev i) := by
  by_cases hbig : 1 / 2 ≤ ev i₁
  · have hrest : ∑ i ∈ Finset.univ.erase i₁, ev i = 1 - ev i₁ := by
      rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]; ring
    have hg := negPLogP_sum_le (Finset.univ.erase i₁) ev (fun i _ => h0 i)
    rw [hrest] at hg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hb : binaryEntropy (1 - ev i₁) = negPLogP (ev i₁) + negPLogP (1 - ev i₁) := by
      rw [binaryEntropy, sub_sub_cancel, add_comm]
    have hm := binaryEntropy_mono hq0 hs (by linarith)
    linarith
  · push Not at hbig
    have hpos : 0 < ev i₁ := by
      by_contra hc
      push Not at hc
      have : ∑ i, ev i ≤ 0 := Finset.sum_nonpos fun i _ => (hmax i).trans hc
      linarith
    have hmin := sum_negPLogP_ge_min Finset.univ ev hpos fun i _ => ⟨h0 i, hmax i⟩
    rw [h1, one_mul] at hmin
    have hlog : 1 ≤ -log2 (ev i₁) := by
      have := log_le_log hpos hbig.le
      rw [one_div, log_inv] at this
      have hl := log_pos one_lt_two
      rw [log2, le_neg, div_le_iff₀ hl]
      linarith
    have hh : binaryEntropy q ≤ 1 :=
      Known.binaryEntropy_le_one hq0 (by linarith)
    linarith

/-- **Lemma 1(4), grouping form.** For a probability vector with top mass `1 - s`, the entropy is
`h(s)` plus the entropy of the remaining masses minus `negPLogP s`; that tail entropy is at least
`negPLogP m + negPLogP (s - m)` and at least `-s log₂ m` for the second-largest mass `m`. -/
theorem entropy_split {ι : Type*} [Fintype ι] [DecidableEq ι] (ev : ι → ℝ)
    (h1 : ∑ i, ev i = 1) (i₁ : ι) :
    ∑ i, negPLogP (ev i) = negPLogP (1 - (1 - ev i₁)) +
      ∑ i ∈ Finset.univ.erase i₁, negPLogP (ev i) := by
  rw [sub_sub_cancel, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]

theorem tail_ge_group {ι : Type*} [Fintype ι] [DecidableEq ι] (ev : ι → ℝ)
    (h0 : ∀ i, 0 ≤ ev i) (i₁ i₂ : ι) (h12 : i₂ ≠ i₁) :
    negPLogP (ev i₂) + negPLogP (∑ i ∈ Finset.univ.erase i₁, ev i - ev i₂) ≤
      ∑ i ∈ Finset.univ.erase i₁, negPLogP (ev i) := by
  have hmem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩
  have e1 := Finset.add_sum_erase _ ev hmem
  have e2 := Finset.add_sum_erase _ (fun i => negPLogP (ev i)) hmem
  rw [← e1, ← e2, add_sub_cancel_left]
  exact add_le_add_right (negPLogP_sum_le _ ev fun i _ => h0 i) _

theorem tail_ge_min {ι : Type*} [Fintype ι] [DecidableEq ι] (ev : ι → ℝ)
    (h0 : ∀ i, 0 ≤ ev i) (i₁ i₂ : ι) (hmax2 : ∀ i, i ≠ i₁ → ev i ≤ ev i₂) (hpos : 0 < ev i₂) :
    (∑ i ∈ Finset.univ.erase i₁, ev i) * (-log2 (ev i₂)) ≤
      ∑ i ∈ Finset.univ.erase i₁, negPLogP (ev i) :=
  sum_negPLogP_ge_min _ ev hpos fun i hi => ⟨h0 i, hmax2 i (Finset.ne_of_mem_erase hi)⟩

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
