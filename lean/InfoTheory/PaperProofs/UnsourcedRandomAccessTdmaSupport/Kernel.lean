import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A one-dimensional comparison: one binary decision rule, read at every common shift, separates
two clean values quadratically in their distance. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory Real
open scoped ENNReal NNReal
set_option linter.style.longLine false

/-- Averaging weight for the shift `q` when the shifted clean value is `z`. -/
noncomputable def ker (z q : ℝ) : ℝ := (if |z| ≤ 1 then 1 else 0) + (1 + |z|) * if -(q * z) ≤ 1 then 1 else 0

lemma ker_nonneg (z q : ℝ) : 0 ≤ ker z q := by unfold ker; positivity

lemma measurable_ker : Measurable fun p : ℝ × ℝ => ker p.1 p.2 := by
  unfold ker
  refine (Measurable.ite ?_ measurable_const measurable_const).add ((by fun_prop : Measurable fun p : ℝ × ℝ => 1 + |p.1|).mul
    (Measurable.ite ?_ measurable_const measurable_const))
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_le (by fun_prop) measurable_const

lemma one_le_ker {z q : ℝ} (h : |z| ≤ 1 ∨ -(q * z) ≤ 1) : 1 ≤ ker z q := by
  unfold ker
  rcases h with h | h
  · rw [if_pos h]; have : 0 ≤ (1 + |z|) * if -(q * z) ≤ 1 then (1:ℝ) else 0 := by positivity
    linarith
  · rw [if_pos h]; have : (0:ℝ) ≤ if |z| ≤ 1 then 1 else 0 := by positivity
    linarith [abs_nonneg z]

lemma abs_le_ker {z q : ℝ} (h : -(q * z) ≤ 1) : |z| ≤ ker z q := by
  unfold ker
  rw [if_pos h]; have : (0:ℝ) ≤ if |z| ≤ 1 then 1 else 0 := by positivity
  linarith

/-- Loss of a wrong binary decision at clean value `z`: `tanh |z| ≥ min(1,|z|)/2`. -/
lemma tanh_lower {z : ℝ} (hz : 0 ≤ z) : min 1 z / 2 ≤ tanh z := by
  have hmono : ∀ u, 0 ≤ u → u ≤ 1 → u / 2 ≤ tanh u := fun u h0 h1 => by
    rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos u)]
    have h2 : u ≤ sinh u := self_le_sinh_iff.2 h0
    have h3 : cosh u ≤ cosh 1 := cosh_le_cosh.2 (by rw [abs_of_nonneg h0, abs_one]; exact h1)
    have h4 : cosh 1 ≤ 2 := by
      rw [cosh_eq]
      have e1 : exp 1 < 2.7182818286 := exp_one_lt_d9
      have e2 : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
      linarith
    nlinarith
  rcases le_total z 1 with h | h
  · rw [min_eq_right h]; exact hmono z hz h
  · rw [min_eq_left h]
    refine (hmono 1 zero_le_one le_rfl).trans ?_
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
    have : 0 ≤ sinh (z - 1) := sinh_nonneg_iff.2 (by linarith)
    rw [sinh_sub] at this; linarith

/-- **Separation.** `b q` is the probability of deciding for the positive sign at shift `q`. -/
theorem separation {α β : ℝ} (hαβ : α < β) {b : ℝ → ℝ} (h0 : ∀ q, 0 ≤ b q) (h1 : ∀ q, b q ≤ 1) :
    ENNReal.ofReal (min 1 (β - α) ^ 2 / 128) ≤ ∫⁻ q, ENNReal.ofReal
      (ker (α - q) q * (b q * tanh (max 0 (-(α - q))) + (1 - b q) * tanh (max 0 (α - q))) +
        ker (β - q) q * (b q * tanh (max 0 (-(β - q))) + (1 - b q) * tanh (max 0 (β - q)))) := by
  -- a window of shifts between the two values
  have window : ∀ l r ρ : ℝ, l ≤ r → 0 ≤ ρ → (∀ q, l < q → q < r → α < q ∧ q < β ∧
      ρ ≤ ker (α - q) q * (min 1 (q - α) / 2) ∧ ρ ≤ ker (β - q) q * (min 1 (β - q) / 2)) →
      min 1 (β - α) ^ 2 / 128 ≤ ρ * (r - l) → ENNReal.ofReal (min 1 (β - α) ^ 2 / 128) ≤ ∫⁻ q, ENNReal.ofReal
      (ker (α - q) q * (b q * tanh (max 0 (-(α - q))) + (1 - b q) * tanh (max 0 (α - q))) +
        ker (β - q) q * (b q * tanh (max 0 (-(β - q))) + (1 - b q) * tanh (max 0 (β - q)))) := by
    intro l r ρ hlr hρ h hfin
    calc _ ≤ ENNReal.ofReal (ρ * (r - l)) := ENNReal.ofReal_le_ofReal hfin
      _ = ∫⁻ _q in Set.Ioo l r, ENNReal.ofReal ρ := by
        rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hρ]
      _ ≤ _ := (setLIntegral_mono' measurableSet_Ioo fun q hq => ?_).trans (setLIntegral_le_lintegral _ _)
    obtain ⟨h2, h3, h4, h5⟩ := h q hq.1 hq.2
    refine ENNReal.ofReal_le_ofReal ?_
    have t0 : tanh 0 = 0 := tanh_zero
    rw [max_eq_right (by linarith : (0:ℝ) ≤ -(α - q)), max_eq_left (by linarith : α - q ≤ (0:ℝ)),
      max_eq_left (by linarith : -(β - q) ≤ (0:ℝ)), max_eq_right (by linarith : (0:ℝ) ≤ β - q), t0]
    have e1 := mul_le_mul_of_nonneg_left (tanh_lower (by linarith : (0:ℝ) ≤ -(α - q))) (ker_nonneg (α - q) q)
    have e2 := mul_le_mul_of_nonneg_left (tanh_lower (by linarith : (0:ℝ) ≤ β - q)) (ker_nonneg (β - q) q)
    rw [show -(α - q) = q - α by ring] at e1 ⊢
    have e3 := mul_le_mul_of_nonneg_left (h4.trans e1) (h0 q)
    have e4 := mul_le_mul_of_nonneg_left (h5.trans e2) (sub_nonneg.2 (h1 q))
    linarith
  have low : ∀ {z q u : ℝ}, 0 ≤ u → u ≤ 1 → (|z| ≤ 1 ∨ -(q * z) ≤ 1) → u ≤ |z| → u / 2 ≤ ker z q * (min 1 |z| / 2) :=
    fun {z q u} hu hu1 hk hz => by
      have h2 := one_le_ker hk
      have h3 : u ≤ min 1 |z| := le_min hu1 hz
      nlinarith
  rcases le_or_gt (β - α) 1 with hD | hD
  · set D := β - α with hDd
    have hD0 : 0 < D := by linarith
    refine window (α + D / 4) (β - D / 4) (D / 4 / 2) (by linarith) (by positivity) (fun q h2 h3 => ⟨by linarith, by linarith, ?_, ?_⟩) (by
      have : β - D / 4 - (α + D / 4) = D / 2 := by rw [hDd]; ring
      rw [this, min_eq_right hD]; nlinarith [sq_nonneg D])
    · have ha : |α - q| = q - α := by rw [abs_of_neg (by linarith)]; ring
      have := low (z := α - q) (q := q) (u := D / 4) (by positivity) (by linarith) (.inl (by rw [ha]; linarith)) (by rw [ha]; linarith)
      rwa [ha] at this
    · have ha : |β - q| = β - q := abs_of_pos (by linarith)
      have := low (z := β - q) (q := q) (u := D / 4) (by positivity) (by linarith) (.inl (by rw [ha]; linarith)) (by rw [ha]; linarith)
      rwa [ha] at this
  have hw : ∀ l r u : ℝ, l ≤ r → 0 ≤ u → u ≤ 1 → (∀ q, l < q → q < r → u ≤ q - α ∧ u ≤ β - q ∧ 0 < q - α ∧ 0 < β - q ∧
      (q - α ≤ 1 ∨ q * (q - α) ≤ 1) ∧ (β - q ≤ 1 ∨ -(q * (β - q)) ≤ 1)) → 1 / 128 ≤ u / 2 * (r - l) →
      ENNReal.ofReal (min 1 (β - α) ^ 2 / 128) ≤ ∫⁻ q, ENNReal.ofReal
      (ker (α - q) q * (b q * tanh (max 0 (-(α - q))) + (1 - b q) * tanh (max 0 (α - q))) +
        ker (β - q) q * (b q * tanh (max 0 (-(β - q))) + (1 - b q) * tanh (max 0 (β - q)))) := by
    intro l r u hlr hu hu1 h hfin
    refine window l r (u / 2) hlr (by positivity) (fun q h2 h3 => ?_) (by rw [min_eq_left hD.le]; simpa using hfin)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h q h2 h3
    have ha : |α - q| = q - α := by rw [abs_of_neg (by linarith)]; ring
    have hb : |β - q| = β - q := abs_of_pos a4
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have := low (z := α - q) (q := q) hu hu1 (by rw [ha, show -(q * (α - q)) = q * (q - α) by ring]; exact a5) (by rw [ha]; exact a1)
      rwa [ha] at this
    · have := low (z := β - q) (q := q) hu hu1 (by rw [hb]; exact a6) (by rw [hb]; exact a2)
      rwa [hb] at this
  rcases le_or_gt 0 α with hα | hα
  · refine hw (α + 1 / 4) (α + 1 / 2) (1 / 4) (by linarith) (by norm_num) (by norm_num) (fun q h2 h3 => ⟨by linarith, by linarith, by linarith, by linarith, .inl (by linarith), .inr ?_⟩) (by norm_num)
    nlinarith
  rcases le_or_gt β 0 with hβ | hβ
  · refine hw (β - 1 / 2) (β - 1 / 4) (1 / 4) (by linarith) (by norm_num) (by norm_num) (fun q h2 h3 => ⟨by linarith, by linarith, by linarith, by linarith, .inr ?_, .inl (by linarith)⟩) (by norm_num)
    nlinarith
  rcases le_or_gt β (1 / 2) with hβ' | hβ'
  · refine hw (-(3 / 8)) (-(1 / 8)) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (fun q h2 h3 => ⟨by linarith, by linarith, by linarith, by linarith, .inr ?_, .inl (by linarith)⟩) (by norm_num)
    nlinarith
  rcases le_or_gt (-(1 / 2)) α with hα' | hα'
  · refine hw (1 / 8) (3 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (fun q h2 h3 => ⟨by linarith, by linarith, by linarith, by linarith, .inl (by linarith), .inr ?_⟩) (by norm_num)
    nlinarith
  have hfin : ∀ s : ℝ, 0 < s → min 1 (β - α) ^ 2 / 128 ≤ s / 16 * (1 / (8 * s) - 0) := fun s hs => by
    rw [min_eq_left hD.le]; apply le_of_eq; field_simp; norm_num
  rcases le_total (-α) β with hab | hab
  · set s := -α with hs
    have hs0 : 1 / 2 < s := by linarith
    refine window 0 (1 / (8 * s)) (s / 16) (by positivity) (by positivity) (fun q h2 h3 => ?_) (hfin s (by linarith))
    have h4 : q * s < 1 / 8 := by rw [lt_div_iff₀ (by positivity)] at h3; linarith
    have h5 : q < 1 / 4 := by nlinarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have k := abs_le_ker (z := α - q) (q := q) (by nlinarith)
      rw [abs_of_neg (by linarith)] at k
      have m : 1 / 2 ≤ min 1 (q - α) := le_min (by norm_num) (by linarith)
      nlinarith
    · have k := abs_le_ker (z := β - q) (q := q) (by nlinarith)
      rw [abs_of_pos (by linarith)] at k
      have m : 1 / 4 ≤ min 1 (β - q) := le_min (by norm_num) (by linarith)
      nlinarith
  · have hs0 : 1 / 2 < β := hβ'
    refine window (-(1 / (8 * β))) 0 (β / 16) (by simp; positivity) (by positivity) (fun q h2 h3 => ?_) (by have := hfin β hβ; linarith)
    have h4 : -q * β < 1 / 8 := by
      have : -q < 1 / (8 * β) := by linarith
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    have h5 : -q < 1 / 4 := by nlinarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have k := abs_le_ker (z := α - q) (q := q) (by nlinarith)
      rw [abs_of_neg (by linarith)] at k
      have m : 1 / 4 ≤ min 1 (q - α) := le_min (by norm_num) (by linarith)
      nlinarith
    · have k := abs_le_ker (z := β - q) (q := q) (by nlinarith)
      rw [abs_of_pos (by linarith)] at k
      have m : 1 / 2 ≤ min 1 (β - q) := le_min (by norm_num) (by linarith)
      nlinarith

lemma lintegral_exp_abs {r : ℝ} (hr : 0 < r) : ∫⁻ q : ℝ, ENNReal.ofReal (exp (-(r * |q|))) = ENNReal.ofReal (2 / r) := by
  have h2 : ∫ q in Set.Ioi (0:ℝ), exp (-(r * q)) = 1 / r := by
    simp_rw [← neg_mul]
    rw [integral_exp_mul_Ioi (by linarith)]; simp
  have h4 : ∫ q : ℝ, exp (-(r * |q|)) = 2 / r := by
    rw [integral_comp_abs (f := fun q => exp (-(r * q))), h2]; ring
  have h3 : Integrable fun q : ℝ => exp (-(r * |q|)) :=
    .of_integral_ne_zero (by rw [h4]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun q => (exp_pos _).le), h4]

/-- An explicit bound for the total weight. -/
noncomputable def weightC (lo hi : ℝ) : ℝ :=
  exp (hi * (1 + 1 / lo + 1) ^ 2 / 2 + 2 / lo) * 4 + exp (hi * (1 + 1 / lo + 1) ^ 2 / 2 + 2 / lo) * (2 * hi)

/-- **The weight is summable**, uniformly in the clean value and in the energy range `[lo, hi]`. -/
theorem weight_bound {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) : ∃ C > 0, C = weightC lo hi ∧ ∀ e, lo ≤ e → e ≤ hi → ∀ z : ℝ,
    ∫⁻ q, ENNReal.ofReal (ker z q * exp (-(q * z) / e + |q| - q ^ 2 / (2 * e))) ≤ ENNReal.ofReal C := by
  have hhi0 : 0 < hi := hlo.trans_le hhi
  set B := 1 + 1 / lo with hB
  set c₁ := exp (hi * (B + 1) ^ 2 / 2 + 2 / lo) with hc₁
  refine ⟨c₁ * 4 + c₁ * (2 * hi), by positivity, rfl, fun e he1 he2 z => ?_⟩
  have he0 : 0 < e := hlo.trans_le he1
  have hquad : ∀ q : ℝ, B * |q| - q ^ 2 / (2 * e) ≤ hi * (B + 1) ^ 2 / 2 - |q| := fun q => by
    have h1 : q ^ 2 / (2 * hi) ≤ q ^ 2 / (2 * e) := by gcongr
    have h2 : 0 ≤ (|q| - hi * (B + 1)) ^ 2 / (2 * hi) := by positivity
    have h3 : (|q| - hi * (B + 1)) ^ 2 / (2 * hi) = q ^ 2 / (2 * hi) - (B + 1) * |q| + hi * (B + 1) ^ 2 / 2 := by
      rw [sub_sq, sq_abs]; field_simp
    linarith
  have h1e : 1 / e ≤ 1 / lo := one_div_le_one_div_of_le hlo he1
  -- pointwise domination
  have hdom : ∀ q, ker z q * exp (-(q * z) / e + |q| - q ^ 2 / (2 * e)) ≤
      2 * c₁ * exp (-(1 * |q|)) + c₁ * (|z| * exp (-(|z| / hi * |q|))) := by
    intro q
    have p1 : (if |z| ≤ 1 then (1:ℝ) else 0) * exp (-(q * z) / e + |q| - q ^ 2 / (2 * e)) ≤ c₁ * exp (-(1 * |q|)) := by
      split_ifs with h
      · rw [one_mul, hc₁, ← exp_add, exp_le_exp]
        have h4 : -(q * z) / e ≤ |q| * (1 / lo) := by
          rw [div_eq_mul_one_div]
          have h5 : -(q * z) ≤ |q| := by
            have := neg_abs_le (q * z); rw [abs_mul] at this; nlinarith [abs_nonneg q, abs_nonneg z]
          calc _ ≤ |q| * (1 / e) := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left h1e (abs_nonneg q)
        have h6 := hquad q
        have h7 : 0 ≤ 2 / lo := by positivity
        rw [hB] at h6 ⊢; nlinarith
      · rw [zero_mul]; positivity
    have p2 : (1 + |z|) * (if -(q * z) ≤ 1 then (1:ℝ) else 0) * exp (-(q * z) / e + |q| - q ^ 2 / (2 * e)) ≤
        c₁ * exp (-(1 * |q|)) + c₁ * (|z| * exp (-(|z| / hi * |q|))) := by
      split_ifs with h
      · have h8 : -(q * z) / e ≤ 2 / lo - |q * z| / hi := by
          rcases le_or_gt 0 (q * z) with hqz | hqz
          · rw [abs_of_nonneg hqz, neg_div]
            have : q * z / hi ≤ q * z / e := by gcongr
            have : 0 ≤ 2 / lo := by positivity
            linarith
          · rw [abs_of_neg hqz]
            have a1 : -(q * z) / e ≤ 1 / lo := (div_le_div_of_nonneg_right h he0.le).trans h1e
            have a2 : -(q * z) / hi ≤ 1 / lo := (div_le_div₀ zero_le_one h hlo hhi)
            have : 2 / lo = 1 / lo + 1 / lo := by ring
            linarith
        have hB1 : 1 ≤ B := by rw [hB]; have : 0 ≤ 1 / lo := by positivity
                               linarith
        have h9 : |q| - q ^ 2 / (2 * e) ≤ hi * (B + 1) ^ 2 / 2 - |q| := by
          have := hquad q; nlinarith [abs_nonneg q]
        have hE : exp (-(q * z) / e + |q| - q ^ 2 / (2 * e)) ≤ c₁ * exp (-(1 * |q|)) * exp (-(|z| / hi * |q|)) := by
          rw [hc₁, ← exp_add, ← exp_add, exp_le_exp]
          have : |q * z| / hi = |z| / hi * |q| := by rw [abs_mul]; ring
          linarith
        have hl1 : exp (-(1 * |q|)) ≤ 1 := exp_le_one_iff.2 (by linarith [abs_nonneg q])
        have hl2 : exp (-(|z| / hi * |q|)) ≤ 1 := exp_le_one_iff.2 (by have : 0 ≤ |z| / hi * |q| := by positivity
                                                                       linarith)
        have hc0 : 0 < c₁ := exp_pos _
        rw [mul_one, add_mul, one_mul]
        refine add_le_add (hE.trans (mul_le_of_le_one_right (by positivity) hl2)) ?_
        calc _ ≤ |z| * (c₁ * exp (-(1 * |q|)) * exp (-(|z| / hi * |q|))) := mul_le_mul_of_nonneg_left hE (abs_nonneg z)
          _ = c₁ * (|z| * exp (-(|z| / hi * |q|))) * exp (-(1 * |q|)) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hl1
      · rw [mul_zero, zero_mul]; positivity
    unfold ker
    rw [add_mul]; linarith
  calc _ ≤ ∫⁻ q, (ENNReal.ofReal (2 * c₁) * ENNReal.ofReal (exp (-(1 * |q|))) +
        ENNReal.ofReal (c₁ * |z|) * ENNReal.ofReal (exp (-(|z| / hi * |q|)))) := by
        refine lintegral_mono fun q => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((hdom q).trans (le_of_eq (by ring)))
    _ = ENNReal.ofReal (2 * c₁) * ENNReal.ofReal (2 / 1) +
        ENNReal.ofReal (c₁ * |z|) * ∫⁻ q, ENNReal.ofReal (exp (-(|z| / hi * |q|))) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_exp_abs one_pos]
    _ ≤ ENNReal.ofReal (c₁ * 4) + ENNReal.ofReal (c₁ * (2 * hi)) := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        · rcases eq_or_ne z 0 with rfl | hz
          · simp
          · have hz' : 0 < |z| := abs_pos.2 hz
            rw [lintegral_exp_abs (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine le_of_eq (congrArg _ ?_); field_simp
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
