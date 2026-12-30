import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.CoverThomas
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Defs
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Constants
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.BinaryCertData

/-!
# Self-Contained Rational Binary Adder MAC Converse (Lemma 1)

Formalizes Lemma 1 (`lem:binary-converse`, Appendix A) of
"Two-Sided Bounds and Small-Blocklength Optima for the Zero-Error Ternary Adder Channel":
- `gBin`: the piecewise-polynomial concave upper bound `g(q)` on `[0, 1]`,
  with monotonicity on `[0, 1/2]` and global concavity on `[0, 1]`.
- `shannonEntropy_binarySum_le_gBin`: for any independent bits `X ~ Bern(α)` and `Y ~ Bern(β)`
  with disagreement probability `q = α(1-β) + (1-α)β`, `H(X + Y) ≤ g(q)`.
- Survivor entropy bound `log₂ |P_S| ≤ |S| + (n - |S|) g(q̄_S)` and trivial bound `|P_S| ≤ 3^(n - |S|)`.
- Sequential coordinate projection + 594-batch pure-integer certificate (`binaryCert_valid`),
  establishing `zeroErrorSumCap 2 ≤ 1.481`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

/-! ### Step 2: Concave single-coordinate sum-entropy bound `gBin` -/

/-- Auxiliary polynomial `φ(w) = (w + w²/6 + w³/15) / 0.6932` on `[0, ∞)`. -/
noncomputable def phiBin (w : ℝ) : ℝ :=
  (w + w ^ 2 / 6 + w ^ 3 / 15) / ((6932 : ℝ) / 10000)

/-- Piecewise-polynomial concave upper bound `g(q)` from Appendix A (equation (12)). -/
noncomputable def gBin (q : ℝ) : ℝ :=
  2 - q - phiBin (max 0 (1 - 2 * q))

lemma phiBin_mono : MonotoneOn phiBin (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold phiBin
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  have hcb : x ^ 3 ≤ y ^ 3 := by nlinarith
  linarith

lemma phiBin_convex : ConvexOn ℝ (Set.Ici 0) phiBin := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  unfold phiBin
  simp only [smul_eq_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [show a = 1 - b by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hcb : (a * x + b * y) ^ 3 ≤ a * x ^ 3 + b * y ^ 3 := by
    have : a * x ^ 3 + b * y ^ 3 - (a * x + b * y) ^ 3 =
        a * b * (x - y) ^ 2 * ((1 + a) * x + (1 + b) * y) := by
      rw [show a = 1 - b by linarith]; ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 * ((1 + a) * x + (1 + b) * y) := by positivity
    linarith
  linarith

/-- Global concavity of `gBin` on `[0, 1]`. -/
lemma gBin_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) gBin := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  unfold gBin
  simp only [smul_eq_mul]
  have hw_le : max 0 (1 - 2 * (a * x + b * y)) ≤
      a * max 0 (1 - 2 * x) + b * max 0 (1 - 2 * y) := by
    apply max_le
    · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
    · have h1 : 1 - 2 * (a * x + b * y) = a * (1 - 2 * x) + b * (1 - 2 * y) := by
        have : a + b = 1 := hab; nlinarith
      rw [h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
                       (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  have hphi : phiBin (max 0 (1 - 2 * (a * x + b * y))) ≤
      a * phiBin (max 0 (1 - 2 * x)) + b * phiBin (max 0 (1 - 2 * y)) := by
    have h1 : (0 : ℝ) ≤ max 0 (1 - 2 * x) := le_max_left _ _
    have h2 : (0 : ℝ) ≤ max 0 (1 - 2 * y) := le_max_left _ _
    have h3 : (0 : ℝ) ≤ max 0 (1 - 2 * (a * x + b * y)) := le_max_left _ _
    have h4 : (0 : ℝ) ≤ a * max 0 (1 - 2 * x) + b * max 0 (1 - 2 * y) :=
      add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
    calc phiBin (max 0 (1 - 2 * (a * x + b * y)))
        ≤ phiBin (a * max 0 (1 - 2 * x) + b * max 0 (1 - 2 * y)) :=
          phiBin_mono h3 h4 hw_le
      _ ≤ a * phiBin (max 0 (1 - 2 * x)) + b * phiBin (max 0 (1 - 2 * y)) := by
          simpa [smul_eq_mul] using phiBin_convex.2 h1 h2 ha hb hab
  have hlin : a * (2 - x) + b * (2 - y) = 2 - (a * x + b * y) := by nlinarith
  linarith

/-- Monotonicity of `gBin` on `[0, 1/2]`. -/
lemma gBin_monotoneOn_half : MonotoneOn gBin (Set.Icc 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hle
  unfold gBin phiBin
  have hw1 : max 0 (1 - 2 * q₁) = 1 - 2 * q₁ := max_eq_right (by linarith [hq₁.2])
  have hw2 : max 0 (1 - 2 * q₂) = 1 - 2 * q₂ := max_eq_right (by linarith [hq₂.2])
  rw [hw1, hw2]
  set w₁ := 1 - 2 * q₁
  set w₂ := 1 - 2 * q₂
  have hw20 : 0 ≤ w₂ := by dsimp [w₂]; linarith [hq₂.2]
  have hw12 : w₂ ≤ w₁ := by dsimp [w₁, w₂]; linarith
  have hdiff_q : q₂ - q₁ = (w₁ - w₂) / 2 := by dsimp [w₁, w₂]; ring
  have hdiff_phi :
      (w₁ + w₁ ^ 2 / 6 + w₁ ^ 3 / 15) - (w₂ + w₂ ^ 2 / 6 + w₂ ^ 3 / 15) ≥ w₁ - w₂ := by
    have h2 : w₂ ^ 2 ≤ w₁ ^ 2 := by nlinarith
    have h3 : w₂ ^ 3 ≤ w₁ ^ 3 := by nlinarith
    linarith
  have hdiv : (w₁ - w₂) / ((6932 : ℝ) / 10000) ≥ (w₁ - w₂) / 2 := by
    have : 0 ≤ w₁ - w₂ := by linarith
    have : (1 : ℝ) / 2 ≤ 1 / ((6932 : ℝ) / 10000) := by norm_num
    nlinarith
  have hdiv2 : ((w₁ + w₁ ^ 2 / 6 + w₁ ^ 3 / 15) - (w₂ + w₂ ^ 2 / 6 + w₂ ^ 3 / 15)) / ((6932 : ℝ) / 10000) ≥
      (w₁ - w₂) / ((6932 : ℝ) / 10000) :=
    div_le_div_of_nonneg_right hdiff_phi (by norm_num)
  linarith

/-- Lower bound for `1 - h₂(p)` in terms of `w = (1 - 2p)²`:
    `(w + w²/6 + w³/15) / (2 ln 2) ≤ 1 - h₂(p)` for `p ∈ [0, 1]`. -/
lemma one_sub_binaryEntropy_ge_deg3 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((1 - 2 * p) ^ 2 + (1 - 2 * p) ^ 4 / 6 + (1 - 2 * p) ^ 6 / 15) / (2 * Real.log 2) ≤
      1 - binaryEntropy p := by
  -- Reduce to `x = |1 - 2p| ∈ [0, 1]` by symmetry `h₂(p) = h₂(1 - p)`.
  suffices hmain : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (x ^ 2 + x ^ 4 / 6 + x ^ 6 / 15) / 2 ≤
        Real.log 2 * (1 - binaryEntropy ((1 - x) / 2)) by
    by_cases hp : p ≤ 1 / 2
    · have hx0 : 0 ≤ 1 - 2 * p := by linarith
      have hx1 : 1 - 2 * p ≤ 1 := by linarith
      have h := hmain (1 - 2 * p) hx0 hx1
      have hpeq : (1 - (1 - 2 * p)) / 2 = p := by ring
      rw [hpeq] at h
      rw [div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)]
      linarith
    · have hx0 : 0 ≤ 2 * p - 1 := by linarith
      have hx1 : 2 * p - 1 ≤ 1 := by linarith
      have h := hmain (2 * p - 1) hx0 hx1
      have hpeq : (1 - (2 * p - 1)) / 2 = 1 - p := by ring
      rw [hpeq] at h
      have hsym : binaryEntropy (1 - p) = binaryEntropy p := by
        unfold binaryEntropy; rw [sub_sub_cancel, add_comm]
      rw [hsym] at h
      have h2 : (2 * p - 1) ^ 2 = (1 - 2 * p) ^ 2 := by ring
      have h4 : (2 * p - 1) ^ 4 = (1 - 2 * p) ^ 4 := by ring
      have h6 : (2 * p - 1) ^ 6 = (1 - 2 * p) ^ 6 := by ring
      rw [h2, h4, h6] at h
      rw [div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)]
      linarith
  intro x hx0 hx1
  -- Handle `x = 1` separately (`binaryEntropy 0 = 0`, LHS = (1 + 1/6 + 1/15)/2 = 37/60 < 0.6931 < ln 2)
  by_cases hx_eq1 : x = 1
  · subst hx_eq1
    have h0 : binaryEntropy ((1 - 1) / 2) = 0 := by
      simp [binaryEntropy, negPLogP, log2]
    rw [h0]; linarith [ln2_gt_06931]
  have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq1
  -- On `[0, 1)`, `Real.log 2 * (1 - binaryEntropy ((1 - x) / 2))` equals
  -- `((1 - x)/2) * log(1 - x) + ((1 + x)/2) * log(1 + x)`!
  have hrew : ∀ t : ℝ, 0 ≤ t → t < 1 →
      Real.log 2 * (1 - binaryEntropy ((1 - t) / 2)) =
        ((1 - t) / 2) * Real.log (1 - t) + ((1 + t) / 2) * Real.log (1 + t) := by
    intro t ht0 ht1
    have h1 : 0 < (1 - t) / 2 := by linarith
    have h2 : 0 < (1 + t) / 2 := by linarith
    have h1sub : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
    unfold binaryEntropy negPLogP log2
    rw [h1sub, if_neg (not_le_of_gt h1), if_neg (not_le_of_gt h2)]
    rw [Real.log_div (by linarith : 1 - t ≠ 0) (by norm_num),
        Real.log_div (by linarith : 1 + t ≠ 0) (by norm_num)]
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
    field_simp; ring
  rw [hrew x hx0 hx_lt1]
  -- Define `F(t) = ((1-t)/2) log(1-t) + ((1+t)/2) log(1+t) - (t^2/2 + t^4/12 + t^6/30)`
  -- `F(0) = 0`, `F'(t) = (1/2) log((1+t)/(1-t)) - (t + t^3/3 + t^5/5)`
  -- `G(t) = F'(t)` has `G(0) = 0` and `G'(t) = 1/(1-t^2) - (1 + t^2 + t^4) = t^6/(1-t^2) ≥ 0`!
  let G : ℝ → ℝ := fun t => (1 / 2) * Real.log ((1 + t) / (1 - t)) - (t + t ^ 3 / 3 + t ^ 5 / 5)
  have hG_deriv : ∀ t : ℝ, 0 ≤ t → t < 1 → HasDerivAt G (t ^ 6 / (1 - t ^ 2)) t := by
    intro t ht0 ht1
    have h1mt : 1 - t ≠ 0 := by linarith
    have h1pt : 1 + t ≠ 0 := by linarith
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hdiv : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1pt h1mt
    have hlog : HasDerivAt (fun s : ℝ => (1 / 2) * Real.log ((1 + s) / (1 - s))) (1 / (1 - t ^ 2)) t := by
      have hn : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hq : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        convert hn.div hd h1mt using 1; field_simp; ring
      have hl := (hq.log hdiv).const_mul (1 / 2 : ℝ)
      convert hl using 1; field_simp; ring
    have hpoly : HasDerivAt (fun s : ℝ => s + s ^ 3 / 3 + s ^ 5 / 5) (1 + t ^ 2 + t ^ 4) t := by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      exact ((hasDerivAt_id' t).add h3).add h5
    have hsub := hlog.sub hpoly
    convert hsub using 1
    field_simp; ring
  have hG_nonneg : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 ≤ G t := by
    intro t ht0 ht1
    have hG0 : G 0 = 0 := by simp [G]
    rw [← hG0]
    have hmono : MonotoneOn G (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · intro s hs; exact (hG_deriv s hs.1 (lt_of_le_of_lt hs.2 ht1)).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        exact (hG_deriv s hs.1.le (lt_trans hs.2 ht1)).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hG_deriv s hs.1.le (lt_trans hs.2 ht1)).deriv]
        have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, lt_trans hs.2 ht1]
        positivity
    exact hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  let F : ℝ → ℝ := fun t =>
    ((1 - t) / 2) * Real.log (1 - t) + ((1 + t) / 2) * Real.log (1 + t) -
      (t ^ 2 + t ^ 4 / 6 + t ^ 6 / 15) / 2
  have hF_deriv : ∀ t : ℝ, 0 ≤ t → t < 1 → HasDerivAt F (G t) t := by
    intro t ht0 ht1
    have h1mt : 1 - t ≠ 0 := by linarith
    have h1pt : 1 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => ((1 - s) / 2) * Real.log (1 - s))
        ((-1 / 2) * Real.log (1 - t) - 1 / 2) t := by
      have ha : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-1 / 2) t := by
        simpa using ((hasDerivAt_id' t).const_sub (1 : ℝ)).div_const (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1mt
      convert ha.mul hb using 1; field_simp; ring
    have hd2 : HasDerivAt (fun s : ℝ => ((1 + s) / 2) * Real.log (1 + s))
        ((1 / 2) * Real.log (1 + t) + 1 / 2) t := by
      have ha : HasDerivAt (fun s : ℝ => (1 + s) / 2) (1 / 2) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).div_const (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1pt
      convert ha.mul hb using 1; field_simp
    have hd3 : HasDerivAt (fun s : ℝ => (s ^ 2 + s ^ 4 / 6 + s ^ 6 / 15) / 2)
        (t + t ^ 3 / 3 + t ^ 5 / 5) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
      have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 6) (4 * t ^ 3 / 6) t := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 4 t).div_const (6 : ℝ)
      have h6 : HasDerivAt (fun s : ℝ => s ^ 6 / 15) (6 * t ^ 5 / 15) t := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 6 t).div_const (15 : ℝ)
      convert ((h2.add h4).add h6).div_const (2 : ℝ) using 1; ring
    have hcomb := (hd1.add hd2).sub hd3
    convert hcomb using 1
    unfold G; rw [Real.log_div h1pt h1mt]; ring
  suffices hF : 0 ≤ F x by dsimp only [F] at hF; linarith
  have hF0 : F 0 = 0 := by simp [F]
  rw [← hF0]
  have hmono : MonotoneOn F (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · intro s hs; exact (hF_deriv s hs.1 (lt_of_le_of_lt hs.2 hx_lt1)).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (hF_deriv s hs.1.le (lt_trans hs.2 hx_lt1)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hF_deriv s hs.1.le (lt_trans hs.2 hx_lt1)).deriv]
      exact hG_nonneg s hs.1.le (lt_trans hs.2 hx_lt1)
  exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0

/-- `binaryEntropy` is symmetric (`h₂(1 - s) = h₂(s)`) and bounded by `1`. -/
lemma binaryEntropy_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : binaryEntropy s ≤ 1 := by
  have h := one_sub_binaryEntropy_ge_deg3 hs0 hs1
  have hnn : 0 ≤ ((1 - 2 * s) ^ 2 + (1 - 2 * s) ^ 4 / 6 + (1 - 2 * s) ^ 6 / 15) / (2 * Real.log 2) := by
    have := ln2_pos; positivity
  linarith

/-- `binaryEntropy` is monotone increasing on `[0, 1/2]`. -/
lemma binaryEntropy_monotoneOn_half : MonotoneOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
  · -- Continuity on [0, 1/2]
    intro s hs
    have hc1 : Continuous (fun t : ℝ => -(t * Real.log t) / Real.log 2) :=
      (Real.continuous_mul_log.neg).div_const _
    have hc2 : Continuous (fun t : ℝ => -((1 - t) * Real.log (1 - t)) / Real.log 2) :=
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg).div_const _
    have hceq : ContinuousOn (fun t : ℝ => -(t * Real.log t) / Real.log 2 + -((1 - t) * Real.log (1 - t)) / Real.log 2)
        (Set.Icc 0 (1 / 2)) := (hc1.add hc2).continuousOn
    have heq_on : Set.EqOn binaryEntropy
        (fun t : ℝ => -(t * Real.log t) / Real.log 2 + -((1 - t) * Real.log (1 - t)) / Real.log 2)
        (Set.Icc 0 (1 / 2)) := by
      intro t ht
      unfold binaryEntropy negPLogP log2
      have h1 : (if t ≤ 0 then 0 else -t * (Real.log t / Real.log 2)) = -(t * Real.log t) / Real.log 2 := by
        by_cases h : t ≤ 0
        · have ht0 : t = 0 := le_antisymm h ht.1; simp [h, ht0]
        · rw [if_neg h]; ring
      have h2 : (if 1 - t ≤ 0 then 0 else -(1 - t) * (Real.log (1 - t) / Real.log 2)) =
          -((1 - t) * Real.log (1 - t)) / Real.log 2 := by
        have : 0 < 1 - t := by linarith [ht.2]
        rw [if_neg (not_le_of_gt this)]; ring
      rw [h1, h2]
    exact (hceq.congr heq_on) s hs
  · intro s hs; rw [interior_Icc] at hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun t : ℝ => -(t * Real.log t) / Real.log 2)
        (-(Real.log s + 1) / Real.log 2) s := by
      have := ((hasDerivAt_id' s).mul (Real.hasDerivAt_log hs0.ne')).neg.div_const (Real.log 2)
      convert this using 1; field_simp
    have hd2 : HasDerivAt (fun t : ℝ => -((1 - t) * Real.log (1 - t)) / Real.log 2)
        ((Real.log (1 - s) + 1) / Real.log 2) s := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - s)) s := by
        simpa using ha.log hs1.ne'
      have := (ha.mul hb).neg.div_const (Real.log 2)
      convert this using 1; field_simp; ring
    have heq : binaryEntropy =ᶠ[nhds s]
        (fun t : ℝ => -(t * Real.log t) / Real.log 2 + -((1 - t) * Real.log (1 - t)) / Real.log 2) := by
      filter_upwards [Ioo_mem_nhds hs0 (by linarith [hs.2] : s < 1)] with t ht
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le_of_gt ht.1), if_neg (not_le_of_gt (by linarith [ht.2] : 0 < 1 - t))]
      ring
    exact ((hd1.add hd2).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro s hs; rw [interior_Icc] at hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun t : ℝ => -(t * Real.log t) / Real.log 2)
        (-(Real.log s + 1) / Real.log 2) s := by
      have := ((hasDerivAt_id' s).mul (Real.hasDerivAt_log hs0.ne')).neg.div_const (Real.log 2)
      convert this using 1; field_simp
    have hd2 : HasDerivAt (fun t : ℝ => -((1 - t) * Real.log (1 - t)) / Real.log 2)
        ((Real.log (1 - s) + 1) / Real.log 2) s := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - s)) s := by
        simpa using ha.log hs1.ne'
      have := (ha.mul hb).neg.div_const (Real.log 2)
      convert this using 1; field_simp; ring
    have heq : binaryEntropy =ᶠ[nhds s]
        (fun t : ℝ => -(t * Real.log t) / Real.log 2 + -((1 - t) * Real.log (1 - t)) / Real.log 2) := by
      filter_upwards [Ioo_mem_nhds hs0 (by linarith [hs.2] : s < 1)] with t ht
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le_of_gt ht.1), if_neg (not_le_of_gt (by linarith [ht.2] : 0 < 1 - t))]
      ring
    rw [((hd1.add hd2).congr_of_eventuallyEq heq).deriv]
    have hsimp : -(Real.log s + 1) / Real.log 2 + (Real.log (1 - s) + 1) / Real.log 2 =
        (Real.log (1 - s) - Real.log s) / Real.log 2 := by ring
    rw [hsimp]
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hs0 (by linarith [hs.2]))) ln2_pos.le

/-- `binaryEntropy` increases with `s * (1 - s)` on `[0, 1]`. -/
lemma binaryEntropy_le_of_mul_le {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hmul : s * (1 - s) ≤ t * (1 - t)) :
    binaryEntropy s ≤ binaryEntropy t := by
  have hsym : ∀ u : ℝ, binaryEntropy (1 - u) = binaryEntropy u := fun u => by
    unfold binaryEntropy; rw [sub_sub_cancel, add_comm]
  set s' := min s (1 - s)
  set t' := min t (1 - t)
  have hs'0 : 0 ≤ s' := le_min hs0 (by linarith)
  have hs'h : s' ≤ 1 / 2 := by dsimp [s']; rcases le_total s (1 - s) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
  have ht'0 : 0 ≤ t' := le_min ht0 (by linarith)
  have ht'h : t' ≤ 1 / 2 := by dsimp [t']; rcases le_total t (1 - t) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith
  have hs'eq : binaryEntropy s' = binaryEntropy s := by
    dsimp [s']; rcases le_total s (1 - s) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hsym]
  have ht'eq : binaryEntropy t' = binaryEntropy t := by
    dsimp [t']; rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hsym]
  have hprod_s : s' * (1 - s') = s * (1 - s) := by
    dsimp [s']; rcases le_total s (1 - s) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> ring
  have hprod_t : t' * (1 - t') = t * (1 - t) := by
    dsimp [t']; rcases le_total t (1 - t) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> ring
  have hle : s' ≤ t' := by nlinarith
  rw [← hs'eq, ← ht'eq]
  exact binaryEntropy_monotoneOn_half ⟨hs'0, hs'h⟩ ⟨ht'0, ht'h⟩ hle

/-- Sum distribution of two independent bits `X ~ Bern(α)` and `Y ~ Bern(β)` on `Fin 3`. -/
def binarySumDist (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ProbDist (Fin 3) where
  pmf
    | ⟨0, _⟩ => (1 - α) * (1 - β)
    | ⟨1, _⟩ => α * (1 - β) + (1 - α) * β
    | ⟨2, _⟩ => α * β
  nonneg k := by fin_cases k <;> dsimp <;> nlinarith
  sum_one := by rw [Fin.sum_univ_three]; dsimp; ring

set_option maxHeartbeats 800000 in
/-- Step 2 of Appendix A: `H(X + Y) ≤ gBin(P(X + Y = 1))` for any independent bits `X, Y`. -/
theorem shannonEntropy_binarySum_le_gBin {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    shannonEntropy (binarySumDist α β hα0 hα1 hβ0 hβ1) ≤
      gBin (α * (1 - β) + (1 - α) * β) := by
  set q := α * (1 - β) + (1 - α) * β
  set r0 := (1 - α) * (1 - β)
  set r2 := α * β
  have hr0_nn : 0 ≤ r0 := mul_nonneg (by linarith) (by linarith)
  have hr2_nn : 0 ≤ r2 := mul_nonneg hα0 hβ0
  have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
  have hsum : r0 + r2 = 1 - q := by dsimp [r0, r2, q]; ring
  have hq1 : q ≤ 1 := by linarith
  -- Grouping identity: H(X + Y) = h₂(q) + (1 - q) * h₂(r0 / (1 - q)) when q < 1
  have hgroup : ∀ hq_lt1 : q < 1,
      shannonEntropy (binarySumDist α β hα0 hα1 hβ0 hβ1) =
        binaryEntropy q + (1 - q) * binaryEntropy (r0 / (1 - q)) := by
    intro hq_lt1
    have h1mq : 0 < 1 - q := by linarith
    have hs1 : 1 - r0 / (1 - q) = r2 / (1 - q) := by field_simp; linarith
    unfold shannonEntropy binaryEntropy negPLogP
    rw [Fin.sum_univ_three, hs1]
    change (if r0 ≤ 0 then 0 else -r0 * log2 r0) +
           (if q ≤ 0 then 0 else -q * log2 q) +
           (if r2 ≤ 0 then 0 else -r2 * log2 r2) = _
    have hsplit_term : ∀ a : ℝ, 0 ≤ a →
        (if a ≤ 0 then 0 else -a * log2 a) =
        (1 - q) * (if a / (1 - q) ≤ 0 then 0 else -(a / (1 - q)) * log2 (a / (1 - q))) -
          a * log2 (1 - q) := by
      intro a ha
      by_cases ha0 : a ≤ 0
      · have hae : a = 0 := le_antisymm ha0 ha; simp [ha0, hae]
      · have hap : 0 < a := lt_of_not_ge ha0
        have hdp : 0 < a / (1 - q) := div_pos hap h1mq
        rw [if_neg ha0, if_neg (not_le_of_gt hdp)]
        have hlog : log2 (a / (1 - q)) = log2 a - log2 (1 - q) := by
          unfold log2; rw [Real.log_div hap.ne' h1mq.ne', sub_div]
        rw [hlog]; field_simp; ring
    rw [hsplit_term r0 hr0_nn, hsplit_term r2 hr2_nn, if_neg (not_le_of_gt h1mq)]
    linarith [hsum]
  by_cases hq_half : 1 / 2 ≤ q
  · -- Case `q ≥ 1/2`: `gBin q = 2 - q`
    have hg : gBin q = 2 - q := by
      unfold gBin phiBin
      rw [max_eq_left (by linarith)]; norm_num
    rw [hg]
    by_cases hq_eq1 : q = 1
    · have hr0_0 : r0 = 0 := by linarith
      have hr2_0 : r2 = 0 := by linarith
      unfold shannonEntropy negPLogP log2
      rw [Fin.sum_univ_three]
      change (if r0 ≤ 0 then 0 else -r0 * (Real.log r0 / Real.log 2)) +
             (if q ≤ 0 then 0 else -q * (Real.log q / Real.log 2)) +
             (if r2 ≤ 0 then 0 else -r2 * (Real.log r2 / Real.log 2)) ≤ 2 - q
      rw [hr0_0, hr2_0, hq_eq1]; simp
    · have hq_lt1 : q < 1 := lt_of_le_of_ne hq1 hq_eq1
      rw [hgroup hq_lt1]
      have hs0 : 0 ≤ r0 / (1 - q) := div_nonneg hr0_nn (by linarith)
      have hs1 : r0 / (1 - q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hh1 := binaryEntropy_le_one hq0 hq1
      have hh2 := binaryEntropy_le_one hs0 hs1
      nlinarith
  · -- Case `q < 1/2`
    push_neg at hq_half
    have hq_lt1 : q < 1 := by linarith
    have h1mq : 0 < 1 - q := by linarith
    rw [hgroup hq_lt1]
    set w := 1 - 2 * q
    have hw_pos : 0 < w := by dsimp [w]; linarith
    have hw_le1 : w ≤ 1 := by dsimp [w]; linarith
    set p := (1 - Real.sqrt w) / 2
    have hsqw : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw_pos.le
    have hp0 : 0 ≤ p := by
      have : Real.sqrt w ≤ 1 := by rw [Real.sqrt_le_one]; exact hw_le1
      dsimp [p]; linarith
    have hp_half : p ≤ 1 / 2 := by
      have : 0 ≤ Real.sqrt w := Real.sqrt_nonneg w
      dsimp [p]; linarith
    have hp1 : p ≤ 1 := by linarith
    have h2p : 2 * p * (1 - p) = q := by
      dsimp [p]; nlinarith [hsqw]
    have h1m2p : (1 - 2 * p) ^ 2 = w := by
      dsimp [p]; nlinarith [hsqw]
    set s := r0 / (1 - q)
    set s0 := (1 - p) ^ 2 / (1 - q)
    have hs0 : 0 ≤ s := div_nonneg hr0_nn h1mq.le
    have hs1 : s ≤ 1 := by rw [div_le_one h1mq]; linarith
    have hs0_0 : 0 ≤ s0 := div_nonneg (sq_nonneg _) h1mq.le
    have hs0_1 : s0 ≤ 1 := by
      rw [div_le_one h1mq]
      have : (1 - p) ^ 2 + p ^ 2 = 1 - q := by nlinarith [h2p]
      nlinarith [sq_nonneg p]
    -- AM-GM: r0 * r2 = (α(1-β)) * ((1-α)β) ≤ q^2 / 4 = p^2 (1-p)^2
    have hprod_le : s * (1 - s) ≤ s0 * (1 - s0) := by
      have h1 : s * (1 - s) = r0 * r2 / (1 - q) ^ 2 := by
        dsimp [s]; field_simp; nlinarith [hsum]
      have h2 : s0 * (1 - s0) = (q ^ 2 / 4) / (1 - q) ^ 2 := by
        have h1ms0 : 1 - s0 = p ^ 2 / (1 - q) := by
          have hpp : (1 - p) ^ 2 + p ^ 2 = 1 - q := by nlinarith [h2p]
          dsimp [s0]; rw [one_sub_div h1mq.ne']; congr 1; linarith
        rw [h1ms0]; dsimp [s0]; rw [div_mul_div_comm, ← sq]
        congr 1; rw [← h2p]; ring
      rw [h1, h2]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have : q ^ 2 - 4 * (r0 * r2) = (α * (1 - β) - (1 - α) * β) ^ 2 := by
        dsimp [q, r0, r2]; ring
      nlinarith [sq_nonneg (α * (1 - β) - (1 - α) * β)]
    have hcomp : binaryEntropy s ≤ binaryEntropy s0 :=
      binaryEntropy_le_of_mul_le hs0 hs1 hs0_0 hs0_1 hprod_le
    -- Exact identity: h₂(q) + (1 - q) h₂(s0) = 2 h₂(p) - q
    have hiid : binaryEntropy q + (1 - q) * binaryEntropy s0 = 2 * binaryEntropy p - q := by
      -- Both sides equal `shannonEntropy (binarySumDist p p ...)`!
      -- Verify directly: for `p = 0`, `q = 0, s0 = 1`, both sides are 0;
      -- for `0 < p`, expand `log2`.
      by_cases hp_zero : p = 0
      · have hq0' : q = 0 := by rw [← h2p, hp_zero]; ring
        have hs0' : s0 = 1 := by dsimp [s0]; rw [hp_zero, hq0']; norm_num
        rw [hp_zero, hq0', hs0']; simp [binaryEntropy, negPLogP, log2]
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
        have h1mp_pos : 0 < 1 - p := by linarith
        have hq_pos : 0 < q := by rw [← h2p]; positivity
        have hs0_pos : 0 < s0 := div_pos (sq_pos_of_pos h1mp_pos) h1mq
        have h1ms0 : 1 - s0 = p ^ 2 / (1 - q) := by
          have : (1 - p) ^ 2 + p ^ 2 = 1 - q := by nlinarith [h2p]
          dsimp [s0]; field_simp; linarith
        have h1ms0_pos : 0 < 1 - s0 := by rw [h1ms0]; exact div_pos (sq_pos_of_pos hp_pos) h1mq
        unfold binaryEntropy negPLogP
        rw [if_neg (not_le_of_gt hq_pos), if_neg (not_le_of_gt h1mq),
            if_neg (not_le_of_gt hs0_pos), if_neg (not_le_of_gt h1ms0_pos),
            if_neg (not_le_of_gt hp_pos), if_neg (not_le_of_gt h1mp_pos), h1ms0]
        have hlog_q : log2 q = 1 + log2 p + log2 (1 - p) := by
          rw [← h2p]; unfold log2
          rw [Real.log_mul (by positivity) h1mp_pos.ne', Real.log_mul (by norm_num) hp_pos.ne']
          have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
          field_simp
        have hlog_s0 : log2 s0 = 2 * log2 (1 - p) - log2 (1 - q) := by
          dsimp [s0]; unfold log2
          rw [Real.log_div (sq_pos_of_pos h1mp_pos).ne' h1mq.ne', Real.log_pow]
          push_cast; ring
        have hlog_1ms0 : log2 (p ^ 2 / (1 - q)) = 2 * log2 p - log2 (1 - q) := by
          unfold log2
          rw [Real.log_div (sq_pos_of_pos hp_pos).ne' h1mq.ne', Real.log_pow]
          push_cast; ring
        rw [hlog_q, hlog_s0, hlog_1ms0]
        have hpp : (1 - p) ^ 2 + p ^ 2 = 1 - q := by rw [← h2p]; ring
        have hdiv1 : (1 - q) * s0 = (1 - p) ^ 2 := by
          dsimp [s0]; exact mul_div_cancel₀ _ h1mq.ne'
        have hdiv2 : (1 - q) * (p ^ 2 / (1 - q)) = p ^ 2 := mul_div_cancel₀ _ h1mq.ne'
        have h1 : (1 - q) * (-s0 * (2 * log2 (1 - p) - log2 (1 - q)) + -(p ^ 2 / (1 - q)) * (2 * log2 p - log2 (1 - q))) =
            -(1 - p) ^ 2 * (2 * log2 (1 - p) - log2 (1 - q)) - p ^ 2 * (2 * log2 p - log2 (1 - q)) := by
          calc (1 - q) * (-s0 * (2 * log2 (1 - p) - log2 (1 - q)) + -(p ^ 2 / (1 - q)) * (2 * log2 p - log2 (1 - q)))
              = -((1 - q) * s0) * (2 * log2 (1 - p) - log2 (1 - q)) -
                ((1 - q) * (p ^ 2 / (1 - q))) * (2 * log2 p - log2 (1 - q)) := by ring
            _ = -(1 - p) ^ 2 * (2 * log2 (1 - p) - log2 (1 - q)) - p ^ 2 * (2 * log2 p - log2 (1 - q)) := by
                rw [hdiv1, hdiv2]
        rw [h1]
        have h2 : -q * (1 + log2 p + log2 (1 - p)) + -(1 - q) * log2 (1 - q) +
            (-(1 - p) ^ 2 * (2 * log2 (1 - p) - log2 (1 - q)) - p ^ 2 * (2 * log2 p - log2 (1 - q))) =
            -q - (q + 2 * p ^ 2) * log2 p - (q + 2 * (1 - p) ^ 2) * log2 (1 - p) +
            ((1 - p) ^ 2 + p ^ 2 - (1 - q)) * log2 (1 - q) := by ring
        rw [h2, hpp, sub_self, zero_mul, add_zero, ← h2p]
        ring
    -- Apply `one_sub_binaryEntropy_ge_deg3` and `ln 2 < 0.6932`
    have hdeg3 := one_sub_binaryEntropy_ge_deg3 hp0 hp1
    have hdeg3' : (w + w ^ 2 / 6 + w ^ 3 / 15) / ((6932 : ℝ) / 10000) ≤ 2 * (1 - binaryEntropy p) := by
      have hw2 : (1 - 2 * p) ^ 4 = w ^ 2 := by rw [show (1 - 2 * p) ^ 4 = ((1 - 2 * p) ^ 2) ^ 2 by ring, h1m2p]
      have hw3 : (1 - 2 * p) ^ 6 = w ^ 3 := by rw [show (1 - 2 * p) ^ 6 = ((1 - 2 * p) ^ 2) ^ 3 by ring, h1m2p]
      rw [h1m2p, hw2, hw3] at hdeg3
      have hnum_nn : 0 ≤ w + w ^ 2 / 6 + w ^ 3 / 15 := by positivity
      have hln2 := ln2_lt_06932
      have hdiv_le : (w + w ^ 2 / 6 + w ^ 3 / 15) / ((6932 : ℝ) / 10000) ≤
          (w + w ^ 2 / 6 + w ^ 3 / 15) / Real.log 2 :=
        div_le_div_of_nonneg_left hnum_nn ln2_pos hln2.le
      have h2 : (w + w ^ 2 / 6 + w ^ 3 / 15) / Real.log 2 =
          2 * ((w + w ^ 2 / 6 + w ^ 3 / 15) / (2 * Real.log 2)) := by ring
      linarith
    have hg_eq : gBin q = 2 - q - (w + w ^ 2 / 6 + w ^ 3 / 15) / ((6932 : ℝ) / 10000) := by
      unfold gBin phiBin; rw [max_eq_right hw_pos.le]
    rw [hg_eq]
    have hmul : (1 - q) * binaryEntropy s ≤ (1 - q) * binaryEntropy s0 :=
      mul_le_mul_of_nonneg_left hcomp h1mq.le
    calc binaryEntropy q + (1 - q) * binaryEntropy s
        ≤ binaryEntropy q + (1 - q) * binaryEntropy s0 := add_le_add le_rfl hmul
      _ = 2 * binaryEntropy p - q := hiid
      _ ≤ 2 - q - (w + w ^ 2 / 6 + w ^ 3 / 15) / ((6932 : ℝ) / 10000) := by
          have h := sub_le_sub_right (sub_le_sub_left hdeg3' 2) q
          have hL : 2 - 2 * (1 - binaryEntropy p) - q = 2 * binaryEntropy p - q := by ring
          have hR : 2 - (w + w ^ 2 / 6 + w ^ 3 / 15) / ((6932 : ℝ) / 10000) - q =
              2 - q - (w + w ^ 2 / 6 + w ^ 3 / 15) / ((6932 : ℝ) / 10000) := by ring
          rw [hL, hR] at h; exact h

/-! ### Step 3: Survivor set entropy bound and trivial output-count bound -/

/-- The surviving pair set `P_S = {(a, b) ∈ A × B : (a + b)_S = 1_S}`. -/
def survivorSet {n : ℕ} (A B : Finset (Fin n → Fin 2)) (S : Finset (Fin n)) :
    Finset ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
  (A ×ˢ B).filter (fun p => ∀ i ∈ S, (p.1 i).val + (p.2 i).val = 1)

/-- Trivial output-count bound: `|P_S| ≤ 3^(n - |S|)`. -/
lemma survivorSet_card_le_three_pow {n : ℕ} {A B : Finset (Fin n → Fin 2)} (hUD : IsUD 2 n A B)
    (S : Finset (Fin n)) :
    (survivorSet A B S).card ≤ 3 ^ (n - S.card) := by
  classical
  let sumRest (p : (Fin n → Fin 2) × (Fin n → Fin 2)) : {i : Fin n // i ∉ S} → Fin 3 :=
    fun i => ⟨(p.1 i.1).val + (p.2 i.1).val, by have := (p.1 i.1).isLt; have := (p.2 i.1).isLt; omega⟩
  have hinj : Set.InjOn sumRest (survivorSet A B S : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [survivorSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hsum : ∀ i : Fin n, (p₁.1 i).val + (p₁.2 i).val = (p₂.1 i).val + (p₂.2 i).val := by
      intro i
      by_cases hi : i ∈ S
      · rw [hp₁.2 i hi, hp₂.2 i hi]
      · have := congrArg Fin.val (congr_fun heq ⟨i, hi⟩)
        simpa [sumRest] using this
    obtain ⟨h1, h2⟩ := hUD.2.2 p₁.1 hp₁.1.1 p₂.1 hp₂.1.1 p₁.2 hp₁.1.2 p₂.2 hp₂.1.2 hsum
    exact Prod.ext h1 h2
  calc (survivorSet A B S).card
      = ((survivorSet A B S).image sumRest).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ({i : Fin n // i ∉ S} → Fin 3) := Finset.card_le_univ _
    _ = 3 ^ (n - S.card) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_coe]

/-- Disagreement fraction at coordinate `i` on `P_S`: `|{p ∈ P_S : p.1 i + p.2 i = 1}| / |P_S|`. -/
noncomputable def coordDisagreeProb {n : ℕ} (P : Finset ((Fin n → Fin 2) × (Fin n → Fin 2)))
    (i : Fin n) : ℝ :=
  ((P.filter (fun p => (p.1 i).val + (p.2 i).val = 1)).card : ℝ) / (P.card : ℝ)

/-- Average disagreement fraction over `i ∉ S`. -/
noncomputable def avgDisagreeProb {n : ℕ} (P : Finset ((Fin n → Fin 2) × (Fin n → Fin 2)))
    (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ Sᶜ, coordDisagreeProb P i) / ((n - S.card : ℕ) : ℝ)

/-- Survivor entropy bound (equation (13)): if `P_S` is nonempty and `|S| < n`, then
    `log₂ |P_S| ≤ |S| + (n - |S|) * gBin(q̄_S)`. -/
lemma survivorSet_log2_card_le {n : ℕ} {A B : Finset (Fin n → Fin 2)} (hUD : IsUD 2 n A B)
    (S : Finset (Fin n)) (hPne : (survivorSet A B S).Nonempty) (hSlt : S.card < n) :
    log2 ((survivorSet A B S).card : ℝ) ≤
      (S.card : ℝ) + ((n - S.card : ℕ) : ℝ) * gBin (avgDisagreeProb (survivorSet A B S) S) := by
  classical
  set P := survivorSet A B S
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
  -- Partition `P` by `u : {i : Fin n // i ∈ S} → Fin 2`, the restriction of `a` to `S`.
  let projS (p : (Fin n → Fin 2) × (Fin n → Fin 2)) : {i : Fin n // i ∈ S} → Fin 2 :=
    fun i => p.1 i.1
  let fib (u : {i : Fin n // i ∈ S} → Fin 2) : Finset ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
    P.filter (fun p => projS p = u)
  -- Each fiber `fib u` is a Cartesian product `Au ×ˢ Bu`!
  let Au (u : {i : Fin n // i ∈ S} → Fin 2) : Finset (Fin n → Fin 2) :=
    A.filter (fun a => ∀ i : {i : Fin n // i ∈ S}, a i.1 = u i)
  let Bu (u : {i : Fin n // i ∈ S} → Fin 2) : Finset (Fin n → Fin 2) :=
    B.filter (fun b => ∀ i : {i : Fin n // i ∈ S}, (u i).val + (b i.1).val = 1)
  have hfib_eq : ∀ u, fib u = Au u ×ˢ Bu u := by
    intro u; ext ⟨a, b⟩
    simp only [fib, P, survivorSet, Au, Bu, projS, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, h1⟩, hu⟩
      have hua : ∀ i : {i : Fin n // i ∈ S}, a i.1 = u i := fun i => congr_fun hu i
      exact ⟨⟨ha, hua⟩, ⟨hb, fun i => by rw [← hua i]; exact h1 i.1 i.2⟩⟩
    · rintro ⟨⟨ha, hua⟩, ⟨hb, hub⟩⟩
      refine ⟨⟨⟨ha, hb⟩, fun i hi => ?_⟩, funext hua⟩
      rw [hua ⟨i, hi⟩]; exact hub ⟨i, hi⟩
  -- For each nonempty fiber `fib u`, `log2 |fib u| ≤ ∑ i ∈ Sᶜ, gBin (coordDisagreeProb (fib u) i)`
  have hfib_bound : ∀ u, (fib u).Nonempty →
      log2 ((fib u).card : ℝ) ≤ ∑ i ∈ Sᶜ, gBin (coordDisagreeProb (fib u) i) := by
    intro u hne
    have hAu_ne : (Au u).Nonempty := by
      obtain ⟨⟨a, b⟩, hab⟩ := hne; rw [hfib_eq u, Finset.mem_product] at hab; exact ⟨a, hab.1⟩
    have hBu_ne : (Bu u).Nonempty := by
      obtain ⟨⟨a, b⟩, hab⟩ := hne; rw [hfib_eq u, Finset.mem_product] at hab; exact ⟨b, hab.2⟩
    -- Uniform distribution on `Au u × Bu u` projected to sums on `Sᶜ`
    haveI : Nonempty {a // a ∈ Au u} := ⟨⟨hAu_ne.choose, hAu_ne.choose_spec⟩⟩
    haveI : Nonempty {b // b ∈ Bu u} := ⟨⟨hBu_ne.choose, hBu_ne.choose_spec⟩⟩
    let Q : ProbDist ({a // a ∈ Au u} × {b // b ∈ Bu u}) := ProbDist.uniform
    -- Sum map `sumSc : (Au u × Bu u) → ({i // i ∉ S} → Fin 3)` is injective by UD!
    let sumSc (p : {a // a ∈ Au u} × {b // b ∈ Bu u}) : {i : Fin n // i ∉ S} → Fin 3 :=
      fun i => ⟨(p.1.1 i.1).val + (p.2.1 i.1).val, by have := (p.1.1 i.1).isLt; have := (p.2.1 i.1).isLt; omega⟩
    have hsumSc_inj : Function.Injective sumSc := by
      intro p₁ p₂ heq
      have hp₁ : (p₁.1.1, p₁.2.1) ∈ fib u := by rw [hfib_eq u]; exact Finset.mem_product.mpr ⟨p₁.1.2, p₁.2.2⟩
      have hp₂ : (p₂.1.1, p₂.2.1) ∈ fib u := by rw [hfib_eq u]; exact Finset.mem_product.mpr ⟨p₂.1.2, p₂.2.2⟩
      simp only [fib, P, survivorSet, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hfull : ∀ i : Fin n, (p₁.1.1 i).val + (p₁.2.1 i).val = (p₂.1.1 i).val + (p₂.2.1 i).val := by
        intro i
        by_cases hi : i ∈ S
        · rw [hp₁.1.2 i hi, hp₂.1.2 i hi]
        · have := congrArg Fin.val (congr_fun heq ⟨i, hi⟩)
          simpa [sumSc] using this
      obtain ⟨h1, h2⟩ := hUD.2.2 p₁.1.1 hp₁.1.1.1 p₂.1.1 hp₂.1.1.1 p₁.2.1 hp₁.1.1.2 p₂.2.1 hp₂.1.1.2 hfull
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    -- `log2 |fib u| = H(Q) = H(Q.map sumSc) ≤ ∑ i : {i // i ∉ S}, H((Q.map sumSc).map (fun f => f i))`
    have hH_Q : shannonEntropy Q = log2 ((fib u).card : ℝ) := by
      have h1 : shannonEntropy Q = log2 (Fintype.card ({a // a ∈ Au u} × {b // b ∈ Bu u}) : ℝ) := by
        exact (shannonEntropy_eq_log2_card_iff Q).mpr rfl
      rw [h1, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hfib_eq u, Finset.card_product, Nat.cast_mul]
    have hH_map : shannonEntropy (Q.map sumSc) = shannonEntropy Q := by
      unfold shannonEntropy
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image sumSc))]
      · rw [Finset.sum_image (fun x _ y _ h => hsumSc_inj h)]
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        dsimp [ProbDist.map]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [hsumSc_inj.ne hyx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · intro y _ hy
        have h0 : (Q.map sumSc).pmf y = 0 := by
          dsimp [ProbDist.map]
          exact Finset.sum_eq_zero (fun x _ => if_neg (fun h => hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, h⟩)))
        rw [h0]; exact negPLogP_zero
    -- Subadditivity over coordinates `{i // i ∉ S}`: `H(Z) ≤ ∑ i, H(Z_i)`
    have hsubadd : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (R : ProbDist (ι → Fin 3)),
        shannonEntropy R ≤ ∑ i : ι, shannonEntropy (R.map (fun f => f i)) := by
      intro ι _ _ R
      -- Induction on `Fintype.card ι` using `shannonEntropy_subadd`
      have hsub_fin : ∀ (m : ℕ) (R' : ProbDist (Fin m → Fin 3)),
          shannonEntropy R' ≤ ∑ i : Fin m, shannonEntropy (R'.map (fun f => f i)) := by
        intro m
        induction m with
        | zero =>
          intro R'
          have h1 : shannonEntropy R' ≤ log2 (Fintype.card (Fin 0 → Fin 3) : ℝ) :=
            shannonEntropy_le_log2_card R'
          simp [log2] at h1
          simpa using h1
        | succ k ih =>
          intro R'
          let eSplit : (Fin (k + 1) → Fin 3) ≃ (Fin k → Fin 3) × Fin 3 :=
            { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
              invFun := fun p => Fin.snoc (α := fun _ => Fin 3) p.1 p.2
              left_inv := fun f => Fin.snoc_init_self f
              right_inv := fun ⟨f, x⟩ => Prod.ext (by funext i; simp) (by simp) }
          have h1 : shannonEntropy R' = shannonEntropy (R'.map eSplit) :=
            (shannonEntropy_map_equiv eSplit R').symm
          rw [h1]
          have h2 := shannonEntropy_subadd (R'.map eSplit)
          have hfst : (R'.map eSplit).fst = R'.map (fun (f : Fin (k + 1) → Fin 3) (i : Fin k) => f i.castSucc) := by
            have hext : ∀ {P Q : ProbDist (Fin k → Fin 3)}, (∀ g, P.pmf g = Q.pmf g) → P = Q := by
              intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
            apply hext; intro g
            dsimp [ProbDist.fst, ProbDist.map]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro f _
            rw [Finset.sum_eq_single (f (Fin.last k))]
            · have he : eSplit f = (fun i => f i.castSucc, f (Fin.last k)) := rfl
              rw [he]; by_cases h : (fun i => f i.castSucc) = g <;> simp [h]
            · intro b _ hb
              have hne : eSplit f ≠ (g, b) := fun h => hb (congrArg Prod.snd h).symm
              simp [hne]
            · intro hf; exact (hf (Finset.mem_univ _)).elim
          have hsnd : (R'.map eSplit).snd = R'.map (fun f => f (Fin.last k)) := by
            have hext : ∀ {P Q : ProbDist (Fin 3)}, (∀ x, P.pmf x = Q.pmf x) → P = Q := by
              intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
            apply hext; intro x
            dsimp [ProbDist.snd, ProbDist.map]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro f _
            rw [Finset.sum_eq_single (fun i => f i.castSucc)]
            · have he : eSplit f = (fun i => f i.castSucc, f (Fin.last k)) := rfl
              rw [he]; by_cases h : f (Fin.last k) = x <;> simp [h]
            · intro g _ hg
              have hne : eSplit f ≠ (g, x) := fun h => hg (congrArg Prod.fst h).symm
              simp [hne]
            · intro hf; exact (hf (Finset.mem_univ _)).elim
          rw [hfst, hsnd] at h2
          have hih := ih (R'.map (fun f i => f i.castSucc))
          have hcomp : ∀ i : Fin k,
              (R'.map (fun f j => f j.castSucc)).map (fun g => g i) = R'.map (fun f => f i.castSucc) :=
            fun i => map_comp_eq R' _ _
          simp_rw [hcomp] at hih
          rw [Fin.sum_univ_castSucc]
          linarith
      let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let eFun : (ι → Fin 3) ≃ (Fin (Fintype.card ι) → Fin 3) :=
        { toFun := fun f k => f (eι.symm k)
          invFun := fun g i => g (eι i)
          left_inv := fun f => by funext i; simp
          right_inv := fun g => by funext k; simp }
      have h1 : shannonEntropy R = shannonEntropy (R.map eFun) :=
        (shannonEntropy_map_equiv eFun R).symm
      rw [h1]
      have h2 := hsub_fin (Fintype.card ι) (R.map eFun)
      have h3 : ∑ k : Fin (Fintype.card ι), shannonEntropy ((R.map eFun).map (fun g => g k)) =
          ∑ i : ι, shannonEntropy (R.map (fun f => f i)) := by
        apply Fintype.sum_equiv eι.symm
        intro k
        rw [map_comp_eq]; rfl
      linarith
    -- For each coordinate `i ∉ S`, `(Q.map sumSc).map (fun f => f i)` is `binarySumDist α_i β_i`!
    have hcoord_le : ∀ i : {i : Fin n // i ∉ S},
        shannonEntropy ((Q.map sumSc).map (fun f => f i)) ≤ gBin (coordDisagreeProb (fib u) i.1) := by
      intro i
      let α : ℝ := (((Au u).filter (fun a => (a i.1).val = 1)).card : ℝ) / ((Au u).card : ℝ)
      let β : ℝ := (((Bu u).filter (fun b => (b i.1).val = 1)).card : ℝ) / ((Bu u).card : ℝ)
      have hApos : (0 : ℝ) < ((Au u).card : ℝ) := Nat.cast_pos.mpr hAu_ne.card_pos
      have hBpos : (0 : ℝ) < ((Bu u).card : ℝ) := Nat.cast_pos.mpr hBu_ne.card_pos
      have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hApos.le
      have hα1 : α ≤ 1 := by
        rw [div_le_one hApos]; exact_mod_cast Finset.card_filter_le _ _
      have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hBpos.le
      have hβ1 : β ≤ 1 := by
        rw [div_le_one hBpos]; exact_mod_cast Finset.card_filter_le _ _
      have h1mα : 1 - α = (((Au u).filter (fun a => (a i.1).val = 0)).card : ℝ) / ((Au u).card : ℝ) := by
        have hsum_c : ((Au u).filter (fun a => (a i.1).val = 0)).card +
            ((Au u).filter (fun a => (a i.1).val = 1)).card = (Au u).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
            have := (a i.1).isLt; by_cases ha : a ∈ Au u <;> simp [ha] <;> omega
          · rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        have hsum_r : (((Au u).filter (fun a => (a i.1).val = 0)).card : ℝ) +
            (((Au u).filter (fun a => (a i.1).val = 1)).card : ℝ) = ((Au u).card : ℝ) := by
          exact_mod_cast hsum_c
        dsimp [α]; field_simp; linarith
      have h1mβ : 1 - β = (((Bu u).filter (fun b => (b i.1).val = 0)).card : ℝ) / ((Bu u).card : ℝ) := by
        have hsum_c : ((Bu u).filter (fun b => (b i.1).val = 0)).card +
            ((Bu u).filter (fun b => (b i.1).val = 1)).card = (Bu u).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter]
            have := (b i.1).isLt; by_cases hb : b ∈ Bu u <;> simp [hb] <;> omega
          · rw [Finset.disjoint_left]; intro b h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        have hsum_r : (((Bu u).filter (fun b => (b i.1).val = 0)).card : ℝ) +
            (((Bu u).filter (fun b => (b i.1).val = 1)).card : ℝ) = ((Bu u).card : ℝ) := by
          exact_mod_cast hsum_c
        dsimp [β]; field_simp; linarith
      have hdist_eq : (Q.map sumSc).map (fun f => f i) = binarySumDist α β hα0 hα1 hβ0 hβ1 := by
        rw [map_comp_eq]
        have hext : ∀ {P Q : ProbDist (Fin 3)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro k
        dsimp [ProbDist.map, Q, ProbDist.uniform, binarySumDist, Function.comp]
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Nat.cast_mul]
        -- Convert sum of `if` over `{a // a ∈ Au u} × {b // b ∈ Bu u}` to filtered product cardinality
        have hsum_card : (∑ p : {a // a ∈ Au u} × {b // b ∈ Bu u},
            if sumSc p i = k then (1 : ℝ) / (((Au u).card : ℝ) * ((Bu u).card : ℝ)) else 0) =
            (((Au u ×ˢ Bu u).filter (fun p => (p.1 i.1).val + (p.2 i.1).val = k.val)).card : ℝ) /
              (((Au u).card : ℝ) * ((Bu u).card : ℝ)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          congr 1; norm_cast
          apply Finset.card_bij (fun p _ => (p.1.1, p.2.1))
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
            exact ⟨⟨p.1.2, p.2.2⟩, congrArg Fin.val hp⟩
          · intro p₁ _ p₂ _ heq
            exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product] at hp
            refine ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.ext hp.2
        trans ((((Au u ×ˢ Bu u).filter (fun p => (p.1 i.1).val + (p.2 i.1).val = k.val)).card : ℝ) /
              (((Au u).card : ℝ) * ((Bu u).card : ℝ)))
        · rw [← hsum_card]; apply Finset.sum_congr rfl; intro p _; by_cases h : sumSc p i = k <;> simp [h]
        fin_cases k <;> dsimp
        · -- k = 0: a_i = 0 ∧ b_i = 0
          have hset : (Au u ×ˢ Bu u).filter (fun p => (p.1 i.1).val + (p.2 i.1).val = 0) =
              (Au u).filter (fun a => (a i.1).val = 0) ×ˢ (Bu u).filter (fun b => (b i.1).val = 0) := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
            by_cases ha : a ∈ Au u <;> by_cases hb : b ∈ Bu u <;> simp [ha, hb] <;> omega
          rw [hset, Finset.card_product, Nat.cast_mul, h1mα, h1mβ]; ring
        · -- k = 1: (a_i = 1 ∧ b_i = 0) ∨ (a_i = 0 ∧ b_i = 1)
          have hset : (Au u ×ˢ Bu u).filter (fun p => (p.1 i.1).val + (p.2 i.1).val = 1) =
              ((Au u).filter (fun a => (a i.1).val = 1) ×ˢ (Bu u).filter (fun b => (b i.1).val = 0)) ∪
              ((Au u).filter (fun a => (a i.1).val = 0) ×ˢ (Bu u).filter (fun b => (b i.1).val = 1)) := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
            have := (a i.1).isLt; have := (b i.1).isLt
            by_cases ha : a ∈ Au u <;> by_cases hb : b ∈ Bu u <;> simp [ha, hb] <;> omega
          rw [hset, Finset.card_union_of_disjoint]
          · rw [Finset.card_product, Finset.card_product, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1mα, h1mβ]
            dsimp [α, β]; ring
          · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
            simp only [Finset.mem_product, Finset.mem_filter] at h1 h2; omega
        · -- k = 2: a_i = 1 ∧ b_i = 1
          have hset : (Au u ×ˢ Bu u).filter (fun p => (p.1 i.1).val + (p.2 i.1).val = 2) =
              (Au u).filter (fun a => (a i.1).val = 1) ×ˢ (Bu u).filter (fun b => (b i.1).val = 1) := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
            have := (a i.1).isLt; have := (b i.1).isLt
            by_cases ha : a ∈ Au u <;> by_cases hb : b ∈ Bu u <;> simp [ha, hb] <;> omega
          rw [hset, Finset.card_product, Nat.cast_mul]; dsimp [α, β]; ring
      have hq_eq : α * (1 - β) + (1 - α) * β = coordDisagreeProb (fib u) i.1 := by
        unfold coordDisagreeProb
        rw [hfib_eq u, Finset.card_product, Nat.cast_mul]
        have hset : (Au u ×ˢ Bu u).filter (fun p => (p.1 i.1).val + (p.2 i.1).val = 1) =
            ((Au u).filter (fun a => (a i.1).val = 1) ×ˢ (Bu u).filter (fun b => (b i.1).val = 0)) ∪
            ((Au u).filter (fun a => (a i.1).val = 0) ×ˢ (Bu u).filter (fun b => (b i.1).val = 1)) := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
          have := (a i.1).isLt; have := (b i.1).isLt
          by_cases ha : a ∈ Au u <;> by_cases hb : b ∈ Bu u <;> simp [ha, hb] <;> omega
        rw [hset, Finset.card_union_of_disjoint]
        · rw [Finset.card_product, Finset.card_product, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1mα, h1mβ]
          dsimp [α, β]; ring
        · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_filter] at h1 h2; omega
      rw [hdist_eq, ← hq_eq]
      exact shannonEntropy_binarySum_le_gBin hα0 hα1 hβ0 hβ1
    calc log2 ((fib u).card : ℝ)
        = shannonEntropy (Q.map sumSc) := by rw [hH_map, hH_Q]
      _ ≤ ∑ i : {i : Fin n // i ∉ S}, shannonEntropy ((Q.map sumSc).map (fun f => f i)) :=
          hsubadd (Q.map sumSc)
      _ ≤ ∑ i : {i : Fin n // i ∉ S}, gBin (coordDisagreeProb (fib u) i.1) :=
          Finset.sum_le_sum (fun i _ => hcoord_le i)
      _ = ∑ i ∈ Sᶜ, gBin (coordDisagreeProb (fib u) i) := by
          symm
          apply Finset.sum_bij (fun i hi => ⟨i, Finset.mem_compl.mp hi⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro i _; exact ⟨i.1, Finset.mem_compl.mpr i.2, rfl⟩
          · intro _ _; rfl
  -- Now combine across `u` using `log2 |P| = H(U) + ∑_u p_u log2 |fib u| ≤ |S| + ∑_u p_u ∑_{i ∈ Sᶜ} gBin(q_{u,i})`
  let U_dist : ProbDist ({i : Fin n // i ∈ S} → Fin 2) :=
    { pmf := fun u => ((fib u).card : ℝ) / (P.card : ℝ)
      nonneg := fun u => div_nonneg (Nat.cast_nonneg _) hPpos.le
      sum_one := by
        rw [← Finset.sum_div]
        have hpart : P.card = ∑ u : {i : Fin n // i ∈ S} → Fin 2, (fib u).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp [fib]
          · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
            simp only [fib, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        have hpart' : (∑ u : {i : Fin n // i ∈ S} → Fin 2, ((fib u).card : ℝ)) = (P.card : ℝ) := by
          exact_mod_cast hpart.symm
        rw [hpart', div_self hPpos.ne'] }
  have hHU_le : shannonEntropy U_dist ≤ (S.card : ℝ) := by
    have h1 := shannonEntropy_le_log2_card U_dist
    have hcard : (Fintype.card ({i : Fin n // i ∈ S} → Fin 2) : ℝ) = (2 : ℝ) ^ S.card := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcard] at h1
    have hlog : log2 ((2 : ℝ) ^ S.card) = (S.card : ℝ) := by
      unfold log2; rw [Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt ln2_pos)]
    linarith
  have hchain : log2 (P.card : ℝ) = shannonEntropy U_dist +
      ∑ u : {i : Fin n // i ∈ S} → Fin 2, U_dist.pmf u * log2 ((fib u).card : ℝ) := by
    unfold shannonEntropy negPLogP
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ u : {i : Fin n // i ∈ S} → Fin 2,
        (if U_dist.pmf u ≤ 0 then 0 else -U_dist.pmf u * log2 (U_dist.pmf u)) +
          U_dist.pmf u * log2 ((fib u).card : ℝ) = U_dist.pmf u * log2 (P.card : ℝ) := by
      intro u
      by_cases hu : (fib u).card = 0
      · have h0 : U_dist.pmf u = 0 := by dsimp [U_dist]; rw [hu]; simp
        simp [h0]
      · have hpos_f : (0 : ℝ) < ((fib u).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
        have hpos_u : 0 < U_dist.pmf u := div_pos hpos_f hPpos
        rw [if_neg (not_le_of_gt hpos_u)]
        have hlog : log2 (U_dist.pmf u) = log2 ((fib u).card : ℝ) - log2 (P.card : ℝ) := by
          dsimp [U_dist]; unfold log2; rw [Real.log_div hpos_f.ne' hPpos.ne', sub_div]
        rw [hlog]; ring
    simp_rw [hterm, ← Finset.sum_mul, U_dist.sum_one, one_mul]
  -- Apply `hfib_bound` to each nonempty fiber and swap sums
  have hsum_le : ∑ u : {i : Fin n // i ∈ S} → Fin 2, U_dist.pmf u * log2 ((fib u).card : ℝ) ≤
      ∑ i ∈ Sᶜ, ∑ u : {i : Fin n // i ∈ S} → Fin 2, U_dist.pmf u * gBin (coordDisagreeProb (fib u) i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.mul_sum]
    by_cases hu : (fib u).Nonempty
    · exact mul_le_mul_of_nonneg_left (hfib_bound u hu) (U_dist.nonneg u)
    · have h0 : (fib u).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hu)
      have hu0 : U_dist.pmf u = 0 := by dsimp [U_dist]; rw [h0]; simp
      simp [hu0]
  -- Apply Jensen (`gBin_concaveOn`) first over `u`, then over `i ∈ Sᶜ`!
  have hcoord_avg : ∀ i ∈ Sᶜ,
      ∑ u : {i : Fin n // i ∈ S} → Fin 2, U_dist.pmf u * gBin (coordDisagreeProb (fib u) i) ≤
      gBin (coordDisagreeProb P i) := by
    intro i _
    have hj := gBin_concaveOn.le_map_sum (t := Finset.univ)
      (w := fun u => U_dist.pmf u) (p := fun u => coordDisagreeProb (fib u) i)
      (fun u _ => U_dist.nonneg u) U_dist.sum_one
      (fun u _ => ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
        by_cases h0 : (fib u).card = 0
        · simp [coordDisagreeProb, h0]
        · rw [coordDisagreeProb, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
          exact_mod_cast Finset.card_filter_le _ _⟩)
    simp only [smul_eq_mul] at hj
    have havg_eq : ∑ u : {i : Fin n // i ∈ S} → Fin 2, U_dist.pmf u * coordDisagreeProb (fib u) i =
        coordDisagreeProb P i := by
      unfold coordDisagreeProb
      have hterm : ∀ u : {i : Fin n // i ∈ S} → Fin 2,
          U_dist.pmf u * ((((fib u).filter (fun p => (p.1 i).val + (p.2 i).val = 1)).card : ℝ) / ((fib u).card : ℝ)) =
          (((fib u).filter (fun p => (p.1 i).val + (p.2 i).val = 1)).card : ℝ) / (P.card : ℝ) := by
        intro u
        by_cases h0 : (fib u).card = 0
        · have hf0 : ((fib u).filter (fun p => (p.1 i).val + (p.2 i).val = 1)).card = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans (le_of_eq h0))
          simp [U_dist, h0, hf0]
        · have hne : ((fib u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          dsimp [U_dist]; field_simp
      simp_rw [hterm, ← Finset.sum_div]
      congr 1; norm_cast
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp [fib]
      · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        simp only [fib, Finset.mem_filter] at h1 h2; exact hne (h1.1.2.symm.trans h2.1.2)
    rw [havg_eq] at hj
    exact hj
  -- Finally apply Jensen over `i ∈ Sᶜ` (of size `n - S.card > 0`)
  have hSc_card : (Sᶜ : Finset (Fin n)).card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hSc_pos : (0 : ℝ) < ((n - S.card : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSlt)
  have hfinal_jensen : ∑ i ∈ Sᶜ, gBin (coordDisagreeProb P i) ≤
      ((n - S.card : ℕ) : ℝ) * gBin (avgDisagreeProb P S) := by
    have hj := gBin_concaveOn.le_map_sum (t := Sᶜ)
      (w := fun _ => 1 / ((n - S.card : ℕ) : ℝ))
      (p := fun i => coordDisagreeProb P i)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, hSc_card, nsmul_eq_mul, mul_one_div_cancel hSc_pos.ne'])
      (fun i _ => ⟨div_nonneg (Nat.cast_nonneg _) hPpos.le, by
        rw [coordDisagreeProb, div_le_one hPpos]; exact_mod_cast Finset.card_filter_le _ _⟩)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have harg : (1 / ((n - S.card : ℕ) : ℝ)) * ∑ i ∈ Sᶜ, coordDisagreeProb P i =
        avgDisagreeProb P S := by unfold avgDisagreeProb; ring
    rw [harg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hSc_pos.le
    rw [← mul_assoc, mul_one_div_cancel hSc_pos.ne', one_mul] at hmul
    exact hmul
  have hstep := Finset.sum_le_sum hcoord_avg
  linarith [hchain, hHU_le, hsum_le, hstep, hfinal_jensen]

/-! ### Connecting the pure-`Nat` certificate to real inequalities -/

lemma certGNum_div_eq {i : ℕ} (hi_lo : certD / 4 ≤ i) (hi_hi : i < certD / 2) :
    ((certGNum i : ℝ) / (certGDen : ℝ)) = gBin ((i : ℝ) / (certD : ℝ)) := by
  have hD : (certD : ℝ) = 10000 := rfl
  have hw_nat : 2 * i ≤ certD := by omega
  have hw_pos : 0 ≤ 1 - 2 * ((i : ℝ) / (certD : ℝ)) := by
    rw [sub_nonneg, show 2 * ((i : ℝ) / (certD : ℝ)) = ((2 * i : ℕ) : ℝ) / (certD : ℝ) by push_cast; ring]
    rw [div_le_one (by norm_num [hD])]; exact_mod_cast hw_nat
  -- Check that the Nat subtraction in `certGNum i` does not underflow
  have hno_underflow :
      10000 * (30 * certD ^ 2 * (certD - 2 * i) + 5 * certD * (certD - 2 * i) ^ 2 + 2 * (certD - 2 * i) ^ 3) ≤
      30 * certD ^ 2 * 6932 * (2 * certD - i) := by
    have hi1 : 2500 ≤ i := by simpa [certD] using hi_lo
    have hi2 : i < 5000 := by simpa [certD] using hi_hi
    have h1 : certD - 2 * i ≤ 5000 := by simp [certD]; omega
    have h2 : 15000 ≤ 2 * certD - i := by simp [certD]; omega
    nlinarith [show certD = 10000 from rfl]
  unfold gBin phiBin
  rw [max_eq_right hw_pos]
  unfold certGNum certGDen
  rw [Nat.cast_sub hno_underflow]
  have hsub1 : ((2 * certD - i : ℕ) : ℝ) = 2 * (certD : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hsub2 : ((certD - 2 * i : ℕ) : ℝ) = (certD : ℝ) - 2 * (i : ℝ) := by
    rw [Nat.cast_sub hw_nat, Nat.cast_mul, Nat.cast_ofNat]
  push_cast
  rw [hsub1, hsub2, hD]
  field_simp
  ring

lemma neg_log2_le_of_certStepLossOk {i dc : ℕ} (hi_lo : certD / 4 ≤ i) (hi_hi : i < certD / 2)
    (hok : certStepLossOk i dc = true) :
    -log2 ((i : ℝ) / (certD : ℝ)) ≤ (dc : ℝ) / (certD : ℝ) := by
  unfold certStepLossOk at hok
  rw [decide_eq_true_eq] at hok
  rcases hok with ⟨hdc_ge, hnat_le⟩
  have hD_nat : certD = 10000 := rfl
  have hD : (certD : ℝ) = 10000 := by rw [hD_nat]; norm_num
  have hi_lo' : 2500 ≤ i := by rw [hD_nat] at hi_lo; omega
  have hi_hi' : i < 5000 := by rw [hD_nat] at hi_hi; omega
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < (i : ℝ) / (certD : ℝ) := div_pos hi_pos (by linarith [hD])
  set v : ℝ := ((certD - 2 * i : ℕ) : ℝ) / ((certD + 2 * i : ℕ) : ℝ)
  have hv0 : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hv1 : v < 1 := by
    dsimp [v]
    have hden_pos : (0 : ℝ) < ((certD + 2 * i : ℕ) : ℝ) := Nat.cast_pos.mpr (by rw [hD_nat]; omega)
    rw [div_lt_one hden_pos]
    exact_mod_cast (by rw [hD_nat]; omega : certD - 2 * i < certD + 2 * i)
  have h2i_le : 2 * i ≤ certD := by rw [hD_nat]; exact Nat.mul_le_mul_left 2 hi_hi'.le
  have harg : (1 + v) / (1 - v) = 1 / (2 * ((i : ℝ) / (certD : ℝ))) := by
    dsimp [v]
    have hsub : ((certD - 2 * i : ℕ) : ℝ) = (certD : ℝ) - 2 * (i : ℝ) := by
      rw [Nat.cast_sub h2i_le, Nat.cast_mul, Nat.cast_ofNat]
    have hadd : ((certD + 2 * i : ℕ) : ℝ) = (certD : ℝ) + 2 * (i : ℝ) := by push_cast; ring
    rw [hsub, hadd]
    have hne1 : (certD : ℝ) + 2 * (i : ℝ) ≠ 0 := by linarith
    have hne2 : (certD : ℝ) ≠ 0 := by linarith
    field_simp [hne1, hne2, hi_pos.ne']
    ring
  have hlog_eq : -log2 ((i : ℝ) / (certD : ℝ)) = 1 + Real.log ((1 + v) / (1 - v)) / Real.log 2 := by
    rw [harg]
    unfold log2
    have h2q : 0 < 2 * ((i : ℝ) / (certD : ℝ)) := by linarith
    rw [Real.log_div (by norm_num) h2q.ne', Real.log_one, zero_sub,
        Real.log_mul (by norm_num) hq_pos.ne']
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
    field_simp [hln2]; ring
  rw [hlog_eq]
  have hatanh := log_one_add_div_one_sub_le_deg7 hv0 hv1
  have hln2 := ln2_gt_06931
  have hf_nn : 0 ≤ v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / (7 * (1 - v ^ 2)) := by
    have h1 : 0 < 1 - v ^ 2 := by
      have : 0 < (1 - v) * (1 + v) := mul_pos (by linarith) (by linarith)
      linarith [show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]
    have h2 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
    have h3 : 0 ≤ v ^ 5 := pow_nonneg hv0 5
    have h4 : 0 ≤ v ^ 7 := pow_nonneg hv0 7
    have h5 : 0 ≤ v ^ 7 / (7 * (1 - v ^ 2)) := div_nonneg h4 (by linarith)
    linarith
  have hdiv1 : Real.log ((1 + v) / (1 - v)) / Real.log 2 ≤
      (2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / (7 * (1 - v ^ 2)))) / ((6931 : ℝ) / 10000) := by
    calc Real.log ((1 + v) / (1 - v)) / Real.log 2
        ≤ (2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / (7 * (1 - v ^ 2)))) / Real.log 2 :=
          div_le_div_of_nonneg_right hatanh ln2_pos.le
      _ ≤ (2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / (7 * (1 - v ^ 2)))) / ((6931 : ℝ) / 10000) :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hln2.le
  -- Show `(2 * f(v)) / (6931/10000) ≤ (dc - certD) / certD` from `hnat_le`
  have hcast :
      ((certD * 20000 * ((105 * (certD - 2 * i) * ((certD + 2 * i) * (certD + 2 * i)) * ((certD + 2 * i) * (certD + 2 * i)) +
        35 * ((certD - 2 * i) * (certD - 2 * i)) * (certD - 2 * i) * ((certD + 2 * i) * (certD + 2 * i)) +
        21 * ((certD - 2 * i) * (certD - 2 * i)) * ((certD - 2 * i) * (certD - 2 * i)) * (certD - 2 * i)) *
        (((certD + 2 * i) * (certD + 2 * i)) - ((certD - 2 * i) * (certD - 2 * i))) +
        15 * ((certD - 2 * i) * (certD - 2 * i)) * ((certD - 2 * i) * (certD - 2 * i)) *
          ((certD - 2 * i) * (certD - 2 * i)) * (certD - 2 * i)) : ℕ) : ℝ) ≤
      (((dc - certD) * 6931 * (105 * ((certD + 2 * i) * (certD + 2 * i)) * ((certD + 2 * i) * (certD + 2 * i)) *
        (certD + 2 * i) * (((certD + 2 * i) * (certD + 2 * i)) - ((certD - 2 * i) * (certD - 2 * i)))) : ℕ) : ℝ) := by
    exact_mod_cast hnat_le
  set a : ℝ := ((certD - 2 * i : ℕ) : ℝ)
  set b : ℝ := (certD : ℝ) + 2 * (i : ℝ)
  have hb_eq : ((certD + 2 * i : ℕ) : ℝ) = b := by dsimp [b]; push_cast; ring
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have ha_lt_b : a < b := by
    rw [← hb_eq]; dsimp [a]
    exact_mod_cast (by rw [hD_nat]; omega : certD - 2 * i < certD + 2 * i)
  have hb_pos : 0 < b := by linarith
  have hdiff_pos : 0 < b ^ 2 - a ^ 2 := by
    have : 0 < (b - a) * (b + a) := mul_pos (by linarith) (by linarith)
    linarith [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]
  have hdiff_nat : (((certD + 2 * i) * (certD + 2 * i) - (certD - 2 * i) * (certD - 2 * i) : ℕ) : ℝ) =
      b ^ 2 - a ^ 2 := by
    have hle_ab : certD - 2 * i ≤ certD + 2 * i := by rw [hD_nat]; omega
    rw [Nat.cast_sub (Nat.mul_le_mul hle_ab hle_ab)]
    simp only [Nat.cast_mul, hb_eq]; dsimp [a]; ring
  have hdc_nat : ((dc - certD : ℕ) : ℝ) = (dc : ℝ) - (certD : ℝ) := Nat.cast_sub hdc_ge
  have hstep2 : (2 * (v + v ^ 3 / 3 + v ^ 5 / 5 + v ^ 7 / (7 * (1 - v ^ 2)))) / ((6931 : ℝ) / 10000) ≤
      ((dc : ℝ) - (certD : ℝ)) / (certD : ℝ) := by
    have hv_eq : v = a / b := by dsimp [v, a]; rw [hb_eq]
    rw [hv_eq]
    have h1mv2 : 1 - (a / b) ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2 := by field_simp [hb_pos.ne']
    rw [h1mv2]
    have hDpos : (0 : ℝ) < (certD : ℝ) := by linarith
    rw [div_le_div_iff₀ (by norm_num) hDpos]
    have hden_pos : 0 < 105 * b ^ 5 * (b ^ 2 - a ^ 2) := mul_pos (mul_pos (by norm_num) (pow_pos hb_pos 5)) hdiff_pos
    rw [← mul_le_mul_iff_of_pos_right hden_pos]
    have hL : 2 * (a / b + (a / b) ^ 3 / 3 + (a / b) ^ 5 / 5 + (a / b) ^ 7 / (7 * ((b ^ 2 - a ^ 2) / b ^ 2))) *
        (certD : ℝ) * (105 * b ^ 5 * (b ^ 2 - a ^ 2)) =
        2 * (certD : ℝ) * ((105 * a * b ^ 4 + 35 * a ^ 3 * b ^ 2 + 21 * a ^ 5) * (b ^ 2 - a ^ 2) + 15 * a ^ 7) := by
      field_simp [hb_pos.ne', hdiff_pos.ne']; ring
    rw [hL]
    have hcast' : (certD : ℝ) * 20000 * ((105 * a * b ^ 4 + 35 * a ^ 3 * b ^ 2 + 21 * a ^ 5) * (b ^ 2 - a ^ 2) + 15 * a ^ 7) ≤
        ((dc : ℝ) - (certD : ℝ)) * 6931 * (105 * b ^ 5 * (b ^ 2 - a ^ 2)) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hdiff_nat, hdc_nat] at hcast
      have : (certD : ℝ) * 20000 * ((105 * a * b ^ 4 + 35 * a ^ 3 * b ^ 2 + 21 * a ^ 5) * (b ^ 2 - a ^ 2) + 15 * a ^ 7) =
          (certD : ℝ) * 20000 * ((105 * a * (b * b) * (b * b) + 35 * (a * a) * a * (b * b) +
            21 * (a * a) * (a * a) * a) * (b ^ 2 - a ^ 2) + 15 * (a * a) * (a * a) * (a * a) * a) := by ring
      have h2 : ((dc : ℝ) - (certD : ℝ)) * 6931 * (105 * b ^ 5 * (b ^ 2 - a ^ 2)) =
          ((dc : ℝ) - (certD : ℝ)) * 6931 * (105 * (b * b) * (b * b) * b * (b ^ 2 - a ^ 2)) := by ring
      rw [this, h2]
      exact hcast
    linarith
  have h1 : 1 + ((dc : ℝ) - (certD : ℝ)) / (certD : ℝ) = (dc : ℝ) / (certD : ℝ) := by
    have : (certD : ℝ) ≠ 0 := by linarith
    field_simp [this]; ring
  linarith

/-! ### Main batch induction and Lemma 1 (`C_0^(2) ≤ 1.481`) -/

/-- One single-coordinate step: if `avgDisagreeProb P_S S > q`, there exists `i* ∉ S`
    such that `|P_{insert i* S}| > q * |P_S|`. -/
lemma exists_good_coord_step {n : ℕ} {A B : Finset (Fin n → Fin 2)}
    (S : Finset (Fin n)) (hPne : (survivorSet A B S).Nonempty) (hSlt : S.card < n)
    {q : ℝ} (hq : q < avgDisagreeProb (survivorSet A B S) S) :
    ∃ i : Fin n, i ∉ S ∧
      q * ((survivorSet A B S).card : ℝ) < ((survivorSet A B (insert i S)).card : ℝ) := by
  classical
  set P := survivorSet A B S
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
  have hSc_ne : (Sᶜ : Finset (Fin n)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hc : (Sᶜ : Finset (Fin n)).card = 0 := by rw [h]; rfl
    rw [Finset.card_compl, Fintype.card_fin] at hc; omega
  have hex : ∃ i ∈ Sᶜ, q < coordDisagreeProb P i := by
    by_contra hnone; push_neg at hnone
    have hsum : ∑ i ∈ Sᶜ, coordDisagreeProb P i ≤ ∑ _i ∈ Sᶜ, q := Finset.sum_le_sum hnone
    rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hpos : (0 : ℝ) < ((n - S.card : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSlt)
    have hle : avgDisagreeProb P S ≤ q := by
      unfold avgDisagreeProb; rw [div_le_iff₀ hpos]; linarith
    linarith
  obtain ⟨i, hiSc, hiq⟩ := hex
  refine ⟨i, Finset.mem_compl.mp hiSc, ?_⟩
  have hfilt : survivorSet A B (insert i S) = P.filter (fun p => (p.1 i).val + (p.2 i).val = 1) := by
    ext p; simp only [survivorSet, P, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hall⟩; exact ⟨⟨hp, fun j hj => hall j (Or.inr hj)⟩, hall i (Or.inl rfl)⟩
    · rintro ⟨⟨hp, hall⟩, hi⟩; refine ⟨hp, fun j hj => ?_⟩
      rcases hj with rfl | hj'; exact hi; exact hall j hj'
  rw [hfilt]
  unfold coordDisagreeProb at hiq
  rwa [lt_div_iff₀ hPpos] at hiq

/-- Inductive batch execution along `certCheckLoop`:
    for any binary UD pair `(A, B)` of length `n = certN * m` (`m ≥ 1`), starting at any batch `k`
    with `S` of size `k * m` and `log₂(|P_0| / |P_S|) ≤ (C / certD) * m`, `certCheckLoop k C steps = true`
    implies `log₂(|A| · |B|) ≤ 1.481 * n`. -/
lemma batch_induction {m : ℕ} (hm : 1 ≤ m) {A B : Finset (Fin (certN * m) → Fin 2)}
    (hUD : IsUD 2 (certN * m) A B) :
    ∀ (steps : List (ℕ × ℕ)) (k C : ℕ) (S : Finset (Fin (certN * m))),
      certCheckLoop k C steps = true →
      S.card = k * m →
      (survivorSet A B S).Nonempty →
      log2 ((A.card * B.card : ℕ) : ℝ) - log2 ((survivorSet A B S).card : ℝ) ≤
        ((C : ℝ) / (certD : ℝ)) * (m : ℝ) →
      log2 ((A.card * B.card : ℕ) : ℝ) ≤ ((1481 : ℝ) / 1000) * ((certN * m : ℕ) : ℝ) := by
  intro steps
  induction steps with
  | nil =>
    intro k C S hcheck hScard hPne hloss
    unfold certCheckLoop at hcheck
    rw [decide_eq_true_eq] at hcheck
    have htriv := survivorSet_card_le_three_pow hUD S
    have hPpos : (0 : ℝ) < ((survivorSet A B S).card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
    have hlog_triv : log2 ((survivorSet A B S).card : ℝ) ≤
        (((certN - k) * m : ℕ) : ℝ) * log2 3 := by
      have hsub : certN * m - S.card = (certN - k) * m := by
        rw [hScard, Nat.mul_sub_right_distrib]
      rw [hsub] at htriv
      have hle : ((survivorSet A B S).card : ℝ) ≤ (3 : ℝ) ^ ((certN - k) * m) := by exact_mod_cast htriv
      unfold log2
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right ln2_pos]
      calc Real.log ((survivorSet A B S).card : ℝ)
          ≤ Real.log ((3 : ℝ) ^ ((certN - k) * m)) := Real.log_le_log hPpos hle
        _ = (((certN - k) * m : ℕ) : ℝ) * Real.log 3 := by rw [Real.log_pow]
    have hlog3 := log2_three_lt
    have hcast : ((C : ℝ) * 1000 + ((certN - k : ℕ) : ℝ) * 1585 * (certD : ℝ)) ≤
        1481 * (certN : ℝ) * (certD : ℝ) := by exact_mod_cast hcheck
    have hDpos : (0 : ℝ) < (certD : ℝ) := by norm_num [certD]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hcomb : ((C : ℝ) / (certD : ℝ)) + ((certN - k : ℕ) : ℝ) * ((1585 : ℝ) / 1000) ≤
        ((1481 : ℝ) / 1000) * (certN : ℝ) := by
      rw [← mul_le_mul_iff_of_pos_right hDpos]
      have : (((C : ℝ) / (certD : ℝ)) + ((certN - k : ℕ) : ℝ) * ((1585 : ℝ) / 1000)) * (certD : ℝ) =
          (C : ℝ) + ((certN - k : ℕ) : ℝ) * ((1585 : ℝ) / 1000) * (certD : ℝ) := by field_simp
      rw [this]; linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb hm_nn
    have h1 : ((certN - k : ℕ) : ℝ) * (m : ℝ) * log2 3 ≤
        ((certN - k : ℕ) : ℝ) * (m : ℝ) * ((1585 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_left hlog3.le (mul_nonneg (Nat.cast_nonneg _) hm_nn)
    rw [Nat.cast_mul] at hlog_triv
    rw [Nat.cast_mul (certN) m]
    linarith [hloss, hlog_triv, h1, hmul]
  | cons head rest ih =>
    rcases head with ⟨i, dc⟩
    intro k C S hcheck hScard hPne hloss
    unfold certCheckLoop at hcheck
    rw [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hbatch, hrest⟩
    unfold certBatchOk at hbatch
    rw [Bool.and_eq_true, decide_eq_true_eq] at hbatch
    rcases hbatch with ⟨⟨hi_lo, hi_hi, hk_lt, hpos_extra, hlhs_le⟩, hstep_ok⟩
    set qk : ℝ := (i : ℝ) / (certD : ℝ)
    have hqk_pos : 0 < qk := by
      dsimp [qk]; apply div_pos
      · have : 2500 ≤ i := by simpa [certD] using hi_lo
        exact_mod_cast (by omega : 0 < i)
      · norm_num [certD]
    have hqk_le_half : qk ≤ 1 / 2 := by
      dsimp [qk]; rw [div_le_iff₀ (by norm_num [certD])]
      have : i < 5000 := by simpa [certD] using hi_hi
      have : (i : ℝ) < 5000 := by exact_mod_cast this
      have : (certD : ℝ) = 10000 := rfl
      linarith
    have hneg_log_le : -log2 qk ≤ (dc : ℝ) / (certD : ℝ) :=
      neg_log2_le_of_certStepLossOk hi_lo hi_hi hstep_ok
    have hg_eq : gBin qk = (certGNum i : ℝ) / (certGDen : ℝ) :=
      (certGNum_div_eq hi_lo hi_hi).symm
    -- Run up to `m` single-coordinate projections from `S`:
    -- Either at some step `r < m` we hit `avgDisagreeProb ≤ qk`, or we complete all `m` steps!
    have hsteps : ∀ r : ℕ, r ≤ m →
        (∃ S' : Finset (Fin (certN * m)),
          S'.card = k * m + r ∧ (survivorSet A B S').Nonempty ∧
          log2 ((A.card * B.card : ℕ) : ℝ) - log2 ((survivorSet A B S').card : ℝ) ≤
            ((C : ℝ) / (certD : ℝ)) * (m : ℝ) + (r : ℝ) * ((dc : ℝ) / (certD : ℝ))) ∨
        log2 ((A.card * B.card : ℕ) : ℝ) ≤ ((1481 : ℝ) / 1000) * ((certN * m : ℕ) : ℝ) := by
      intro r
      induction r with
      | zero =>
        intro _; left; exact ⟨S, by omega, hPne, by simpa using hloss⟩
      | succ r' ihr =>
        intro hr'
        rcases ihr (by omega) with ⟨S', hS'card, hP'ne, hloss'⟩ | hdone
        · have hS'lt : S'.card < certN * m := by
            rw [hS'card]
            have : (k + 1) * m ≤ certN * m := Nat.mul_le_mul_right m hk_lt
            nlinarith
          by_cases havg : avgDisagreeProb (survivorSet A B S') S' ≤ qk
          · -- Early exit at step `r' < m`!
            right
            have hsurv := survivorSet_log2_card_le hUD S' hP'ne hS'lt
            have havg_nn : 0 ≤ avgDisagreeProb (survivorSet A B S') S' := by
              unfold avgDisagreeProb
              exact div_nonneg (Finset.sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
                (Nat.cast_nonneg _)
            have hg_mono : gBin (avgDisagreeProb (survivorSet A B S') S') ≤ gBin qk :=
              gBin_monotoneOn_half ⟨havg_nn, havg.trans hqk_le_half⟩ ⟨hqk_pos.le, hqk_le_half⟩ havg
            -- `log2(|A|*|B|) ≤ (C/D)*m + r'*(dc/D) + (k*m + r') + (N*m - k*m - r') * g(qk)`
            -- `= (C/D)*m + k*m + (N - k)*m*g(qk) + r' * (dc/D + 1 - g(qk))`
            -- Since `dc/D + 1 - g(qk) ≥ 0` (from `hpos_extra`) and `r' ≤ m`, this is `≤` the `r' = m` value!
            have hextra_nn : 0 ≤ (dc : ℝ) / (certD : ℝ) + 1 - gBin qk := by
              rw [hg_eq]
              have hcast : (certGNum i : ℝ) ≤ ((dc : ℝ) + (certD : ℝ)) * (30 * (certD : ℝ) ^ 2 * 6932) := by
                exact_mod_cast hpos_extra
              have hden : (certGDen : ℝ) = (certD : ℝ) * (30 * (certD : ℝ) ^ 2 * 6932) := by
                unfold certGDen; push_cast; ring
              have hDpos : (0 : ℝ) < (certD : ℝ) := by norm_num [certD]
              have hGpos : (0 : ℝ) < (certGDen : ℝ) := by rw [hden]; positivity
              rw [sub_nonneg, div_le_iff₀ hGpos, hden]
              have : ((dc : ℝ) / (certD : ℝ) + 1) * ((certD : ℝ) * (30 * (certD : ℝ) ^ 2 * 6932)) =
                  ((dc : ℝ) + (certD : ℝ)) * (30 * (certD : ℝ) ^ 2 * 6932) := by field_simp
              linarith
            have hbatch_bound :
                ((C : ℝ) / (certD : ℝ)) + (k : ℝ) + ((certN - k : ℕ) : ℝ) * gBin qk +
                  ((dc : ℝ) / (certD : ℝ) + 1 - gBin qk) ≤ ((1481 : ℝ) / 1000) * (certN : ℝ) := by
              rw [hg_eq]
              have hcast : 1000 * (((C : ℝ) + (dc : ℝ)) * (30 * (certD : ℝ) ^ 2 * 6932) +
                  ((k : ℝ) + 1) * (certGDen : ℝ) + ((certN - k - 1 : ℕ) : ℝ) * (certGNum i : ℝ)) ≤
                  1481 * (certN : ℝ) * (certGDen : ℝ) := by
                exact_mod_cast hlhs_le
              have hden : (certGDen : ℝ) = (certD : ℝ) * (30 * (certD : ℝ) ^ 2 * 6932) := by
                unfold certGDen; push_cast; ring
              have hGpos : (0 : ℝ) < (certGDen : ℝ) := by rw [hden]; norm_num [certD]
              have hsub : ((certN - k : ℕ) : ℝ) - 1 = ((certN - k - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ certN - k), Nat.cast_one]
              rw [← mul_le_mul_iff_of_pos_right hGpos]
              have hL : (((C : ℝ) / (certD : ℝ)) + (k : ℝ) + ((certN - k : ℕ) : ℝ) * ((certGNum i : ℝ) / (certGDen : ℝ)) +
                  ((dc : ℝ) / (certD : ℝ) + 1 - (certGNum i : ℝ) / (certGDen : ℝ))) * (certGDen : ℝ) =
                  ((C : ℝ) + (dc : ℝ)) * (30 * (certD : ℝ) ^ 2 * 6932) +
                  ((k : ℝ) + 1) * (certGDen : ℝ) + ((certN - k - 1 : ℕ) : ℝ) * (certGNum i : ℝ) := by
                have hDne : (certD : ℝ) ≠ 0 := by norm_num [certD]
                rw [← hsub]
                field_simp [hGpos.ne', hDne]
                rw [hden]; ring
              rw [hL]; linarith
            have hr'_le : (r' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r' ≤ m)
            have hS'cast : (S'.card : ℝ) = (k : ℝ) * (m : ℝ) + (r' : ℝ) := by
              rw [hS'card]; push_cast; ring
            have hrem_cast : ((certN * m - S'.card : ℕ) : ℝ) = ((certN - k : ℕ) : ℝ) * (m : ℝ) - (r' : ℝ) := by
              rw [Nat.cast_sub hS'lt.le, hS'cast, Nat.cast_mul, Nat.cast_sub hk_lt.le]; ring
            have hrem_nn : (0 : ℝ) ≤ ((certN * m - S'.card : ℕ) : ℝ) := Nat.cast_nonneg _
            have hsurv2 : log2 ((survivorSet A B S').card : ℝ) ≤
                ((k : ℝ) * (m : ℝ) + (r' : ℝ)) + (((certN - k : ℕ) : ℝ) * (m : ℝ) - (r' : ℝ)) * gBin qk := by
              have h1 := mul_le_mul_of_nonneg_left hg_mono hrem_nn
              rw [hS'cast, hrem_cast] at hsurv
              rw [hrem_cast] at h1
              linarith
            have hmul := mul_le_mul_of_nonneg_right hbatch_bound (Nat.cast_nonneg m)
            rw [Nat.cast_mul certN m]
            nlinarith [hloss', hsurv2, hextra_nn, hr'_le, hmul]
          · -- Step forward by one coordinate `i* ∉ S'`
            push_neg at havg
            obtain ⟨idx, hidx_not, hidx_card⟩ := exists_good_coord_step S' hP'ne hS'lt havg
            left
            have hP'pos : (0 : ℝ) < ((survivorSet A B S').card : ℝ) := Nat.cast_pos.mpr hP'ne.card_pos
            have hP''pos : (0 : ℝ) < ((survivorSet A B (insert idx S')).card : ℝ) :=
              lt_trans (mul_pos hqk_pos hP'pos) hidx_card
            have hP''ne : (survivorSet A B (insert idx S')).Nonempty :=
              Finset.card_pos.mp (by exact_mod_cast hP''pos)
            refine ⟨insert idx S', by rw [Finset.card_insert_of_notMem hidx_not, hS'card]; omega, hP''ne, ?_⟩
            -- `log2 |P'| - log2 |P''| ≤ -log2 qk ≤ dc / D`
            have hstep_loss : log2 ((survivorSet A B S').card : ℝ) -
                log2 ((survivorSet A B (insert idx S')).card : ℝ) ≤ -log2 qk := by
              unfold log2
              have hlog : Real.log (qk * ((survivorSet A B S').card : ℝ)) ≤
                  Real.log ((survivorSet A B (insert idx S')).card : ℝ) :=
                Real.log_le_log (mul_pos hqk_pos hP'pos) hidx_card.le
              rw [Real.log_mul hqk_pos.ne' hP'pos.ne'] at hlog
              rw [← sub_div, ← neg_div, div_le_div_iff_of_pos_right ln2_pos]
              linarith
            rw [Nat.cast_add, Nat.cast_one]
            linarith [hloss', hstep_loss, hneg_log_le]
        · right; exact hdone
    rcases hsteps m le_rfl with ⟨S_next, hS_next_card, hP_next_ne, hloss_next⟩ | hdone
    · apply ih (k + 1) (C + dc) S_next hrest
      · rw [hS_next_card]; ring
      · exact hP_next_ne
      · rw [Nat.cast_add, add_div]; linarith
    · exact hdone

/-- Lemma 1 (`lem:binary-converse`): The zero-error sum capacity of the two-user binary adder MAC
    satisfies `C_0^{(2)} ≤ 1.481`. -/
theorem binary_adder_converse : zeroErrorSumCap 2 ≤ (1481 : ℝ) / 1000 := by
  apply zeroErrorSumCap_le_of_forall (by norm_num)
  intro n₀ hn₀ A₀ B₀ hUD₀
  obtain ⟨A, B, hUD, hAcard, hBcard⟩ := exists_isUD_pow hUD₀ certN
  have hP0_eq : survivorSet A B ∅ = A ×ˢ B := by
    ext p; simp [survivorSet]
  have hP0_ne : (survivorSet A B ∅).Nonempty := by
    rw [hP0_eq]; exact hUD.1.product hUD.2.1
  have hP0_card : (survivorSet A B ∅).card = A.card * B.card := by
    rw [hP0_eq, Finset.card_product]
  have hbound := batch_induction hn₀ hUD binaryCertSteps 0 0 ∅ binaryCert_valid
    (by simp) hP0_ne (by rw [hP0_card]; simp)
  -- `log2 (|A₀|^certN * |B₀|^certN) = certN * log2 (|A₀| * |B₀|)`
  have hpow : ((A.card * B.card : ℕ) : ℝ) = (((A₀.card * B₀.card : ℕ) : ℝ)) ^ certN := by
    rw [hAcard, hBcard]; push_cast; ring
  have hpos0 : (0 : ℝ) < ((A₀.card * B₀.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hUD₀.1.card_pos hUD₀.2.1.card_pos)
  have hlog_pow : log2 ((A.card * B.card : ℕ) : ℝ) = (certN : ℝ) * log2 ((A₀.card * B₀.card : ℕ) : ℝ) := by
    rw [hpow]; unfold log2; rw [Real.log_pow, mul_div_assoc]
  rw [hlog_pow, Nat.cast_mul] at hbound
  have hNpos : (0 : ℝ) < (certN : ℝ) := Nat.cast_pos.mpr (by decide : 0 < certN)
  have hbound' : (certN : ℝ) * log2 ((A₀.card * B₀.card : ℕ) : ℝ) ≤
      (certN : ℝ) * (((1481 : ℝ) / 1000) * (n₀ : ℝ)) := by
    rw [Nat.cast_mul] at hbound ⊢; linarith
  exact le_of_mul_le_mul_left hbound' hNpos

end InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac
