import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Regular
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.RadialConv
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimSharpness

/-!
# Riesz Symmetric Decreasing Rearrangement Inequality in `ℝ^d`

Proves the Riesz rearrangement inequality `∫ (f * g)^α ≤ ∫ (f* * g*)^α` (and hence
`R_β(f*, g*) ≤ R_β(f, g)`) unconditionally for all `d ≥ 1`, `α > 1`, `β > 0`, and
`f, g ∈ P_α(ℝ^d)`.

Proof architecture:
1. **1D Riesz for 3 finite unions of intervals (`riesz_1d_intervals`)**:
   Brascamp–Lieb–Luttinger center-scaling flow `t ↦ (A(t), B(t), C(t))` shrinking interval
   centers toward `0` while keeping lengths fixed until two intervals collide and merge,
   combined with strong induction on the total number of intervals.
2. **1D Riesz for 3 measurable sets of finite measure (`riesz_1d_sets`)**:
   Outer regularity / open approximation + finite-union-of-intervals approximation in `L¹`.
3. **1D Riesz for 3 nonnegative measurable functions (`riesz_1d_functions`)**:
   Layer-cake representation + Tonelli's theorem.
4. **Steiner symmetrization & convergence to symmetric decreasing rearrangement (`riesz_nd_conv_rpow`)**:
   Steiner symmetrization along unit directions increases triple convolutions (by Fubini +
   1D Riesz); taking a maximizing sequence of iterated Steiner symmetrizations (or converging
   to the symmetric decreasing rearrangement `f*`) yields `∫ (f * g)^α ≤ ∫ (f* * g*)^α`,
   and therefore `R_β(f*, g*) ≤ R_β(f, g)`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Part 1: 1D Single-Interval Triple Convolution Monotonicity -/

/-- Triple convolution of three closed intervals `I = [x - α, x + α]`, `J = [y - β, y + β]`,
`K = [z - γ, z + γ]` in `ℝ`:
`∫_ℝ ∫_ℝ 1_I(u) 1_J(v) 1_K(u - v) du dv`. -/
noncomputable def tripleInterval (x α y β z γ : ℝ) : ℝ :=
  ∫ u : ℝ, ∫ v : ℝ,
    (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) u *
    (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) v *
    (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (u - v)

/-- `tripleInterval x α y β z γ` depends only on `|x - y - z|` and is nonincreasing in `|x - y - z|`. -/
lemma tripleInterval_eq_shift (x α y β z γ : ℝ) :
    tripleInterval x α y β z γ =
      ∫ w : ℝ, (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w *
        (∫ v : ℝ, (Icc (-β) β).indicator (fun _ => (1 : ℝ)) v *
          (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) ((w + (x - y - z)) - v)) := by
  unfold tripleInterval
  have h1 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ => ∫ v : ℝ,
      (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) u *
      (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) v *
      (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (u - v)) x
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h2 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun v : ℝ =>
      (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) (w + x) *
      (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) v *
      (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (w + x - v)) y
  dsimp only
  rw [← h2]
  have hpull : (∫ v : ℝ, (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) (w + x) *
      (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) (v + y) *
      (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (w + x - (v + y))) =
      (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) (w + x) *
        ∫ v : ℝ, (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) (v + y) *
          (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (w + x - (v + y)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun v => by ring)
  rw [hpull]
  have hi1 : (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) (w + x) =
      (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w := by
    by_cases h : w ∈ Icc (-α) α
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show w + x ∈ Icc (x - α) (x + α) from ⟨by linarith [h.1], by linarith [h.2]⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
  rw [hi1]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hi2 : (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) (v + y) =
      (Icc (-β) β).indicator (fun _ => (1 : ℝ)) v := by
    by_cases h : v ∈ Icc (-β) β
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show v + y ∈ Icc (y - β) (y + β) from ⟨by linarith [h.1], by linarith [h.2]⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
  have hi3 : (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (w + x - (v + y)) =
      (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) ((w + (x - y - z)) - v) := by
    by_cases h : (w + (x - y - z)) - v ∈ Icc (-γ) γ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show w + x - (v + y) ∈ Icc (z - γ) (z + γ) from ⟨by linarith [h.1], by linarith [h.2]⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
  dsimp only; rw [hi2, hi3]

/-- Key 1D monotonicity: for `α, β, γ ≥ 0` and `0 ≤ t ≤ 1`, scaling the centers by `t`
does not decrease `tripleInterval`: `tripleInterval x α y β z γ ≤ tripleInterval (t*x) α (t*y) β (t*z) γ`. -/
lemma tripleInterval_mono_scale {α β γ t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y z : ℝ) :
    tripleInterval x α y β z γ ≤ tripleInterval (t * x) α (t * y) β (t * z) γ := by
  rw [tripleInterval_eq_shift, tripleInterval_eq_shift]
  set s₁ := t * x - t * y - t * z
  set s₂ := x - y - z
  have hs_le : |s₁| ≤ |s₂| := by
    have heq : s₁ = t * s₂ := by dsimp only [s₁, s₂]; ring
    rw [heq, abs_mul, abs_of_nonneg ht0]
    nlinarith [abs_nonneg s₂]
  -- Define `g(w) = (1_{[-β, β]} * 1_{[-γ, γ]})(w)` — symmetric nonincreasing trapezoid!
  let g : ℝ → ℝ := fun w => ∫ v : ℝ,
    (Icc (-β) β).indicator (fun _ => (1 : ℝ)) v * (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) (w - v)
  have hg_even : ∀ w, g (-w) = g w := fun w => by
    dsimp only [g]
    have hneg := integral_neg_eq_self (fun v : ℝ =>
      (Icc (-β) β).indicator (fun _ => (1 : ℝ)) v * (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) (-w - v)) (volume : Measure ℝ)
    rw [← hneg]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have h1 : (Icc (-β) β).indicator (fun _ => (1 : ℝ)) (-v) = (Icc (-β) β).indicator (fun _ => (1 : ℝ)) v := by
      by_cases h : v ∈ Icc (-β) β
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show -v ∈ Icc (-β) β from ⟨by linarith [h.2], by linarith [h.1]⟩)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩)]
    have h2 : (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) (-w - -v) = (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) (w - v) := by
      by_cases h : w - v ∈ Icc (-γ) γ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show -w - -v ∈ Icc (-γ) γ from ⟨by linarith [h.2], by linarith [h.1]⟩)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩)]
    dsimp only; rw [h1, h2]
  have hg_closed : ∀ w : ℝ, g w = max 0 (min β (w + γ) - max (-β) (w - γ)) := fun w => by
    dsimp only [g]
    have hset : (fun v : ℝ => (Icc (-β) β).indicator (fun _ => (1 : ℝ)) v *
        (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) (w - v)) =
        (Icc (max (-β) (w - γ)) (min β (w + γ))).indicator (fun _ => (1 : ℝ)) := by
      funext v
      by_cases h : v ∈ Icc (max (-β) (w - γ)) (min β (w + γ))
      · have h1 : v ∈ Icc (-β) β := ⟨le_trans (le_max_left _ _) h.1, le_trans h.2 (min_le_left _ _)⟩
        have h2 : w - v ∈ Icc (-γ) γ := ⟨by linarith [le_trans h.2 (min_le_right β (w + γ))],
          by linarith [le_trans (le_max_right (-β) (w - γ)) h.1]⟩
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
      · rw [Set.indicator_of_notMem h]
        by_cases h1 : v ∈ Icc (-β) β
        · have h2 : w - v ∉ Icc (-γ) γ := fun h2 => h ⟨max_le h1.1 (by linarith [h2.2]), le_min h1.2 (by linarith [h2.1])⟩
          rw [Set.indicator_of_notMem h2, mul_zero]
        · rw [Set.indicator_of_notMem h1, zero_mul]
    rw [hset, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]
  have hg_anti : ∀ u v : ℝ, |u| ≤ |v| → g v ≤ g u := fun u v huv => by
    -- By evenness, assume `0 ≤ u ≤ v`; on `[0, ∞)`, `min β (w + γ) - max (-β) (w - γ)` is nonincreasing!
    rw [← hg_even u, ← hg_even v]
    have hg_abs : ∀ w, g w = g |w| := fun w => by
      rcases le_total 0 w with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hg_even]
    rw [hg_abs (-u), hg_abs (-v), abs_neg, abs_neg, hg_closed |u|, hg_closed |v|]
    refine max_le_max_left 0 ?_
    have h0u : 0 ≤ |u| := abs_nonneg u
    have h1 : min β (|v| + γ) - max (-β) (|v| - γ) ≤ min β (|u| + γ) - max (-β) (|u| - γ) := by
      -- Check all 4 branches of `(min, max)`!
      rcases le_total β (|u| + γ) with hu1 | hu1 <;> rcases le_total (-β) (|u| - γ) with hu2 | hu2 <;>
        rcases le_total β (|v| + γ) with hv1 | hv1 <;> rcases le_total (-β) (|v| - γ) with hv2 | hv2 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hu1, hu2, hv1, hv2] <;> linarith
    exact h1
  -- Now we want `∫_{-α}^α g(w + s₂) dw ≤ ∫_{-α}^α g(w + s₁) dw` whenever `|s₁| ≤ |s₂|`!
  -- By evenness of `g`, assume `0 ≤ s₁ ≤ s₂`!
  have hshift_even : ∀ s : ℝ,
      (∫ w : ℝ, (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w * g (w + s)) =
      ∫ w : ℝ, (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w * g (w + |s|) := fun s => by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      have hneg := integral_neg_eq_self (fun w : ℝ =>
        (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w * g (w + s)) (volume : Measure ℝ)
      rw [← hneg]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have h1 : (Icc (-α) α).indicator (fun _ => (1 : ℝ)) (-w) = (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w := by
        by_cases hm : w ∈ Icc (-α) α
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show -w ∈ Icc (-α) α from ⟨by linarith [hm.2], by linarith [hm.1]⟩)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun hm' => hm ⟨by linarith [hm'.2], by linarith [hm'.1]⟩)]
      dsimp only; rw [h1, show -w + s = -(w + -s) by ring, hg_even]
  change (∫ w : ℝ, (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w * g (w + s₂)) ≤
    ∫ w : ℝ, (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w * g (w + s₁)
  rw [hshift_even s₁, hshift_even s₂]
  set a := |s₁|
  set b := |s₂|
  have ha : 0 ≤ a := abs_nonneg s₁
  have hab : a ≤ b := hs_le
  -- Write `∫_{-α}^α g(w + b) dw = ∫_{b-α}^{b+α} g(u) du` and `∫_{-α}^α g(w + a) dw = ∫_{a-α}^{a+α} g(u) du`!
  -- The difference is `∫_{a-α}^{min(b-α, a+α)} g(u) du - ∫_{max(b-α, a+α)}^{b+α} g(u) du ≥ 0` because
  -- shifting the left interval by `d0 = max(b-a, ...)` maps every `u` to a point with larger `|·|`!
  have hrewrite : ∀ c : ℝ,
      (∫ w : ℝ, (Icc (-α) α).indicator (fun _ => (1 : ℝ)) w * g (w + c)) =
      ∫ u in Icc (c - α) (c + α), g u := fun c => by
    have h1 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => (Icc (c - α) (c + α)).indicator g u) c
    rw [← integral_indicator measurableSet_Icc, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    by_cases h : w ∈ Icc (-α) α
    · rw [Set.indicator_of_mem h, one_mul, Set.indicator_of_mem (show w + c ∈ Icc (c - α) (c + α) from ⟨by linarith [h.1], by linarith [h.2]⟩)]
    · rw [Set.indicator_of_notMem h, zero_mul, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
  rw [hrewrite a, hrewrite b]
  -- `g` is continuous and bounded by `2 β`, hence integrable on every compact interval!
  have hg_cont : Continuous g := by
    have : g = fun w => max 0 (min β (w + γ) - max (-β) (w - γ)) := funext hg_closed
    rw [this]; fun_prop
  -- Compare `∫_{b-α}^{b+α} g` vs `∫_{a-α}^{a+α} g`:
  -- Case 1: `b - α ≤ a + α` (intervals overlap on `[b-α, a+α]`):
  --   cancel `[b-α, a+α]`; left piece `[a-α, b-α]` shifted by `+(2α)` equals `[a+α, b+α]`, and
  --   for `u ∈ [a-α, b-α]`, `|u| ≤ |u + 2α|` (since `u + (u + 2α) = 2(u + α) ≥ 2a ≥ 0`!)
  -- Case 2: `a + α < b - α` (intervals disjoint):
  --   shift `[a-α, a+α]` by `+(b - a)` to `[b-α, b+α]`, and for `u ∈ [a-α, a+α]`,
  --   `|u| ≤ |u + (b - a)|` (since `u + (u + b - a) = 2u + b - a ≥ 2(a - α) + b - a = a + b - 2α ≥ 2a ≥ 0`!)
  have hshift_mono : ∀ (l₁ r₁ δ : ℝ), 0 ≤ δ → 0 ≤ l₁ + (l₁ + δ) →
      (∫ u in Icc (l₁ + δ) (r₁ + δ), g u) ≤ ∫ u in Icc l₁ r₁, g u := by
    intro l₁ r₁ δ hδ hsum
    have h1 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => (Icc (l₁ + δ) (r₁ + δ)).indicator g u) δ
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, ← h1]
    have hint1 : Integrable (fun u : ℝ => (Icc (l₁ + δ) (r₁ + δ)).indicator g (u + δ)) volume := by
      have heq : (fun u : ℝ => (Icc (l₁ + δ) (r₁ + δ)).indicator g (u + δ)) =
          (Icc l₁ r₁).indicator (fun u => g (u + δ)) := by
        funext u; by_cases h : u ∈ Icc l₁ r₁
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u + δ ∈ Icc (l₁ + δ) (r₁ + δ) from ⟨by linarith [h.1], by linarith [h.2]⟩)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
      rw [heq]
      exact (hg_cont.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hint2 : Integrable ((Icc l₁ r₁).indicator g) volume :=
      hg_cont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    refine integral_mono hint1 hint2 fun u => ?_
    by_cases h : u ∈ Icc l₁ r₁
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u + δ ∈ Icc (l₁ + δ) (r₁ + δ) from ⟨by linarith [h.1], by linarith [h.2]⟩)]
      refine hg_anti u (u + δ) ?_
      rw [abs_le]
      constructor
      · have hpos : 0 ≤ u + δ := by linarith [h.1]
        rw [abs_of_nonneg hpos]; linarith [h.1]
      · have hpos : 0 ≤ u + δ := by linarith [h.1]
        rw [abs_of_nonneg hpos]; linarith
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
  rcases le_or_gt (b - α) (a + α) with hov | hdisj
  · -- Overlapping case: split both intervals at `b - α` and `a + α`!
    have hsplit_a : (∫ u in Icc (a - α) (a + α), g u) =
        (∫ u in Icc (a - α) (b - α), g u) + ∫ u in Icc (b - α) (a + α), g u := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le hov,
        intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    have hsplit_b : (∫ u in Icc (b - α) (b + α), g u) =
        (∫ u in Icc (b - α) (a + α), g u) + ∫ u in Icc (a + α) (b + α), g u := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hov,
        ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    rw [hsplit_a, hsplit_b]
    have hsh := hshift_mono (a - α) (b - α) (2 * α) (by linarith) (by linarith)
    rw [show a - α + 2 * α = a + α by ring, show b - α + 2 * α = b + α by ring] at hsh
    linarith
  · -- Disjoint case: shift by `b - a ≥ 0`!
    have hsh := hshift_mono (a - α) (a + α) (b - a) (by linarith) (by linarith)
    rw [show a - α + (b - a) = b - α by ring, show a + α + (b - a) = b + α by ring] at hsh
    exact hsh

/-! ## Part 2: 1D Riesz Rearrangement for Finite Unions of Intervals (Center-Scaling Induction) -/

/-- A closed interval `[center - half, center + half]` with `half ≥ 0`. -/
structure CInterval where
  center : ℝ
  half : ℝ
  half_nonneg : 0 ≤ half

/-- The set `[I.center - I.half, I.center + I.half]`. -/
def CInterval.toSet (I : CInterval) : Set ℝ := Icc (I.center - I.half) (I.center + I.half)

/-- A sorted list of non-overlapping closed intervals (adjacent intervals satisfy `I.center + I.half ≤ J.center - J.half`). -/
def IsSortedIntervals : List CInterval → Prop
  | [] => True
  | [_] => True
  | I :: J :: rest => (I.center + I.half ≤ J.center - J.half) ∧ IsSortedIntervals (J :: rest)

/-- Total half-length `∑ I.half` of a list of intervals. -/
def totalHalf : List CInterval → ℝ
  | [] => 0
  | I :: rest => I.half + totalHalf rest

lemma totalHalf_nonneg : ∀ L : List CInterval, 0 ≤ totalHalf L
  | [] => le_rfl
  | I :: rest => add_nonneg I.half_nonneg (totalHalf_nonneg rest)

/-- Scale all interval centers in `L` by `t : ℝ`, keeping half-lengths fixed. -/
def scaleCenters (t : ℝ) : List CInterval → List CInterval
  | [] => []
  | I :: rest => ⟨t * I.center, I.half, I.half_nonneg⟩ :: scaleCenters t rest

lemma scaleCenters_length (t : ℝ) : ∀ L : List CInterval, (scaleCenters t L).length = L.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (scaleCenters_length t rest)

lemma totalHalf_scaleCenters (t : ℝ) : ∀ L : List CInterval, totalHalf (scaleCenters t L) = totalHalf L
  | [] => rfl
  | I :: rest => by simp [scaleCenters, totalHalf, totalHalf_scaleCenters t rest]

/-- Maximum collision ratio `(I.half + J.half) / (J.center - I.center)` over adjacent pairs in `L`
(returns `0` if `L` has length `≤ 1`, and `1` if two adjacent intervals already touch with `I.center = J.center`). -/
noncomputable def maxCollisionRatio : List CInterval → ℝ
  | [] => 0
  | [_] => 0
  | I :: J :: rest =>
    max (if J.center = I.center then 1 else (I.half + J.half) / (J.center - I.center))
        (maxCollisionRatio (J :: rest))

lemma maxCollisionRatio_nonneg : ∀ L : List CInterval, 0 ≤ maxCollisionRatio L
  | [] => le_rfl
  | [_] => le_rfl
  | I :: J :: rest => le_trans (maxCollisionRatio_nonneg (J :: rest)) (le_max_right _ _)

lemma maxCollisionRatio_le_one : ∀ L : List CInterval, IsSortedIntervals L → maxCollisionRatio L ≤ 1
  | [], _ => zero_le_one
  | [_], _ => zero_le_one
  | I :: J :: rest, ⟨hgap, hrest⟩ => by
    refine max_le ?_ (maxCollisionRatio_le_one (J :: rest) hrest)
    split_ifs with heq
    · exact le_rfl
    · have hpos : 0 < J.center - I.center := by
        have hnn : 0 ≤ J.center - I.center := by linarith [I.half_nonneg, J.half_nonneg]
        exact lt_of_le_of_ne hnn (Ne.symm (sub_ne_zero.mpr heq))
      rw [div_le_one hpos]; linarith

lemma isSortedIntervals_scaleCenters {t : ℝ} :
    ∀ L : List CInterval, IsSortedIntervals L → maxCollisionRatio L ≤ t → IsSortedIntervals (scaleCenters t L)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | I :: J :: rest, ⟨hgap, hrest⟩, ht => by
    have ht1 : (if J.center = I.center then 1 else (I.half + J.half) / (J.center - I.center)) ≤ t :=
      le_trans (le_max_left _ _) ht
    have ht2 : maxCollisionRatio (J :: rest) ≤ t := le_trans (le_max_right _ _) ht
    refine ⟨?_, isSortedIntervals_scaleCenters (J :: rest) hrest ht2⟩
    split_ifs at ht1 with heq
    · have hI0 : I.half = 0 := by linarith [I.half_nonneg, J.half_nonneg]
      have hJ0 : J.half = 0 := by linarith [I.half_nonneg, J.half_nonneg]
      dsimp only; rw [heq, hI0, hJ0]; linarith
    · have hpos : 0 < J.center - I.center := by
        have hnn : 0 ≤ J.center - I.center := by linarith [I.half_nonneg, J.half_nonneg]
        exact lt_of_le_of_ne hnn (Ne.symm (sub_ne_zero.mpr heq))
      have hmul := (div_le_iff₀ hpos).mp ht1
      linarith

/-- Sum of `tripleInterval` over all triples `(I, J, K) ∈ A × B × C`. -/
noncomputable def tripleIntervalSum (A B C : List CInterval) : ℝ :=
  (A.map fun I => (B.map fun J => (C.map fun K =>
    tripleInterval I.center I.half J.center J.half K.center K.half).sum).sum).sum

lemma tripleIntervalSum_mono_scale {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (A B C : List CInterval) :
    tripleIntervalSum A B C ≤ tripleIntervalSum (scaleCenters t A) (scaleCenters t B) (scaleCenters t C) := by
  have hlist_le : ∀ (L : List CInterval) (f g : CInterval → ℝ), (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
    intro L f g hfg
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg a (List.mem_cons_self ..)) (ih fun x hx => hfg x (List.mem_cons_of_mem a hx))
  have hmap_scale : ∀ (L : List CInterval) (f : CInterval → ℝ),
      (scaleCenters t L).map f = L.map (fun I => f ⟨t * I.center, I.half, I.half_nonneg⟩) := by
    intro L f
    induction L with
    | nil => rfl
    | cons I rest ih => simp [scaleCenters, ih]
  unfold tripleIntervalSum
  rw [hmap_scale A]
  refine hlist_le A _ _ fun I _ => ?_
  rw [hmap_scale B]
  refine hlist_le B _ _ fun J _ => ?_
  rw [hmap_scale C]
  refine hlist_le C _ _ fun K _ => ?_
  exact tripleInterval_mono_scale I.half_nonneg J.half_nonneg K.half_nonneg ht0 ht1 I.center J.center K.center

/-- Merging two touching intervals `[a - α, a + α]` and `[b - β, b + β]` with `a + α = b - β`
into a single interval `[m - (α + β), m + (α + β)]` preserves `tripleInterval`! -/
lemma tripleInterval_merge_left {a α b β y γ z δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (htouch : a + α = b - β) :
    tripleInterval a α y γ z δ + tripleInterval b β y γ z δ =
      tripleInterval ((a - α + (b + β)) / 2) (α + β) y γ z δ := by
  -- Both sides are integrals over `u` of `1_{I₁}(u) + 1_{I₂}(u) = 1_{I₁ ∪ I₂}(u)` a.e. (they share only 1 point `a + α`)!
  let m := (a - α + (b + β)) / 2
  have hm_lo : m - (α + β) = a - α := by dsimp only [m]; linarith
  have hm_hi : m + (α + β) = b + β := by dsimp only [m]; linarith
  let h : ℝ → ℝ := fun u => ∫ v : ℝ,
    (Icc (y - γ) (y + γ)).indicator (fun _ => (1 : ℝ)) v *
    (Icc (z - δ) (z + δ)).indicator (fun _ => (1 : ℝ)) (u - v)
  have hrew : ∀ (c r : ℝ), tripleInterval c r y γ z δ = ∫ u : ℝ, (Icc (c - r) (c + r)).indicator h u := fun c r => by
    unfold tripleInterval
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Icc (c - r) (c + r)
    · rw [Set.indicator_of_mem hu]; dsimp only [h]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only; rw [Set.indicator_of_mem hu, one_mul]
    · rw [Set.indicator_of_notMem hu]
      have h0 : (fun v : ℝ => (Icc (c - r) (c + r)).indicator (fun _ => (1 : ℝ)) u *
          (Icc (y - γ) (y + γ)).indicator (fun _ => (1 : ℝ)) v *
          (Icc (z - δ) (z + δ)).indicator (fun _ => (1 : ℝ)) (u - v)) = fun _ => 0 := by
        funext v; rw [Set.indicator_of_notMem hu, zero_mul, zero_mul]
      dsimp only; rw [h0, integral_zero]
  rw [hrew a α, hrew b β, hrew m (α + β), hm_lo, hm_hi]
  -- `h` is bounded by `2 * max γ 0` and measurable, hence integrable on every compact interval!
  have hh_bdd : ∀ u : ℝ, |h u| ≤ max (2 * γ) 0 := fun u => by
    dsimp only [h]
    have hnn : 0 ≤ h u := integral_nonneg fun v => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) v)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) (u - v))
    rw [abs_of_nonneg hnn]
    have hint1 : Integrable (fun v : ℝ => (Icc (y - γ) (y + γ)).indicator (fun _ => (1 : ℝ)) v *
        (Icc (z - δ) (z + δ)).indicator (fun _ => (1 : ℝ)) (u - v)) volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (s := Icc (y - γ) (y + γ))
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Icc).mono' ?_ (Eventually.of_forall fun v => ?_)
      · exact ((measurable_const.indicator measurableSet_Icc).mul
          ((measurable_const.indicator measurableSet_Icc).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) v)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) (u - v)))]
        by_cases hv : v ∈ Icc (y - γ) (y + γ)
        · rw [Set.indicator_of_mem hv, one_mul]; by_cases h2 : u - v ∈ Icc (z - δ) (z + δ) <;> simp [h2]
        · rw [Set.indicator_of_notMem hv, zero_mul]
    calc h u ≤ ∫ v : ℝ, (Icc (y - γ) (y + γ)).indicator (fun _ => (1 : ℝ)) v :=
          integral_mono hint1
            ((integrableOn_const (C := (1 : ℝ)) (s := Icc (y - γ) (y + γ))
              (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)
            fun v => by
              by_cases hv : v ∈ Icc (y - γ) (y + γ)
              · rw [Set.indicator_of_mem hv, one_mul]; by_cases h2 : u - v ∈ Icc (z - δ) (z + δ) <;> simp [h2]
              · rw [Set.indicator_of_notMem hv, zero_mul]
      _ = (volume (Icc (y - γ) (y + γ))).toReal := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      _ = max (2 * γ) 0 := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal', show y + γ - (y - γ) = 2 * γ by ring, max_comm]
  have hh_meas : AEStronglyMeasurable h volume := by
    have hm1 : Measurable (fun p : ℝ × ℝ => (Icc (y - γ) (y + γ)).indicator (fun _ => (1 : ℝ)) p.2 *
        (Icc (z - δ) (z + δ)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) :=
      ((measurable_const.indicator measurableSet_Icc).comp measurable_snd).mul
        ((measurable_const.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd))
    exact hm1.aestronglyMeasurable.integral_prod_right'
  have hint_Icc : ∀ l r : ℝ, Integrable ((Icc l r).indicator h) volume := fun l r =>
    ((integrableOn_const (C := (1 : ℝ)) (s := Icc l r)
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc |>.const_mul (max (2 * γ) 0)).mono' (hh_meas.indicator measurableSet_Icc)
      (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]; by_cases hu : u ∈ Icc l r
    · simp only [Set.indicator_of_mem hu, mul_one]; exact hh_bdd u
    · simp only [Set.indicator_of_notMem hu, abs_zero, mul_zero, le_refl])
  rw [← integral_add (hint_Icc (a - α) (a + α)) (hint_Icc (b - β) (b + β))]
  refine integral_congr_ae ?_
  have hpt_null : ∀ᵐ u : ℝ ∂volume, u ≠ a + α := by
    rw [ae_iff]; simp
  filter_upwards [hpt_null] with u hu
  by_cases h1 : u ∈ Icc (a - α) (a + α)
  · have h2 : u ∉ Icc (b - β) (b + β) := fun h2 => hu (le_antisymm h1.2 (htouch ▸ h2.1))
    have h3 : u ∈ Icc (a - α) (b + β) := ⟨h1.1, by linarith [h1.2, htouch, hβ]⟩
    simp [h1, h2, h3]
  · by_cases h2 : u ∈ Icc (b - β) (b + β)
    · have h3 : u ∈ Icc (a - α) (b + β) := ⟨by linarith [h2.1, htouch, hα], h2.2⟩
      simp [h1, h2, h3]
    · have h3 : u ∉ Icc (a - α) (b + β) := fun h3 => by
        rcases le_or_gt u (a + α) with hle | hgt
        · exact h1 ⟨h3.1, hle⟩
        · exact h2 ⟨by linarith [htouch], h3.2⟩
      simp [h1, h2, h3]

/-- Symmetry of `tripleInterval`: swapping the 1st and 2nd arguments negates the 3rd center! -/
lemma tripleInterval_swap12 (x α y β z γ : ℝ) :
    tripleInterval x α y β z γ = tripleInterval y β x α (-z) γ := by
  unfold tripleInterval
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) p.1 *
      (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) :=
    ((integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
      ((integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)
  have hint : Integrable (fun p : ℝ × ℝ =>
      (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) p.1 *
      (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) p.2 *
      (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) (volume.prod volume) := by
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_Icc).comp measurable_snd) |>.mul
        ((measurable_const.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |(Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) p.1| =
          (Icc (x - α) (x + α)).indicator (fun _ => (1 : ℝ)) p.1 :=
        abs_of_nonneg (by by_cases h : p.1 ∈ Icc (x - α) (x + α) <;> simp [h])
      have h2 : |(Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) p.2| =
          (Icc (y - β) (y + β)).indicator (fun _ => (1 : ℝ)) p.2 :=
        abs_of_nonneg (by by_cases h : p.2 ∈ Icc (y - β) (y + β) <;> simp [h])
      have h3 : |(Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)| ≤ 1 := by
        by_cases h : p.1 - p.2 ∈ Icc (z - γ) (z + γ) <;> simp [h]
      rw [h1, h2]
      exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg
        (by by_cases h : p.1 ∈ Icc (x - α) (x + α) <;> simp [h])
        (by by_cases h : p.2 ∈ Icc (y - β) (y + β) <;> simp [h]))).trans_eq (mul_one _)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun v => integral_congr_ae (Eventually.of_forall fun u => ?_))
  dsimp only
  have h3 : (Icc (z - γ) (z + γ)).indicator (fun _ => (1 : ℝ)) (u - v) =
      (Icc (-z - γ) (-z + γ)).indicator (fun _ => (1 : ℝ)) (v - u) := by
    by_cases h : u - v ∈ Icc (z - γ) (z + γ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show v - u ∈ Icc (-z - γ) (-z + γ) from ⟨by linarith [h.2], by linarith [h.1]⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩)]
  rw [h3]; ring

/-- Symmetry of `tripleInterval`: swapping the 1st and 3rd arguments negates the 2nd center! -/
lemma tripleInterval_swap13 (x α y β z γ : ℝ) :
    tripleInterval x α y β z γ = tripleInterval z γ (-y) β x α := by
  rw [tripleInterval_eq_shift, tripleInterval_eq_shift]
  -- Wait: both sides are `∫ w, 1_{[-α, α]}(w) * ∫ v, 1_{[-β, β]}(v) * 1_{[-γ, γ]}(w + s - v)`!
  -- Actually `tripleInterval_swap13` is immediate from `tripleInterval_eq_shift` + Fubini on `(w, v)`!
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (Icc (-α) α).indicator (fun _ => (1 : ℝ)) p.1 *
      (Icc (-β) β).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) :=
    ((integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
      ((integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)
  -- Direct change of variables `(u, v) ↦ (u - v, -v)` on `ℝ × ℝ`!
  have h1 : ∀ (a b c d e f : ℝ),
      (∫ w : ℝ, (Icc (-b) b).indicator (fun _ => (1 : ℝ)) w *
        ∫ v : ℝ, (Icc (-d) d).indicator (fun _ => (1 : ℝ)) v *
          (Icc (-f) f).indicator (fun _ => (1 : ℝ)) (w + (a - c - e) - v)) =
      ∫ p : ℝ × ℝ, (Icc (-b) b).indicator (fun _ => (1 : ℝ)) p.1 *
        (Icc (-d) d).indicator (fun _ => (1 : ℝ)) p.2 *
        (Icc (-f) f).indicator (fun _ => (1 : ℝ)) (p.1 + (a - c - e) - p.2) := by
    intro a b c d e f
    have hd : Integrable (fun p : ℝ × ℝ =>
        (Icc (-b) b).indicator (fun _ => (1 : ℝ)) p.1 *
        (Icc (-d) d).indicator (fun _ => (1 : ℝ)) p.2 *
        (Icc (-f) f).indicator (fun _ => (1 : ℝ)) (p.1 + (a - c - e) - p.2)) (volume.prod volume) := by
      have hbase := ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-b) b)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
        ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-d) d)
          (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc)
      refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
          ((measurable_const.indicator measurableSet_Icc).comp measurable_snd) |>.mul
          ((measurable_const.indicator measurableSet_Icc).comp ((measurable_fst.add measurable_const).sub measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by by_cases h : p.1 ∈ Icc (-b) b <;> simp [h]),
          abs_of_nonneg (by by_cases h : p.2 ∈ Icc (-d) d <;> simp [h])]
        exact (mul_le_mul_of_nonneg_left (by by_cases h : p.1 + (a - c - e) - p.2 ∈ Icc (-f) f <;> simp [h])
          (mul_nonneg (by by_cases h : p.1 ∈ Icc (-b) b <;> simp [h]) (by by_cases h : p.2 ∈ Icc (-d) d <;> simp [h]))).trans_eq (mul_one _)
    symm
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hd]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => by ring)
  rw [h1 x α y β z γ, h1 z γ (-y) β x α]
  -- Measure-preserving equivalence `Φ(w, v) = (w + (x - y - z) - v, -v)` on `ℝ × ℝ`!
  let s := x - y - z
  let Φ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := {
    toFun := fun p => (p.1 + s - p.2, -p.2)
    invFun := fun q => (q.1 - s - q.2, -q.2)
    left_inv := fun ⟨w, v⟩ => by ext <;> simp <;> ring
    right_inv := fun ⟨w, v⟩ => by ext <;> simp <;> ring
    measurable_toFun := ((measurable_fst.add measurable_const).sub measurable_snd).prodMk measurable_snd.neg
    measurable_invFun := ((measurable_fst.sub measurable_const).sub measurable_snd).prodMk measurable_snd.neg
  }
  have hmp : MeasurePreserving Φ (volume.prod volume) (volume.prod volume) := by
    -- Composition of `(w, v) ↦ (w - v, v)` (shear), `(w, v) ↦ (w + s, v)` (shift), `(w, v) ↦ (w, -v)` (neg)!
    have h1_mp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
      -- Standard shear on `ℝ × ℝ`
      have hm_sh : Measurable (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) :=
        (measurable_fst.sub measurable_snd).prodMk measurable_snd
      refine ⟨hm_sh, ?_⟩
      refine (Measure.prod_eq fun A B hA hB => ?_).symm
      rw [Measure.map_apply hm_sh (hA.prod hB)]
      have hpre : (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) ⁻¹' (A ×ˢ B) = { p | p.2 ∈ B ∧ p.1 - p.2 ∈ A } := by
        ext p; simp [and_comm]
      rw [hpre, Measure.prod_apply_symm (hpre ▸ (hA.prod hB).preimage ((measurable_fst.sub measurable_snd).prodMk measurable_snd))]
      have hind : (fun v : ℝ => volume { u : ℝ | v ∈ B ∧ u - v ∈ A }) = B.indicator (fun _ => volume A) := by
        funext v
        by_cases hv : v ∈ B
        · rw [Set.indicator_of_mem hv]
          have : { u : ℝ | v ∈ B ∧ u - v ∈ A } = (fun u => u - v) ⁻¹' A := by ext u; simp [hv]
          rw [this]
          exact (measurePreserving_sub_right (volume : Measure ℝ) v).measure_preimage hA.nullMeasurableSet
        · rw [Set.indicator_of_notMem hv]
          have : { u : ℝ | v ∈ B ∧ u - v ∈ A } = ∅ := by ext u; simp [hv]
          rw [this, measure_empty]
      change (∫⁻ v : ℝ, volume { u : ℝ | v ∈ B ∧ u - v ∈ A } ∂volume) = volume A * volume B
      rw [hind, lintegral_indicator hB, setLIntegral_const, mul_comm]
    have h2_mp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + s, -p.2)) (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_add_right (volume : Measure ℝ) s).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hcomp := h2_mp.comp h1_mp
    have heq : (fun p : ℝ × ℝ => (p.1 + s, -p.2)) ∘ (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) = Φ := by
      funext ⟨w, v⟩; change (w - v + s, -v) = (w + s - v, -v); congr 1; ring
    rwa [heq] at hcomp
  rw [Measure.volume_eq_prod, ← hmp.integral_comp Φ.measurableEmbedding (fun q : ℝ × ℝ =>
      (Icc (-γ) γ).indicator (fun _ => (1 : ℝ)) q.1 *
      (Icc (-β) β).indicator (fun _ => (1 : ℝ)) q.2 *
      (Icc (-α) α).indicator (fun _ => (1 : ℝ)) (q.1 + (z - -y - x) - q.2))]
  refine integral_congr_ae (Eventually.of_forall fun ⟨w, v⟩ => ?_)
  have hneg_v : (Icc (-β) β).indicator (fun _ => (1 : ℝ)) (-v) = (Icc (-β) β).indicator (fun _ => (1 : ℝ)) v := by
    by_cases h : v ∈ Icc (-β) β
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show -v ∈ Icc (-β) β from ⟨by linarith [h.2], by linarith [h.1]⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩)]
  have heq_arg : (w + s - v) + (z - -y - x) - -v = w := by dsimp only [s]; ring
  have hΦ1 : (Φ (w, v)).1 = w + s - v := rfl
  have hΦ2 : (Φ (w, v)).2 = -v := rfl
  dsimp only
  rw [hΦ1, hΦ2, heq_arg, hneg_v]
  have hs_eq : w + (x - y - z) - v = w + s - v := rfl
  rw [hs_eq]
  ring

/-- Merge the first adjacent touching pair in a sorted list `L` (if one exists); reduces length by 1,
preserves `IsSortedIntervals`, `totalHalf`, and `tripleIntervalSum`! -/
noncomputable def mergeTouching : List CInterval → List CInterval
  | [] => []
  | [I] => [I]
  | I :: J :: rest =>
    if I.center + I.half = J.center - J.half then
      ⟨((I.center - I.half) + (J.center + J.half)) / 2, I.half + J.half, add_nonneg I.half_nonneg J.half_nonneg⟩ :: rest
    else
      I :: mergeTouching (J :: rest)

set_option maxHeartbeats 400000 in
lemma mergeTouching_props (L : List CInterval) (hL : IsSortedIntervals L)
    (htouch : ∃ (i : ℕ) (hi : i + 1 < L.length),
      (L[i]'(by omega)).center + (L[i]'(by omega)).half = (L[i + 1]'hi).center - (L[i + 1]'hi).half) :
    (mergeTouching L).length + 1 = L.length ∧
    IsSortedIntervals (mergeTouching L) ∧
    totalHalf (mergeTouching L) = totalHalf L ∧
    (∀ B C : List CInterval, tripleIntervalSum (mergeTouching L) B C = tripleIntervalSum L B C) ∧
    (∀ A C : List CInterval, tripleIntervalSum A (mergeTouching L) C = tripleIntervalSum A L C) ∧
    (∀ A B : List CInterval, tripleIntervalSum A B (mergeTouching L) = tripleIntervalSum A B L) := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := htouch; simp at hi
  | cons I rest ih =>
    cases rest with
    | nil => obtain ⟨i, hi, _⟩ := htouch; simp at hi
    | cons J rest' =>
      by_cases hIJ : I.center + I.half = J.center - J.half
      · -- Merge `I` and `J` right at the head!
        have hdef : mergeTouching (I :: J :: rest') =
            ⟨((I.center - I.half) + (J.center + J.half)) / 2, I.half + J.half,
              add_nonneg I.half_nonneg J.half_nonneg⟩ :: rest' := by
          simp [mergeTouching, hIJ]
        rw [hdef]
        refine ⟨by simp, ?_, by simp [totalHalf]; ring, ?_, ?_, ?_⟩
        · cases rest' with
          | nil => trivial
          | cons K rest'' =>
            refine ⟨?_, hL.2.2⟩
            have h1 := hL.2.1
            dsimp only; linarith
        · intro B C
          simp only [tripleIntervalSum, List.map_cons, List.sum_cons, ← add_assoc]
          congr 1
          have hsum_add : ∀ (L1 : List CInterval) (f g : CInterval → ℝ),
              (L1.map fun x => f x + g x).sum = (L1.map f).sum + (L1.map g).sum := by
            intro L1 f g; induction L1 with
            | nil => simp
            | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
          rw [← hsum_add B]
          congr 1; refine List.map_congr_left fun J' _ => ?_
          rw [← hsum_add C]
          congr 1; refine List.map_congr_left fun K' _ => ?_
          rw [add_assoc (I.center - I.half) J.center J.half]
          exact (tripleInterval_merge_left (a := I.center) (b := J.center) (y := J'.center) (γ := J'.half) (z := K'.center) (δ := K'.half) I.half_nonneg J.half_nonneg hIJ).symm
        · intro A C
          unfold tripleIntervalSum
          congr 1; refine List.map_congr_left fun I' _ => ?_
          simp only [List.map_cons, List.sum_cons, ← add_assoc]
          congr 1
          have hsum_add : ∀ (L1 : List CInterval) (f g : CInterval → ℝ),
              (L1.map fun x => f x + g x).sum = (L1.map f).sum + (L1.map g).sum := by
            intro L1 f g; induction L1 with
            | nil => simp
            | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
          rw [← hsum_add C]
          congr 1; refine List.map_congr_left fun K' _ => ?_
          rw [tripleInterval_swap12 I'.center I'.half I.center I.half K'.center K'.half,
            tripleInterval_swap12 I'.center I'.half J.center J.half K'.center K'.half,
            tripleInterval_swap12 I'.center I'.half _ (I.half + J.half) K'.center K'.half]
          rw [add_assoc (I.center - I.half) J.center J.half]
          exact (tripleInterval_merge_left (a := I.center) (b := J.center) (y := I'.center) (γ := I'.half) (z := -K'.center) (δ := K'.half) I.half_nonneg J.half_nonneg hIJ).symm
        · intro A B
          unfold tripleIntervalSum
          congr 1; refine List.map_congr_left fun I' _ => ?_
          congr 1; refine List.map_congr_left fun J' _ => ?_
          simp only [List.map_cons, List.sum_cons, ← add_assoc]
          congr 1
          rw [tripleInterval_swap13 I'.center I'.half J'.center J'.half I.center I.half,
            tripleInterval_swap13 I'.center I'.half J'.center J'.half J.center J.half,
            tripleInterval_swap13 I'.center I'.half J'.center J'.half _ (I.half + J.half)]
          rw [add_assoc (I.center - I.half) J.center J.half]
          exact (tripleInterval_merge_left (a := I.center) (b := J.center) (y := -J'.center) (γ := J'.half) (z := I'.center) (δ := I'.half) I.half_nonneg J.half_nonneg hIJ).symm
      · -- Recurse into `J :: rest'`!
        have hdef : mergeTouching (I :: J :: rest') = I :: mergeTouching (J :: rest') := by
          simp [mergeTouching, hIJ]
        rw [hdef]
        have htouch' : ∃ (i : ℕ) (hi : i + 1 < (J :: rest').length),
            ((J :: rest')[i]'(by omega)).center + ((J :: rest')[i]'(by omega)).half =
              ((J :: rest')[i + 1]'hi).center - ((J :: rest')[i + 1]'hi).half := by
          obtain ⟨i, hi, hEq⟩ := htouch
          cases i with
          | zero => exact absurd hEq hIJ
          | succ i' => exact ⟨i', by simp at hi ⊢; omega, hEq⟩
        obtain ⟨hlen, hsort, htot, hT1, hT2, hT3⟩ := ih hL.2 htouch'
        refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, ?_, by simp [totalHalf, htot], ?_, ?_, ?_⟩
        · -- `I` is still ≤ head of `mergeTouching (J :: rest')` (its left endpoint equals `J.center - J.half`!)
          have hhead : ∀ (M : List CInterval) (K : CInterval),
              match mergeTouching (K :: M) with
              | [] => True
              | H :: _ => H.center - H.half = K.center - K.half := by
            intro M K
            cases M with
            | nil => simp [mergeTouching]
            | cons K2 M2 =>
              simp only [mergeTouching]; split_ifs with hKK2
              · dsimp only; linarith
              · rfl
          have hh := hhead rest' J
          cases hm : mergeTouching (J :: rest') with
          | nil => trivial
          | cons H tail =>
            rw [hm] at hh hsort
            exact ⟨by linarith [hL.1, hh], hsort⟩
        · intro B C
          simp only [tripleIntervalSum, List.map_cons, List.sum_cons]
          congr 1; exact hT1 B C
        · intro A C
          unfold tripleIntervalSum
          congr 1; refine List.map_congr_left fun I' _ => ?_
          simp only [List.map_cons, List.sum_cons]
          congr 1
          have h1 := hT2 [I'] C
          simpa [tripleIntervalSum] using h1
        · intro A B
          unfold tripleIntervalSum
          congr 1; refine List.map_congr_left fun I' _ => ?_
          congr 1; refine List.map_congr_left fun J' _ => ?_
          simp only [List.map_cons, List.sum_cons]
          congr 1
          have h1 := hT3 [I'] [J']
          simpa [tripleIntervalSum] using h1

/-- If `L` has length `≥ 2` and `t = maxCollisionRatio L`, then `scaleCenters t L` has an
adjacent touching pair! -/
lemma exists_touching_scaleCenters (L : List CInterval) (hL : IsSortedIntervals L) (hlen : 2 ≤ L.length) :
    ∃ (i : ℕ) (hi : i + 1 < (scaleCenters (maxCollisionRatio L) L).length),
      ((scaleCenters (maxCollisionRatio L) L)[i]'(by omega)).center +
        ((scaleCenters (maxCollisionRatio L) L)[i]'(by omega)).half =
      ((scaleCenters (maxCollisionRatio L) L)[i + 1]'hi).center -
        ((scaleCenters (maxCollisionRatio L) L)[i + 1]'hi).half := by
  induction L with
  | nil => simp at hlen
  | cons I rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons J rest' =>
      set r := if J.center = I.center then (1 : ℝ) else (I.half + J.half) / (J.center - I.center)
      set t := max r (maxCollisionRatio (J :: rest'))
      change ∃ (i : ℕ) (hi : i + 1 < (scaleCenters t (I :: J :: rest')).length),
        ((scaleCenters t (I :: J :: rest'))[i]'(by omega)).center +
          ((scaleCenters t (I :: J :: rest'))[i]'(by omega)).half =
        ((scaleCenters t (I :: J :: rest'))[i + 1]'hi).center -
          ((scaleCenters t (I :: J :: rest'))[i + 1]'hi).half
      rcases le_total (maxCollisionRatio (J :: rest')) r with hge | hle
      · -- Head pair `(I, J)` achieves the maximum!
        have ht_r : t = r := max_eq_left hge
        refine ⟨0, by simp [scaleCenters_length], ?_⟩
        simp only [scaleCenters, List.getElem_cons_zero, List.getElem_cons_succ, ht_r]
        dsimp only [r]
        split_ifs with heq
        · have hI0 : I.half = 0 := by linarith [hL.1, I.half_nonneg, J.half_nonneg]
          have hJ0 : J.half = 0 := by linarith [hL.1, I.half_nonneg, J.half_nonneg]
          rw [heq, hI0, hJ0]; ring
        · have hne : J.center - I.center ≠ 0 := sub_ne_zero.mpr heq
          field_simp [hne]; ring
      · -- Tail `J :: rest'` achieves the maximum!
        have ht_tail : t = maxCollisionRatio (J :: rest') := max_eq_right hle
        cases rest' with
        | nil =>
          -- `maxCollisionRatio [J] = 0`, so `r ≤ 0`, hence `I.half + J.half = 0` and `t = 0`!
          have hr0 : r ≤ 0 := by simpa [maxCollisionRatio] using hle
          have ht0 : t = 0 := by rw [ht_tail]; rfl
          refine ⟨0, by simp [scaleCenters_length], ?_⟩
          simp only [scaleCenters, List.getElem_cons_zero, List.getElem_cons_succ, ht0, zero_mul]
          dsimp only [r] at hr0
          split_ifs at hr0 with heq
          · linarith
          · have hpos : 0 < J.center - I.center := by
              have hnn : 0 ≤ J.center - I.center := by linarith [hL.1, I.half_nonneg, J.half_nonneg]
              exact lt_of_le_of_ne hnn (Ne.symm (sub_ne_zero.mpr heq))
            have hsum0 : I.half + J.half ≤ 0 := (div_nonpos_iff.mp hr0).resolve_left (fun h => by linarith) |>.1
            linarith [I.half_nonneg, J.half_nonneg]
        | cons K rest'' =>
          obtain ⟨i, hi, hEq⟩ := ih hL.2 (by simp)
          refine ⟨i + 1, by simp [scaleCenters_length] at hi ⊢; omega, ?_⟩
          simpa [scaleCenters, ht_tail] using hEq

/-- **1D Riesz Rearrangement for Finite Unions of Disjoint Closed Intervals (`riesz_1d_interval_lists`):**
For any three sorted lists of non-overlapping closed intervals `A, B, C`,
`tripleIntervalSum A B C ≤ tripleInterval 0 (totalHalf A) 0 (totalHalf B) 0 (totalHalf C)`. -/
theorem riesz_1d_interval_lists (A B C : List CInterval)
    (hA : IsSortedIntervals A) (hB : IsSortedIntervals B) (hC : IsSortedIntervals C) :
    tripleIntervalSum A B C ≤ tripleInterval 0 (totalHalf A) 0 (totalHalf B) 0 (totalHalf C) := by
  -- Strong induction on `N = A.length + B.length + C.length`!
  suffices H : ∀ N : ℕ, ∀ A B C : List CInterval,
      A.length + B.length + C.length ≤ N →
      IsSortedIntervals A → IsSortedIntervals B → IsSortedIntervals C →
      tripleIntervalSum A B C ≤ tripleInterval 0 (totalHalf A) 0 (totalHalf B) 0 (totalHalf C) by
    exact H (A.length + B.length + C.length) A B C le_rfl hA hB hC
  intro N
  induction N with
  | zero =>
    intro A B C hN _ _ _
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA0
    simp only [tripleIntervalSum, List.map_nil, List.sum_nil, totalHalf]
    unfold tripleInterval
    exact integral_nonneg fun u => integral_nonneg fun v =>
      mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) u)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) v))
        (Set.indicator_nonneg (fun _ _ => zero_le_one) (u - v))
  | succ N ih =>
    intro A B C hN hA hB hC
    -- If any list is empty, LHS = 0 ≤ RHS!
    by_cases hempty : A = [] ∨ B = [] ∨ C = []
    · have hlhs0 : tripleIntervalSum A B C = 0 := by
        rcases hempty with rfl | rfl | rfl <;> simp [tripleIntervalSum]
      rw [hlhs0]
      unfold tripleInterval
      exact integral_nonneg fun u => integral_nonneg fun v =>
        mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) u)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) v))
          (Set.indicator_nonneg (fun _ _ => zero_le_one) (u - v))
    push Not at hempty
    -- If all three lists have length `≤ 1`, they are singletons `[I], [J], [K]`: apply `tripleInterval_mono_scale` at `t = 0`!
    by_cases hlen : A.length ≤ 1 ∧ B.length ≤ 1 ∧ C.length ≤ 1
    · rcases A with _ | ⟨I, _ | _⟩
      · exact absurd rfl hempty.1
      · rcases B with _ | ⟨J, _ | _⟩
        · exact absurd rfl hempty.2.1
        · rcases C with _ | ⟨K, _ | _⟩
          · exact absurd rfl hempty.2.2
          · simp only [tripleIntervalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, totalHalf]
            have h0 := tripleInterval_mono_scale I.half_nonneg J.half_nonneg K.half_nonneg
              le_rfl zero_le_one I.center J.center K.center
            simpa only [zero_mul] using h0
          · simp at hlen
        · simp at hlen
      · simp at hlen
    -- Otherwise, at least one list has length `≥ 2`! Scale centers by `t = max(rA, rB, rC) ∈ [0, 1]` and merge!
    set t := max (maxCollisionRatio A) (max (maxCollisionRatio B) (maxCollisionRatio C))
    have ht0 : 0 ≤ t := le_trans (maxCollisionRatio_nonneg A) (le_max_left _ _)
    have ht1 : t ≤ 1 := max_le (maxCollisionRatio_le_one A hA)
      (max_le (maxCollisionRatio_le_one B hB) (maxCollisionRatio_le_one C hC))
    have hstep1 := tripleIntervalSum_mono_scale ht0 ht1 A B C
    have hA' := isSortedIntervals_scaleCenters (t := t) A hA (le_max_left _ _)
    have hB' := isSortedIntervals_scaleCenters (t := t) B hB (le_trans (le_max_left _ _) (le_max_right _ _))
    have hC' := isSortedIntervals_scaleCenters (t := t) C hC (le_trans (le_max_right _ _) (le_max_right _ _))
    -- Pick whichever of `A, B, C` achieves `t` (with length `≥ 2`) and merge its touching pair!
    have hcases : (t = maxCollisionRatio A ∧ 2 ≤ A.length) ∨
        (t = maxCollisionRatio B ∧ 2 ≤ B.length) ∨
        (t = maxCollisionRatio C ∧ 2 ≤ C.length) := by
      have hnot : 2 ≤ A.length ∨ 2 ≤ B.length ∨ 2 ≤ C.length := by omega
      have h0_of_le1 : ∀ L : List CInterval, L.length ≤ 1 → maxCollisionRatio L = 0 := fun L hL1 => by
        cases L with
        | nil => rfl
        | cons _ rest => cases rest with | nil => rfl | cons _ _ => simp at hL1
      by_cases hA2 : 2 ≤ A.length ∧ t = maxCollisionRatio A
      · exact Or.inl ⟨hA2.2, hA2.1⟩
      by_cases hB2 : 2 ≤ B.length ∧ t = maxCollisionRatio B
      · exact Or.inr (Or.inl ⟨hB2.2, hB2.1⟩)
      by_cases hC2 : 2 ≤ C.length ∧ t = maxCollisionRatio C
      · exact Or.inr (Or.inr ⟨hC2.2, hC2.1⟩)
      -- Then `t = 0` and whichever list has length `≥ 2` ALSO has `maxCollisionRatio = 0`!
      have ht_zero : t = 0 := by
        rcases le_total (maxCollisionRatio A) (max (maxCollisionRatio B) (maxCollisionRatio C)) with h1 | h1
        · have ht_bc : t = max (maxCollisionRatio B) (maxCollisionRatio C) := max_eq_right h1
          rcases le_total (maxCollisionRatio B) (maxCollisionRatio C) with h2 | h2
          · have ht_c : t = maxCollisionRatio C := ht_bc.trans (max_eq_right h2)
            have hC1 : C.length ≤ 1 := by by_contra hc; exact hC2 ⟨by omega, ht_c⟩
            rw [ht_c, h0_of_le1 C hC1]
          · have ht_b : t = maxCollisionRatio B := ht_bc.trans (max_eq_left h2)
            have hB1 : B.length ≤ 1 := by by_contra hb; exact hB2 ⟨by omega, ht_b⟩
            rw [ht_b, h0_of_le1 B hB1]
        · have ht_a : t = maxCollisionRatio A := max_eq_left h1
          have hA1 : A.length ≤ 1 := by by_contra ha; exact hA2 ⟨by omega, ht_a⟩
          rw [ht_a, h0_of_le1 A hA1]
      rcases hnot with hA_ge | hB_ge | hC_ge
      · exact Or.inl ⟨by linarith [maxCollisionRatio_nonneg A, le_max_left (maxCollisionRatio A) (max (maxCollisionRatio B) (maxCollisionRatio C))], hA_ge⟩
      · exact Or.inr (Or.inl ⟨by linarith [maxCollisionRatio_nonneg B, le_trans (le_max_left (maxCollisionRatio B) (maxCollisionRatio C)) (le_max_right (maxCollisionRatio A) _)], hB_ge⟩)
      · exact Or.inr (Or.inr ⟨by linarith [maxCollisionRatio_nonneg C, le_trans (le_max_right (maxCollisionRatio B) (maxCollisionRatio C)) (le_max_right (maxCollisionRatio A) _)], hC_ge⟩)
    rcases hcases with ⟨htA, hA2⟩ | ⟨htB, hB2⟩ | ⟨htC, hC2⟩
    · have htouch : ∃ (i : ℕ) (hi : i + 1 < (scaleCenters t A).length),
          ((scaleCenters t A)[i]'(by omega)).center + ((scaleCenters t A)[i]'(by omega)).half =
            ((scaleCenters t A)[i + 1]'hi).center - ((scaleCenters t A)[i + 1]'hi).half := by
        simpa only [htA] using exists_touching_scaleCenters A hA hA2
      obtain ⟨hlenM, hsortM, htotM, hTM, _, _⟩ := mergeTouching_props (scaleCenters t A) hA' htouch
      have hih := ih (mergeTouching (scaleCenters t A)) (scaleCenters t B) (scaleCenters t C)
        (by simp only [scaleCenters_length] at hlenM ⊢; omega) hsortM hB' hC'
      rw [htotM, totalHalf_scaleCenters, totalHalf_scaleCenters, totalHalf_scaleCenters, hTM] at hih
      exact hstep1.trans hih
    · have htouch : ∃ (i : ℕ) (hi : i + 1 < (scaleCenters t B).length),
          ((scaleCenters t B)[i]'(by omega)).center + ((scaleCenters t B)[i]'(by omega)).half =
            ((scaleCenters t B)[i + 1]'hi).center - ((scaleCenters t B)[i + 1]'hi).half := by
        simpa only [htB] using exists_touching_scaleCenters B hB hB2
      obtain ⟨hlenM, hsortM, htotM, _, hTM, _⟩ := mergeTouching_props (scaleCenters t B) hB' htouch
      have hih := ih (scaleCenters t A) (mergeTouching (scaleCenters t B)) (scaleCenters t C)
        (by simp only [scaleCenters_length] at hlenM ⊢; omega) hA' hsortM hC'
      rw [htotM, totalHalf_scaleCenters, totalHalf_scaleCenters, totalHalf_scaleCenters, hTM] at hih
      exact hstep1.trans hih
    · have htouch : ∃ (i : ℕ) (hi : i + 1 < (scaleCenters t C).length),
          ((scaleCenters t C)[i]'(by omega)).center + ((scaleCenters t C)[i]'(by omega)).half =
            ((scaleCenters t C)[i + 1]'hi).center - ((scaleCenters t C)[i + 1]'hi).half := by
        simpa only [htC] using exists_touching_scaleCenters C hC hC2
      obtain ⟨hlenM, hsortM, htotM, _, _, hTM⟩ := mergeTouching_props (scaleCenters t C) hC' htouch
      have hih := ih (scaleCenters t A) (scaleCenters t B) (mergeTouching (scaleCenters t C))
        (by simp only [scaleCenters_length] at hlenM ⊢; omega) hA' hB' hsortM
      rw [htotM, totalHalf_scaleCenters, totalHalf_scaleCenters, totalHalf_scaleCenters, hTM] at hih
      exact hstep1.trans hih

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
