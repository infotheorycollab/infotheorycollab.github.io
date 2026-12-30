import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Expansion
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.GaussianLindeberg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Variational Reduction and Single-Macroscopic-Weight Exclusion

Proves Proposition 1 (`prop:variational`) and Proposition 2 (`prop:single-weight`) of
`paper/symmetric-q-stability-outer-regimes/main.tex`:
- Convex conjugate identity `log cosh u = max_{s ∈ [-1, 1]} (s u - I(s))`,
- `V(c) = lim_{q → ∞} log U_q(c) = sup_{n, f} ∑ log cosh(c a_i) = sup_{n, s} (c E|∑ s_i X_i| - ∑ I(s_i))`,
  achieved by balanced odd LTFs,
- Compact finite-dimensional reduction `V_K(c)` with `0 ≤ V(c) - V_K(c) ≤ 3 c^2 / (K + 1)^{1/4}`,
- Single-macroscopic-weight exclusion `prop_single_weight`.
-/

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

open MeasureTheory
open scoped BigOperators

/-! ### 1. Properties of Binary Relative Entropy `binEntI` and Legendre Duality -/

lemma binEntI_neg (s : ℝ) : binEntI (-s) = binEntI s := by
  unfold binEntI; ring_nf

lemma binEntI_zero : binEntI 0 = 0 := by
  unfold binEntI; norm_num

lemma binEntI_one : binEntI 1 = Real.log 2 := by
  unfold binEntI; norm_num

lemma continuousOn_binEntI : ContinuousOn binEntI (Set.Icc (-1) 1) := by
  unfold binEntI
  have h1 : Continuous (fun s : ℝ => (1 + s) / 2 * Real.log (1 + s)) := by
    have hmul : Continuous (fun s : ℝ => (1 + s) * Real.log (1 + s)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have heq : (fun s : ℝ => (1 + s) / 2 * Real.log (1 + s)) =
        fun s : ℝ => (1 / 2 : ℝ) * ((1 + s) * Real.log (1 + s)) := by ext s; ring
    rw [heq]; exact continuous_const.mul hmul
  have h2 : Continuous (fun s : ℝ => (1 - s) / 2 * Real.log (1 - s)) := by
    have hmul : Continuous (fun s : ℝ => (1 - s) * Real.log (1 - s)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have heq : (fun s : ℝ => (1 - s) / 2 * Real.log (1 - s)) =
        fun s : ℝ => (1 / 2 : ℝ) * ((1 - s) * Real.log (1 - s)) := by ext s; ring
    rw [heq]; exact continuous_const.mul hmul
  exact (h1.add h2).continuousOn

lemma hasDerivAt_binEntI {s : ℝ} (hs : |s| < 1) :
    HasDerivAt binEntI ((1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s))) s := by
  have h1p : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
  have h1m : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  have hd1 : HasDerivAt (fun t : ℝ => (1 + t) / 2 * Real.log (1 + t))
      ((1 / 2) * Real.log (1 + s) + 1 / 2) s := by
    have ha : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).const_add 1).div_const 2
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + s)⁻¹) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log h1p.ne'
    convert ha.fun_mul hb using 1
    field_simp [h1p.ne']
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) / 2 * Real.log (1 - t))
      (-(1 / 2) * Real.log (1 - s) - 1 / 2) s := by
    have ha : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-(1 / 2)) s := by
      convert ((hasDerivAt_id' s).const_sub 1).div_const 2 using 1; ring
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - s)⁻¹) s := by
      convert ((hasDerivAt_id' s).const_sub 1).log h1m.ne' using 1; ring
    convert ha.fun_mul hb using 1
    field_simp [h1m.ne']; ring
  unfold binEntI
  convert hd1.add hd2 using 1
  rw [Real.log_div h1p.ne' h1m.ne']; ring

lemma hasDerivAt_atanh {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))) (1 / (1 - s ^ 2)) s := by
  have h1p : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
  have h1m : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  have hd : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - s) ^ 2) s := by
    have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    convert ha.div hb h1m.ne' using 1; ring
  have hlog := (hd.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ)
  convert hlog using 1
  have hne : 1 - s ^ 2 ≠ 0 := by nlinarith
  field_simp [h1p.ne', h1m.ne', hne]; ring

/-- Lower bound `I(s) ≥ s^2 / 2 + s^4 / 12` for all `s ∈ [-1, 1]`. -/
lemma binEntI_ge_quad_quartic {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    s ^ 2 / 2 + s ^ 4 / 12 ≤ binEntI s := by
  suffices hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ 2 / 2 + t ^ 4 / 12 ≤ binEntI t by
    rcases le_or_gt 0 s with h | h
    · exact hpos s ⟨h, hs.2⟩
    · have := hpos (-s) ⟨by linarith, by linarith [hs.1]⟩
      rw [binEntI_neg] at this; convert this using 1; ring
  intro t ht
  have hcont : ContinuousOn (fun x => binEntI x - (x ^ 2 / 2 + x ^ 4 / 12)) (Set.Icc 0 1) :=
    (continuousOn_binEntI.mono (show Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1) 1 from fun x hx => ⟨by linarith [hx.1], hx.2⟩)).sub
      ((((continuous_pow 2).div_const 2).add ((continuous_pow 4).div_const 12)).continuousOn)
  have hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => binEntI u - (u ^ 2 / 2 + u ^ 4 / 12))
        ((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) - (x + x ^ 3 / 3)) x := by
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hpoly : HasDerivAt (fun u : ℝ => u ^ 2 / 2 + u ^ 4 / 12) (x + x ^ 3 / 3) x := by
      have ha := (hasDerivAt_pow 2 x).div_const 2
      have hb := (hasDerivAt_pow 4 x).div_const 12
      convert ha.fun_add hb using 1; ring
    exact (hasDerivAt_binEntI habs).fun_sub hpoly
  have hderiv_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) - (x + x ^ 3 / 3) := by
    intro x hx
    have hmono2 : MonotoneOn (fun u => (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) - (u + u ^ 3 / 3))
        (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · intro u hu
        have habs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hx.2⟩
        have hpoly : HasDerivAt (fun v : ℝ => v + v ^ 3 / 3) (1 + u ^ 2) u := by
          convert (hasDerivAt_id' u).fun_add ((hasDerivAt_pow 3 u).div_const 3) using 1; ring
        exact ((hasDerivAt_atanh habs).fun_sub hpoly).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have habs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], lt_trans hu.2 hx.2⟩
        have hpoly : HasDerivAt (fun v : ℝ => v + v ^ 3 / 3) (1 + u ^ 2) u := by
          convert (hasDerivAt_id' u).fun_add ((hasDerivAt_pow 3 u).div_const 3) using 1; ring
        exact ((hasDerivAt_atanh habs).fun_sub hpoly).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have habs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], lt_trans hu.2 hx.2⟩
        have hpoly : HasDerivAt (fun v : ℝ => v + v ^ 3 / 3) (1 + u ^ 2) u := by
          convert (hasDerivAt_id' u).fun_add ((hasDerivAt_pow 3 u).div_const 3) using 1; ring
        rw [((hasDerivAt_atanh habs).fun_sub hpoly).deriv]
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hx.2]
        rw [sub_nonneg, le_div_iff₀ hden]
        have : (1 + u ^ 2) * (1 - u ^ 2) = 1 - u ^ 4 := by ring
        nlinarith [sq_nonneg (u ^ 2)]
    have h0 := hmono2 (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1.le
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div] at h0
    linarith
  have hmono : MonotoneOn (fun x => binEntI x - (x ^ 2 / 2 + x ^ 4 / 12)) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun x hx => by rw [interior_Icc] at hx; exact (hd1 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; rw [(hd1 x hx).deriv]; exact hderiv_nonneg x hx)
  have h0 := hmono (Set.left_mem_Icc.mpr (by norm_num)) ht ht.1
  simp [binEntI_zero] at h0; linarith

lemma binEntI_ge_half_sq {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) : s ^ 2 / 2 ≤ binEntI s := by
  have := binEntI_ge_quad_quartic hs
  have h4 : 0 ≤ s ^ 4 / 12 := by positivity
  linarith

lemma binEntI_le_half_sq_add_fourth {s : ℝ} (hs : |s| ≤ 1 / 2) :
    binEntI s ≤ s ^ 2 / 2 + s ^ 4 / 3 := by
  suffices hpos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), binEntI t ≤ t ^ 2 / 2 + t ^ 4 / 3 by
    rcases le_or_gt 0 s with h | h
    · exact hpos s ⟨h, (abs_le.mp hs).2⟩
    · have := hpos (-s) ⟨by linarith, by linarith [(abs_le.mp hs).1]⟩
      rw [binEntI_neg] at this; convert this using 1; ring
  intro t ht
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u => u ^ 2 / 2 + u ^ 4 / 3 - binEntI u)
        ((x + 4 * x ^ 3 / 3) - (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) x := by
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpoly : HasDerivAt (fun u : ℝ => u ^ 2 / 2 + u ^ 4 / 3) (x + 4 * x ^ 3 / 3) x := by
      have ha := (hasDerivAt_pow 2 x).div_const 2
      have hb := (hasDerivAt_pow 4 x).div_const 3
      convert ha.add hb using 1; ring
    exact hpoly.sub (hasDerivAt_binEntI habs)
  have hderiv_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ (x + 4 * x ^ 3 / 3) - (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := by
    intro x hx
    have hmono2 : MonotoneOn (fun u => (u + 4 * u ^ 3 / 3) - (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)))
        (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · intro u hu
        have habs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hpoly : HasDerivAt (fun v : ℝ => v + 4 * v ^ 3 / 3) (1 + 4 * u ^ 2) u := by
          convert (hasDerivAt_id' u).fun_add (((hasDerivAt_pow 3 u).const_mul 4).div_const 3) using 1; ring
        exact (hpoly.fun_sub (hasDerivAt_atanh habs)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have habs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hpoly : HasDerivAt (fun v : ℝ => v + 4 * v ^ 3 / 3) (1 + 4 * u ^ 2) u := by
          convert (hasDerivAt_id' u).fun_add (((hasDerivAt_pow 3 u).const_mul 4).div_const 3) using 1; ring
        exact (hpoly.fun_sub (hasDerivAt_atanh habs)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have habs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hpoly : HasDerivAt (fun v : ℝ => v + 4 * v ^ 3 / 3) (1 + 4 * u ^ 2) u := by
          convert (hasDerivAt_id' u).fun_add (((hasDerivAt_pow 3 u).const_mul 4).div_const 3) using 1; ring
        rw [(hpoly.fun_sub (hasDerivAt_atanh habs)).deriv]
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        rw [sub_nonneg, div_le_iff₀ hden]
        have h : (1 + 4 * u ^ 2) * (1 - u ^ 2) - 1 = u ^ 2 * (3 - 4 * u ^ 2) := by ring
        have hu4 : 4 * u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        nlinarith [sq_nonneg u, h, hu4]
    have h0 := hmono2 (Set.left_mem_Icc.mpr (by norm_num)) hx hx.1
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div] at h0
    linarith
  have hmono : MonotoneOn (fun u => u ^ 2 / 2 + u ^ 4 / 3 - binEntI u) (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd1 x (interior_subset hx)).deriv]; exact hderiv_nonneg x (interior_subset hx))
  have h0 := hmono (Set.left_mem_Icc.mpr (by norm_num)) ht ht.1
  simp [binEntI_zero] at h0; linarith

/-- Helper: `1/2 * log((1 + tanh u) / (1 - tanh u)) = u`. -/
lemma atanh_tanh (u : ℝ) : (1 / 2 : ℝ) * Real.log ((1 + Real.tanh u) / (1 - Real.tanh u)) = u := by
  have h1p : 1 + Real.tanh u = Real.exp u / Real.cosh u := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [(Real.cosh_pos u).ne']; ring
  have h1m : 1 - Real.tanh u = Real.exp (-u) / Real.cosh u := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [(Real.cosh_pos u).ne']; ring
  have hratio : (1 + Real.tanh u) / (1 - Real.tanh u) = Real.exp (2 * u) := by
    rw [h1p, h1m, div_div_div_cancel_right₀ (Real.cosh_pos u).ne', ← Real.exp_sub]
    congr 1; ring
  rw [hratio, Real.log_exp]; ring

lemma abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_lt_one (Real.cosh_pos u)]
  have hcs := Real.cosh_sq_sub_sinh_sq u
  have hsq : |Real.sinh u| ^ 2 < (Real.cosh u) ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (Real.sinh u), Real.cosh_pos u]

/-- Exact Legendre-Fenchel duality: `log cosh u = max_{s ∈ [-1, 1]} (s u - I(s))`,
    uniquely attained at `s = tanh u`. -/
lemma legendre_log_cosh (u : ℝ) :
    (∀ s ∈ Set.Icc (-1 : ℝ) 1, s * u - binEntI s ≤ Real.log (Real.cosh u)) ∧
    Real.tanh u ∈ Set.Ioo (-1 : ℝ) 1 ∧
    Real.tanh u * u - binEntI (Real.tanh u) = Real.log (Real.cosh u) := by
  have ht_mem : Real.tanh u ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (abs_tanh_lt_one u)
  have heq_val : Real.tanh u * u - binEntI (Real.tanh u) = Real.log (Real.cosh u) := by
    unfold binEntI
    have h1p : 1 + Real.tanh u = Real.exp u / Real.cosh u := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp [(Real.cosh_pos u).ne']; ring
    have h1m : 1 - Real.tanh u = Real.exp (-u) / Real.cosh u := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp [(Real.cosh_pos u).ne']; ring
    rw [h1p, h1m, Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne',
      Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
    have hsum : Real.exp u / Real.cosh u + Real.exp (-u) / Real.cosh u = 2 := by
      rw [← add_div, Real.cosh_eq]; field_simp [(Real.cosh_pos u).ne']
    have hdiff : Real.exp u / Real.cosh u - Real.exp (-u) / Real.cosh u = 2 * Real.tanh u := by
      rw [← sub_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]; field_simp [(Real.cosh_pos u).ne']
    have hmul : (Real.exp u / Real.cosh u) / 2 * (u - Real.log (Real.cosh u)) +
        (Real.exp (-u) / Real.cosh u) / 2 * (-u - Real.log (Real.cosh u)) =
        (Real.exp u / Real.cosh u - Real.exp (-u) / Real.cosh u) / 2 * u -
        (Real.exp u / Real.cosh u + Real.exp (-u) / Real.cosh u) / 2 * Real.log (Real.cosh u) := by ring
    rw [hmul, hsum, hdiff]; ring
  have hle : ∀ s ∈ Set.Icc (-1 : ℝ) 1, s * u - binEntI s ≤ Real.log (Real.cosh u) := by
    intro s hs
    rw [← heq_val]
    -- `g(t) = t * u - binEntI t` has `g'(t) = u - atanh t`, positive on `(-1, tanh u)` and negative on `(tanh u, 1)`
    have hg_cont : ContinuousOn (fun t => t * u - binEntI t) (Set.Icc (-1) 1) :=
      (continuous_id.mul continuous_const).continuousOn.sub continuousOn_binEntI
    have hgd : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun x => x * u - binEntI x) (u - (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))) t :=
      fun t ht => by
        simpa using ((hasDerivAt_id' t).mul_const u).fun_sub (hasDerivAt_binEntI (abs_lt.mpr ht))
    have hatanh_mono : StrictMonoOn (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))) (Set.Ioo (-1) 1) :=
      strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
        (fun t ht => (hasDerivAt_atanh (abs_lt.mpr ht)).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht; rw [(hasDerivAt_atanh (abs_lt.mpr ht)).deriv]
          have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          positivity)
    rcases le_or_gt s (Real.tanh u) with hle_t | hgt_t
    · have hmono : MonotoneOn (fun t => t * u - binEntI t) (Set.Icc (-1) (Real.tanh u)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (-1) (Real.tanh u))
          (hg_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 ht_mem.2.le⟩))
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hgd t ⟨ht.1, lt_trans ht.2 ht_mem.2⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hgd t ⟨ht.1, lt_trans ht.2 ht_mem.2⟩).deriv]
            have hlt : (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)) <
                (1 / 2 : ℝ) * Real.log ((1 + Real.tanh u) / (1 - Real.tanh u)) :=
              hatanh_mono ⟨ht.1, lt_trans ht.2 ht_mem.2⟩ ht_mem ht.2
            rw [atanh_tanh] at hlt; linarith)
      exact hmono ⟨hs.1, hle_t⟩ ⟨ht_mem.1.le, le_rfl⟩ hle_t
    · have hanti : AntitoneOn (fun t => t * u - binEntI t) (Set.Icc (Real.tanh u) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (Real.tanh u) 1)
          (hg_cont.mono (fun t ht => ⟨le_trans ht_mem.1.le ht.1, ht.2⟩))
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hgd t ⟨lt_trans ht_mem.1 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hgd t ⟨lt_trans ht_mem.1 ht.1, ht.2⟩).deriv]
            have hlt : (1 / 2 : ℝ) * Real.log ((1 + Real.tanh u) / (1 - Real.tanh u)) <
                (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)) :=
              hatanh_mono ht_mem ⟨lt_trans ht_mem.1 ht.1, ht.2⟩ ht.1
            rw [atanh_tanh] at hlt; linarith)
      exact hanti ⟨le_rfl, ht_mem.2.le⟩ ⟨hgt_t.le, hs.2⟩ hgt_t.le
  exact ⟨hle, ht_mem, heq_val⟩

/-! ### 2. Balanced Odd LTFs, `V(c)`, and `V_K(c)` -/

/-- Odd sign function: `f(-x) = -f(x)`. -/
def IsOddSign {n : ℕ} (f : BoolCube n → ℝ) : Prop :=
  ∀ x : BoolCube n, f (fun i => !x i) = -f x

/-- Balanced odd linear threshold function with strict separation at every cube point. -/
def IsBalancedOddLTF {n : ℕ} (f : BoolCube n → ℝ) : Prop :=
  IsBalancedSign f ∧ IsOddSign f ∧
    ∃ w : Fin n → ℝ, ∀ x : BoolCube n, 0 < f x * (∑ i, w i * bitSign (x i))

/-- Limiting log-objective `V(c) := sup_{n ≥ 1, f balanced} ∑_i log cosh(c a_i)`. -/
noncomputable def V (c : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ),
    IsBalancedSign f ∧ v = ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))}

/-- Compact `K`-coordinate reduced objective `V_K(c)`. -/
noncomputable def VK (K : ℕ) (c : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (s : Fin K → ℝ) (σ : ℝ),
    (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ σ ∧ (∑ i : Fin K, s i ^ 2) + σ ^ 2 ≤ 4 * c ^ 2 ∧
    v = c * expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, s i * bitSign (x i)) σ) -
      (∑ i : Fin K, binEntI (s i)) - σ ^ 2 / 2}

/-- For any `s : Fin n → ℝ` (`n ≥ 1`), there exists a balanced odd LTF `f` attaining
    `E[f(X) ∑ s_i X_i] = E|∑ s_i X_i|`. -/
lemma exists_balancedOddLTF_attaining {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) :
    ∃ f : BoolCube n → ℝ, IsBalancedOddLTF f ∧
      expect (fun x => f x * ∑ i, s i * bitSign (x i)) =
      expect (fun x => |∑ i, s i * bitSign (x i)|) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let L : BoolCube n → ℝ := fun x => ∑ i, s i * bitSign (x i)
  let f : BoolCube n → ℝ := fun x =>
    if 0 < L x then 1 else if L x < 0 then -1 else bitSign (x i₀)
  have hL_odd : ∀ x, L (fun i => !x i) = -L x := fun x => by
    dsimp [L]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp [bitSign]
  have hodd : IsOddSign f := by
    intro x; dsimp [f]; rw [hL_odd x]
    by_cases h1 : 0 < L x
    · rw [if_neg (by linarith), if_pos (by linarith), if_pos h1]
    · by_cases h2 : L x < 0
      · rw [if_pos (by linarith), if_neg h1, if_pos h2]; ring
      · have h0 : L x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        rw [h0, neg_zero, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
        cases x i₀ <;> simp [bitSign]
  have hpm : ∀ x, f x = -1 ∨ f x = 1 := by
    intro x; dsimp [f]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · cases x i₀ <;> simp [bitSign]
  have hbal : expect f = 0 := by
    have hneg : expect (fun x => f (fun i => !x i)) = expect f := by
      unfold expect; congr 1
      let e : BoolCube n ≃ BoolCube n :=
        { toFun := fun x i => !x i
          invFun := fun x i => !x i
          left_inv := fun x => by ext i; simp
          right_inv := fun x => by ext i; simp }
      exact Equiv.sum_comp e f
    have h2 : expect (fun x => f (fun i => !x i)) = -expect f := by
      rw [show (fun x => f (fun i => !x i)) = fun x => -f x from funext hodd, expect_neg]
    linarith
  obtain ⟨ε, hε, hmargin⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ x : BoolCube n, L x ≠ 0 → ε < |L x| := by
    let margins : Finset ℝ := (Finset.univ.filter fun x => L x ≠ 0).image fun x => |L x|
    have hmem (x : BoolCube n) (hx : L x ≠ 0) : |L x| ∈ margins :=
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    by_cases h : margins.Nonempty
    · have hmin : 0 < margins.min' h := by
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (margins.min'_mem h)
        rw [← heq]
        exact abs_pos.mpr (Finset.mem_filter.mp hx).2
      refine ⟨margins.min' h / 2, by linarith, fun x hx => ?_⟩
      exact (show margins.min' h / 2 < margins.min' h by linarith).trans_le
        (margins.min'_le _ (hmem x hx))
    · exact ⟨1, zero_lt_one, fun x hx => (h ⟨|L x|, hmem x hx⟩).elim⟩
  let w : Fin n → ℝ := fun i => s i + if i = i₀ then ε else 0
  have hltf : IsBalancedOddLTF f := by
    refine ⟨⟨hpm, hbal⟩, hodd, w, fun x => ?_⟩
    have hsum : (∑ i, w i * bitSign (x i)) = L x + ε * bitSign (x i₀) := by
      simp [w, L, add_mul, Finset.sum_add_distrib, ite_mul]
    have hpert : |ε * bitSign (x i₀)| = ε := by
      rw [abs_mul, abs_of_pos hε, abs_bitSign, mul_one]
    rw [hsum]
    by_cases hp : 0 < L x
    · have hsmall := hmargin x hp.ne'
      have hle := neg_abs_le (ε * bitSign (x i₀))
      rw [abs_of_pos hp] at hsmall
      rw [hpert] at hle
      simp only [f, if_pos hp, one_mul]
      linarith
    · by_cases hn' : L x < 0
      · have hsmall := hmargin x hn'.ne
        have hle := le_abs_self (ε * bitSign (x i₀))
        rw [abs_of_neg hn'] at hsmall
        rw [hpert] at hle
        simp only [f, if_neg hp, if_pos hn', neg_mul, one_mul]
        linarith
      · have hzero : L x = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn')
        simp only [f, hzero, lt_irrefl, if_false, zero_add]
        rwa [mul_left_comm, bitSign_mul_self, mul_one]
  refine ⟨f, hltf, ?_⟩
  congr 1; ext x; dsimp [f]
  by_cases h1 : 0 < L x
  · rw [if_pos h1, one_mul, abs_of_pos h1]
  · by_cases h2 : L x < 0
    · rw [if_neg h1, if_pos h2, abs_of_neg h2]; ring
    · have h0 : L x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      change (if 0 < L x then 1 else if L x < 0 then -1 else bitSign (x i₀)) * L x = |L x|
      rw [h0, mul_zero, abs_zero]

/-- Degree-1 coefficient of the 1-coordinate dictator `dictatorSign (0 : Fin 1) true` is `1`. -/
lemma deg1Coeff_dictatorSign_zero : deg1Coeff (dictatorSign (0 : Fin 1) true) 0 = 1 := by
  unfold deg1Coeff fourierCoeff dictatorSign chi
  have hfn : (fun x : BoolCube 1 => bitSign true * bitSign (x 0) *
      ∏ i ∈ ({0} : Finset (Fin 1)), bitSign (x i)) = fun _ => (1 : ℝ) := by
    ext x; simp only [Finset.prod_singleton]; rw [show bitSign true = 1 from rfl, one_mul, ← sq]; exact bitSign_sq (x 0)
  rw [hfn, expect_const]

/-- Elementary bound `∑ log cosh(c a_i) ≤ c^2 / 2` for any balanced sign function. -/
lemma sum_log_cosh_le_half_sq {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f) (c : ℝ) :
    ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤ c ^ 2 / 2 := by
  have hpt : ∀ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤ (c * deg1Coeff f i) ^ 2 / 2 := fun i => by
    have hcosh : Real.cosh (c * deg1Coeff f i) ≤ Real.exp ((c * deg1Coeff f i) ^ 2 / 2) := by
      suffices hge : ∀ u ≥ 0, Real.log (Real.cosh u) ≤ u ^ 2 / 2 by
        rcases le_or_gt 0 (c * deg1Coeff f i) with h | h
        · exact (Real.log_le_iff_le_exp (Real.cosh_pos _)).mp (hge _ h)
        · have := hge (-(c * deg1Coeff f i)) (by linarith)
          rw [Real.cosh_neg, neg_sq] at this
          exact (Real.log_le_iff_le_exp (Real.cosh_pos _)).mp this
      intro u hu
      have hd : ∀ t : ℝ, HasDerivAt (fun x => x ^ 2 / 2 - Real.log (Real.cosh x))
          (t - Real.tanh t) t := fun t => by
        have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hb : HasDerivAt (fun x : ℝ => Real.log (Real.cosh x)) (Real.tanh t) t := by
          convert (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne' using 1
          rw [Real.tanh_eq_sinh_div_cosh]
        exact ha.sub hb
      have htanh_le : ∀ t ≥ 0, Real.tanh t ≤ t := by
        intro t ht
        have hd2 : ∀ x : ℝ, HasDerivAt (fun y => y - Real.tanh y) (1 - 1 / Real.cosh x ^ 2) x := fun x => by
          have hth : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
            have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
            have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
            rw [heq] at h; convert h using 1
            have hcs := Real.cosh_sq_sub_sinh_sq x; rw [sq, sq] at hcs
            field_simp [(Real.cosh_pos x).ne']; linarith
          exact (hasDerivAt_id x).sub hth
        have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hd2 x).continuousAt.continuousWithinAt)
          (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
          (fun x _ => by
            rw [(hd2 x).deriv]
            have hc1 : 1 ≤ Real.cosh x := by
              have := Real.cosh_sq_sub_sinh_sq x
              nlinarith [sq_nonneg (Real.sinh x), Real.cosh_pos x]
            rw [sub_nonneg, div_le_one (sq_pos_of_pos (Real.cosh_pos x))]
            nlinarith)
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
        simp at h0; linarith
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Ici] at hx; rw [(hd x).deriv]; linarith [htanh_le x hx.le])
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      simp at h0; linarith
    exact (Real.log_le_iff_le_exp (Real.cosh_pos _)).mpr hcosh
  calc ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))
      ≤ ∑ i : Fin n, (c * deg1Coeff f i) ^ 2 / 2 := Finset.sum_le_sum fun i _ => hpt i
    _ = (c ^ 2 / 2) * W1 f := by
        unfold W1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ (c ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left (W1_le_one hf) (by positivity)
    _ = c ^ 2 / 2 := mul_one _

/-- Nonnegativity of `∑ log cosh(c a_i)`. -/
lemma sum_log_cosh_nonneg {n : ℕ} (f : BoolCube n → ℝ) (c : ℝ) :
    0 ≤ ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) :=
  Finset.sum_nonneg fun i _ => Real.log_nonneg (by
    have := Real.cosh_sq_sub_sinh_sq (c * deg1Coeff f i)
    nlinarith [sq_nonneg (Real.sinh (c * deg1Coeff f i)), Real.cosh_pos (c * deg1Coeff f i)])

set_option maxHeartbeats 400000 in
/-- **Proposition 1 (`prop:variational`)**: Variational reduction and finite-dimensional
    compact approximation `V_K(c)` with `0 ≤ V(c) - V_K(c) ≤ 3 c^2 / (K + 1)^{1/4}`. -/
theorem prop_variational {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun q : ℝ => Real.log (Uq c q)) Filter.atTop (nhds (V c)) ∧
    V c = sSup {v : ℝ | ∃ (n : ℕ) (_ : 0 < n) (s : Fin n → ℝ),
      (∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) ∧
      v = c * expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) -
        ∑ i : Fin n, binEntI (s i)} ∧
    V c = sSup {v : ℝ | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ),
      IsBalancedOddLTF f ∧ v = ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))} ∧
    (∀ K : ℕ, 1 ≤ K →
      (∃ (s : Fin K → ℝ) (σ : ℝ),
        (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ σ ∧ (∑ i : Fin K, s i ^ 2) + σ ^ 2 ≤ 4 * c ^ 2 ∧
        VK K c = c * expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, s i * bitSign (x i)) σ) -
          (∑ i : Fin K, binEntI (s i)) - σ ^ 2 / 2) ∧
      0 ≤ V c - VK K c ∧ V c - VK K c ≤ 3 * c ^ 2 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 4)) := by
  -- Sets for the three suprema
  let SF : Set ℝ := {v | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ),
    IsBalancedSign f ∧ v = ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))}
  let SLTF : Set ℝ := {v | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ),
    IsBalancedOddLTF f ∧ v = ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))}
  let SD : Set ℝ := {v | ∃ (n : ℕ) (_ : 0 < n) (s : Fin n → ℝ),
    (∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) ∧
    v = c * expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) -
      ∑ i : Fin n, binEntI (s i)}
  have hSF_ne : SF.Nonempty := ⟨Real.log (Real.cosh c), 1, Nat.one_pos, dictatorSign (0 : Fin 1) true,
    isBalancedSign_dictatorSign (0 : Fin 1) true, by
      simp [Fin.sum_univ_one, deg1Coeff_dictatorSign_zero]⟩
  have hSF_bdd : BddAbove SF := ⟨c ^ 2 / 2, by
    rintro v ⟨n, _, f, hf, rfl⟩; exact sum_log_cosh_le_half_sq hf c⟩
  have hSLTF_ne : SLTF.Nonempty := by
    obtain ⟨f, hltf, _⟩ := exists_balancedOddLTF_attaining Nat.one_pos (fun _ : Fin 1 => (1 : ℝ))
    exact ⟨_, 1, Nat.one_pos, f, hltf, rfl⟩
  have hSLTF_sub : SLTF ⊆ SF := by
    rintro v ⟨n, hn, f, hltf, rfl⟩; exact ⟨n, hn, f, hltf.1, rfl⟩
  have hSLTF_bdd : BddAbove SLTF := hSF_bdd.mono hSLTF_sub
  have hSD_ne : SD.Nonempty := ⟨0, 1, Nat.one_pos, fun _ => 0,
    fun _ => ⟨by norm_num, by norm_num⟩, by simp [binEntI_zero, expect_const]⟩
  have hSD_bdd : BddAbove SD := ⟨c ^ 2 / 2, by
    rintro v ⟨n, _, s, hs, rfl⟩
    have hE : expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) ≤ Real.sqrt (∑ i, s i ^ 2) := by
      have hcs := abs_expect_mul_le_lpNorm_two (fun _ : BoolCube n => (1 : ℝ))
        (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|)
      have h1 : lpNorm 2 (fun _ : BoolCube n => (1 : ℝ)) = 1 := by
        rw [lpNorm_two_eq_sqrt]; simp [expect_const]
      have h2 : lpNorm 2 (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) = Real.sqrt (∑ i, s i ^ 2) := by
        rw [lpNorm_two_eq_sqrt]; congr 1
        simp_rw [sq_abs]
        -- `E[(∑ s_i X_i)^2] = ∑ s_i^2` by orthogonality of degree-1 characters
        have hsq : ∀ x : BoolCube n, (∑ i, s i * bitSign (x i)) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, (s i * s j) * (bitSign (x i) * bitSign (x j)) := fun x => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        simp_rw [hsq]
        rw [expect_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [expect_sum]
        have hdiag : ∀ j : Fin n, expect (fun x : BoolCube n => (s i * s j) * (bitSign (x i) * bitSign (x j))) =
            if j = i then s i ^ 2 else 0 := fun j => by
          rw [expect_mul_left]
          by_cases hji : j = i
          · subst hji
            rw [show (fun x : BoolCube n => bitSign (x j) * bitSign (x j)) = fun _ => 1 from
              funext fun x => by rw [← sq]; exact bitSign_sq (x j), expect_const, if_pos rfl]; ring
          · rw [if_neg hji]
            have hchi : (fun x : BoolCube n => bitSign (x i) * bitSign (x j)) =
                chi ({i, j} : Finset (Fin n)) := by
              ext x; unfold chi; rw [Finset.prod_pair (Ne.symm hji)]
            rw [hchi, expect_chi, if_neg (by simp), mul_zero]
        simp_rw [hdiag]; simp
      rw [h1, h2, one_mul] at hcs
      have hnonneg : 0 ≤ expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) :=
        expect_nonneg (fun _ => abs_nonneg _)
      simpa [abs_of_nonneg hnonneg] using hcs
    have hI : (∑ i : Fin n, s i ^ 2) / 2 ≤ ∑ i : Fin n, binEntI (s i) := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => binEntI_ge_half_sq (hs i)
    set r := Real.sqrt (∑ i : Fin n, s i ^ 2)
    have hr2 : r ^ 2 = ∑ i : Fin n, s i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (r - c)]⟩
  -- Part A: `sSup SF = sSup SD = sSup SLTF`
  have hSF_le_SD : sSup SF ≤ sSup SD := by
    refine csSup_le hSF_ne ?_
    rintro v ⟨n, hn, f, hf, rfl⟩
    let s : Fin n → ℝ := fun i => Real.tanh (c * deg1Coeff f i)
    have hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1 := fun i =>
      ⟨(legendre_log_cosh (c * deg1Coeff f i)).2.1.1.le, (legendre_log_cosh (c * deg1Coeff f i)).2.1.2.le⟩
    have hval : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
        c * expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) - ∑ i, binEntI (s i) := by
      have hsum_eq : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) =
          c * expect (fun x : BoolCube n => f x * ∑ i, s i * bitSign (x i)) - ∑ i, binEntI (s i) := by
        have hleg : ∀ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) =
            s i * (c * deg1Coeff f i) - binEntI (s i) :=
          fun i => (legendre_log_cosh (c * deg1Coeff f i)).2.2.symm
        simp_rw [hleg, Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [expect_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrew : (fun x : BoolCube n => f x * (s i * bitSign (x i))) =
            fun x => s i * (f x * bitSign (x i)) := by ext x; ring
        rw [hrew, expect_mul_left]
        unfold deg1Coeff fourierCoeff chi
        simp only [Finset.prod_singleton]; ring
      rw [hsum_eq]
      have hle_abs : expect (fun x : BoolCube n => f x * ∑ i, s i * bitSign (x i)) ≤
          expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) :=
        expect_mono fun x => by
          rcases hf.1 x with hm1 | h1
          · rw [hm1]; linarith [neg_le_abs (∑ i, s i * bitSign (x i))]
          · rw [h1, one_mul]; exact le_abs_self _
      linarith [mul_le_mul_of_nonneg_left hle_abs hc.le]
    exact le_trans hval (le_csSup hSD_bdd ⟨n, hn, s, hs, rfl⟩)
  have hSD_le_SLTF : sSup SD ≤ sSup SLTF := by
    refine csSup_le hSD_ne ?_
    rintro v ⟨n, hn, s, hs, rfl⟩
    obtain ⟨f, hltf, hatt⟩ := exists_balancedOddLTF_attaining hn s
    have hle : c * expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) - ∑ i, binEntI (s i) ≤
        ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) := by
      rw [← hatt]
      have hrew : c * expect (fun x : BoolCube n => f x * ∑ i, s i * bitSign (x i)) - ∑ i, binEntI (s i) =
          ∑ i : Fin n, (s i * (c * deg1Coeff f i) - binEntI (s i)) := by
        rw [Finset.sum_sub_distrib]; congr 1
        simp_rw [Finset.mul_sum]
        rw [expect_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (fun x : BoolCube n => f x * (s i * bitSign (x i))) =
            fun x => s i * (f x * bitSign (x i)) := by ext x; ring
        rw [h1, expect_mul_left]; unfold deg1Coeff fourierCoeff chi
        simp only [Finset.prod_singleton]; ring
      rw [hrew]
      exact Finset.sum_le_sum fun i _ => (legendre_log_cosh (c * deg1Coeff f i)).1 (s i) (hs i)
    exact le_trans hle (le_csSup hSLTF_bdd ⟨n, hn, f, hltf, rfl⟩)
  have hSLTF_le_SF : sSup SLTF ≤ sSup SF := csSup_le_csSup hSF_bdd hSLTF_ne hSLTF_sub
  have hV_eq_SD : V c = sSup SD := le_antisymm hSF_le_SD (le_trans hSD_le_SLTF hSLTF_le_SF)
  have hV_eq_SLTF : V c = sSup SLTF := le_antisymm (le_trans hSF_le_SD hSD_le_SLTF) hSLTF_le_SF
  -- Part B: `lim_{q → ∞} log U_q(c) = V(c)` from Theorem 1 (`thm_expansion`)
  have htend_log_Uq : Filter.Tendsto (fun q : ℝ => Real.log (Uq c q)) Filter.atTop (nhds (V c)) := by
    obtain ⟨C, hC_pos, hExp⟩ := thm_expansion c hc
    let M4 := expMomentBound 4 c
    have hM4_pos : 0 < M4 := expMomentBound_pos (by norm_num) hc.le
    have hK_approx : ∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
        ∀ q ≥ max 2 (2 * c),
          |Zq f c q - Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)))| ≤ (C + M4) / q := by
      intro n hn f hf q hq
      have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
      have hq_pos : 0 < q := by linarith
      have hexp_f := hExp n hn f hf c q hc le_rfl hq
      have hprod_eq : expect (fun x => Real.cosh (linPart f c x)) =
          Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) := by
        rw [hexp_f.2, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
      rw [hprod_eq] at hexp_f
      have hL2 : |expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x))| ≤ 2 * M4 := by
        have hpt : ∀ x, |(linPart f c x) ^ 2 * Real.cosh (linPart f c x)| ≤
            2 * Real.exp (4 * |linPart f c x|) := fun x => by
          set u := linPart f c x
          rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (Real.cosh_pos u)]
          have hcosh : Real.cosh u ≤ Real.exp |u| := by
            rw [Real.cosh_eq]
            linarith [Real.exp_le_exp.mpr (le_abs_self u), Real.exp_le_exp.mpr (neg_le_abs u)]
          have hu2 : u ^ 2 ≤ 2 * Real.exp |u| := by
            have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 2
            norm_num [Nat.factorial] at h; linarith
          have hexp2 : Real.exp (2 * |u|) ≤ Real.exp (4 * |u|) :=
            Real.exp_le_exp.mpr (by linarith [abs_nonneg u])
          calc u ^ 2 * Real.cosh u ≤ (2 * Real.exp |u|) * Real.exp |u| :=
                mul_le_mul hu2 hcosh (Real.cosh_pos u).le (by positivity)
            _ = 2 * Real.exp (2 * |u|) := by
                rw [show 2 * |u| = |u| + |u| by ring, Real.exp_add]; ring
            _ ≤ 2 * Real.exp (4 * |u|) := by linarith
        calc |expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x))|
            ≤ expect (fun x => |(linPart f c x) ^ 2 * Real.cosh (linPart f c x)|) := abs_expect_le _
          _ ≤ expect (fun x => 2 * Real.exp (4 * |linPart f c x|)) := expect_mono hpt
          _ = 2 * expect (fun x => Real.exp (4 * |linPart f c x|)) := expect_mul_left _ _
          _ ≤ 2 * M4 := mul_le_mul_of_nonneg_left
              (expect_exp_abs_le (by norm_num) hc.le le_rfl (fun p hp => lpNorm_L_le hf hc.le hp))
              (by norm_num)
      have hCq : C / q ^ 2 ≤ C / q := div_le_div_of_nonneg_left hC_pos.le hq_pos (by nlinarith)
      have hterm : 1 / (2 * q) * |expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x))| ≤ M4 / q := by
        calc 1 / (2 * q) * |expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x))|
            ≤ 1 / (2 * q) * (2 * M4) := mul_le_mul_of_nonneg_left hL2 (by positivity)
          _ = M4 / q := by ring
      have htri := abs_add_le
        (Zq f c q - (Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) -
          1 / (2 * q) * expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x))))
        (-(1 / (2 * q) * expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x))))
      have hident : Zq f c q - Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) =
          (Zq f c q - (Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) -
            1 / (2 * q) * expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x)))) +
          (-(1 / (2 * q) * expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x)))) := by ring
      rw [hident]
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * q))] at htri
      have hsum : C / q + M4 / q = (C + M4) / q := by ring
      linarith [hexp_f.1]
    -- Show `Uq c q → exp (V c)`
    have hUq_tend : Filter.Tendsto (fun q : ℝ => Uq c q) Filter.atTop (nhds (Real.exp (V c))) := by
      have hdiff : ∀ q ≥ max 2 (2 * c), |Uq c q - Real.exp (V c)| ≤ (C + M4) / q := by
        intro q hq
        let SZ : Set ℝ := {v | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f ∧ v = Zq f c q}
        have hSZ_ne : SZ.Nonempty := ⟨Zq (dictatorSign (0 : Fin 1) true) c q, 1, Nat.one_pos,
          dictatorSign (0 : Fin 1) true, isBalancedSign_dictatorSign (0 : Fin 1) true, rfl⟩
        have hSZ_bdd : BddAbove SZ := ⟨Real.exp (V c) + (C + M4) / q, by
          rintro v ⟨n, hn, f, hf, rfl⟩
          have h1 := (abs_le.mp (hK_approx n hn f hf q hq)).2
          have h2 : Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) ≤ Real.exp (V c) :=
            Real.exp_le_exp.mpr (le_csSup hSF_bdd ⟨n, hn, f, hf, rfl⟩)
          linarith⟩
        rw [abs_le]; constructor
        · -- `exp (V c) - (C + M4)/q ≤ Uq c q`
          have hle : Real.exp (V c) ≤ Uq c q + (C + M4) / q := by
            have hle_V : V c ≤ Real.log (Uq c q + (C + M4) / q) := by
              -- First note `Uq c q + (C + M4)/q ≥ exp 0 = 1 > 0`
              have hUq_ge : Real.exp (Real.log (Real.cosh c)) - (C + M4) / q ≤ Uq c q := by
                have h1 := (abs_le.mp (hK_approx 1 Nat.one_pos (dictatorSign (0 : Fin 1) true)
                  (isBalancedSign_dictatorSign (0 : Fin 1) true) q hq)).1
                have hmem : Zq (dictatorSign (0 : Fin 1) true) c q ≤ Uq c q :=
                  le_csSup hSZ_bdd ⟨1, Nat.one_pos, dictatorSign (0 : Fin 1) true,
                    isBalancedSign_dictatorSign (0 : Fin 1) true, rfl⟩
                have hsum : ∑ i : Fin 1, Real.log (Real.cosh (c * deg1Coeff (dictatorSign (0 : Fin 1) true) i)) =
                    Real.log (Real.cosh c) := by simp [Fin.sum_univ_one, deg1Coeff_dictatorSign_zero]
                rw [hsum] at h1; linarith
              have hpos : 0 < Uq c q + (C + M4) / q := by
                have : 0 < Real.exp (Real.log (Real.cosh c)) := Real.exp_pos _
                linarith
              refine csSup_le hSF_ne ?_
              rintro v ⟨n, hn, f, hf, rfl⟩
              rw [Real.le_log_iff_exp_le hpos]
              have h1 := (abs_le.mp (hK_approx n hn f hf q hq)).1
              have hmem : Zq f c q ≤ Uq c q := le_csSup hSZ_bdd ⟨n, hn, f, hf, rfl⟩
              linarith
            have hUq_pos : 0 < Uq c q + (C + M4) / q := by
              have h1 := (abs_le.mp (hK_approx 1 Nat.one_pos (dictatorSign (0 : Fin 1) true)
                (isBalancedSign_dictatorSign (0 : Fin 1) true) q hq)).1
              have hmem : Zq (dictatorSign (0 : Fin 1) true) c q ≤ Uq c q :=
                le_csSup hSZ_bdd ⟨1, Nat.one_pos, dictatorSign (0 : Fin 1) true,
                  isBalancedSign_dictatorSign (0 : Fin 1) true, rfl⟩
              have : 0 < Real.exp (∑ i : Fin 1, Real.log (Real.cosh (c * deg1Coeff (dictatorSign (0 : Fin 1) true) i))) :=
                Real.exp_pos _
              linarith
            exact (Real.le_log_iff_exp_le hUq_pos).mp hle_V
          linarith
        · -- `Uq c q ≤ exp (V c) + (C + M4)/q`
          have hle : Uq c q ≤ Real.exp (V c) + (C + M4) / q := csSup_le hSZ_ne (by
            rintro v ⟨n, hn, f, hf, rfl⟩
            have h1 := (abs_le.mp (hK_approx n hn f hf q hq)).2
            have h2 : Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) ≤ Real.exp (V c) :=
              Real.exp_le_exp.mpr (le_csSup hSF_bdd ⟨n, hn, f, hf, rfl⟩)
            linarith)
          linarith
      have h0 : Filter.Tendsto (fun q : ℝ => Uq c q - Real.exp (V c)) Filter.atTop (nhds 0) :=
        squeeze_zero_norm' (a := fun q : ℝ => (C + M4) / q)
          (by filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * c))] with q hq; exact hdiff q hq)
          (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      simpa using h0.add_const (Real.exp (V c))
    have hlog := (Real.continuousAt_log (Real.exp_pos (V c)).ne').tendsto.comp hUq_tend
    rw [Real.log_exp] at hlog; exact hlog
  -- Part C: Compact `V_K(c)` attainment and `0 ≤ V(c) - V_K(c) ≤ 3 c^2 / (K + 1)^{1/4}`
  have hVK : ∀ K : ℕ, 1 ≤ K →
      (∃ (s : Fin K → ℝ) (σ : ℝ),
        (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ σ ∧ (∑ i : Fin K, s i ^ 2) + σ ^ 2 ≤ 4 * c ^ 2 ∧
        VK K c = c * expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, s i * bitSign (x i)) σ) -
          (∑ i : Fin K, binEntI (s i)) - σ ^ 2 / 2) ∧
      0 ≤ V c - VK K c ∧ V c - VK K c ≤ 3 * c ^ 2 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    intro K hK
    let Dom : Set ((Fin K → ℝ) × ℝ) :=
      {p | (∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ p.2 ∧ (∑ i : Fin K, p.1 i ^ 2) + p.2 ^ 2 ≤ 4 * c ^ 2}
    let obj : (Fin K → ℝ) × ℝ → ℝ := fun p =>
      c * expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, p.1 i * bitSign (x i)) p.2) -
        (∑ i : Fin K, binEntI (p.1 i)) - p.2 ^ 2 / 2
    have hDom_ne : Dom.Nonempty := ⟨(fun _ => 0, 0), fun _ => ⟨le_rfl, by norm_num⟩, le_rfl, by simp; positivity⟩
    have hDom_compact : IsCompact Dom := by
      have hbox : IsCompact ((Set.pi Set.univ fun _ : Fin K => Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) (2 * c)) :=
        (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
      have hsub : Dom ⊆ (Set.pi Set.univ fun _ : Fin K => Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) (2 * c) := by
        rintro ⟨s, σ⟩ ⟨hs, hσ, hball⟩
        refine ⟨fun i _ => hs i, hσ, ?_⟩
        have hsum_nn : 0 ≤ ∑ i : Fin K, s i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hclosed : IsClosed Dom := by
        have h1 : IsClosed {p : (Fin K → ℝ) × ℝ | ∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1} := by
          have heq : {p : (Fin K → ℝ) × ℝ | ∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1} =
              ⋂ i : Fin K, {p : (Fin K → ℝ) × ℝ | p.1 i ∈ Set.Icc (0 : ℝ) 1} := by ext p; simp
          rw [heq]; exact isClosed_iInter fun i => isClosed_Icc.preimage ((continuous_apply i).comp continuous_fst)
        have h2 : IsClosed {p : (Fin K → ℝ) × ℝ | 0 ≤ p.2} :=
          isClosed_Ici.preimage continuous_snd
        have hsq_cont : Continuous (fun p : (Fin K → ℝ) × ℝ => ∑ i : Fin K, p.1 i ^ 2) := by
          have : ∀ s : Finset (Fin K), Continuous (fun p : (Fin K → ℝ) × ℝ => ∑ i ∈ s, p.1 i ^ 2) := fun s =>
            Finset.induction_on s continuous_const (fun a s ha ih => by
              simp_rw [Finset.sum_insert ha]; exact (((continuous_apply a).comp continuous_fst).pow 2).add ih)
          exact this Finset.univ
        have h3 : IsClosed {p : (Fin K → ℝ) × ℝ | (∑ i : Fin K, p.1 i ^ 2) + p.2 ^ 2 ≤ 4 * c ^ 2} :=
          isClosed_Iic.preimage (hsq_cont.add (continuous_snd.pow 2))
        exact h1.inter (h2.inter h3)
      exact hbox.of_isClosed_subset hclosed hsub
    have hobj_cont : ContinuousOn obj Dom := by
      have h1 : ContinuousOn (fun p : (Fin K → ℝ) × ℝ =>
          c * expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, p.1 i * bitSign (x i)) p.2)) Dom := by
        refine (continuous_const.mul ?_).continuousOn
        have hlin_cont : ∀ x : BoolCube K, Continuous (fun p : (Fin K → ℝ) × ℝ => ∑ i : Fin K, p.1 i * bitSign (x i)) := fun x => by
          have : ∀ s : Finset (Fin K), Continuous (fun p : (Fin K → ℝ) × ℝ => ∑ i ∈ s, p.1 i * bitSign (x i)) := fun s =>
            Finset.induction_on s continuous_const (fun a s ha ih => by
              simp_rw [Finset.sum_insert ha]; exact (((continuous_apply a).comp continuous_fst).mul continuous_const).add ih)
          exact this Finset.univ
        have hsum_cont : Continuous (fun p : (Fin K → ℝ) × ℝ =>
            ∑ x : BoolCube K, gaussAbsExpect (∑ i : Fin K, p.1 i * bitSign (x i)) p.2) := by
          have : ∀ s : Finset (BoolCube K), Continuous (fun p : (Fin K → ℝ) × ℝ =>
              ∑ x ∈ s, gaussAbsExpect (∑ i : Fin K, p.1 i * bitSign (x i)) p.2) := fun s =>
            Finset.induction_on s continuous_const (fun a s ha ih => by
              simp_rw [Finset.sum_insert ha]
              exact (continuous_gaussAbsExpect.comp ((hlin_cont a).prodMk continuous_snd)).add ih)
          exact this Finset.univ
        exact continuous_const.mul hsum_cont
      have h2 : ContinuousOn (fun p : (Fin K → ℝ) × ℝ => ∑ i : Fin K, binEntI (p.1 i)) Dom := by
        have : ∀ s : Finset (Fin K), ContinuousOn (fun p : (Fin K → ℝ) × ℝ => ∑ i ∈ s, binEntI (p.1 i)) Dom := fun s =>
          Finset.induction_on s continuousOn_const (fun a s ha ih => by
            simp_rw [Finset.sum_insert ha]
            exact (continuousOn_binEntI.comp ((continuous_apply a).comp continuous_fst).continuousOn
              (fun p hp => ⟨by linarith [(hp.1 a).1], (hp.1 a).2⟩)).add ih)
        exact this Finset.univ
      have h3 : ContinuousOn (fun p : (Fin K → ℝ) × ℝ => p.2 ^ 2 / 2) Dom :=
        ((continuous_snd.pow 2).div_const 2).continuousOn
      exact (h1.sub h2).sub h3
    obtain ⟨p_max, hp_max_mem, hp_max⟩ := hDom_compact.exists_isMaxOn hDom_ne hobj_cont
    have hVK_eq_max : VK K c = obj p_max := by
      have himg : {v : ℝ | ∃ (s : Fin K → ℝ) (σ : ℝ),
          (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ σ ∧ (∑ i : Fin K, s i ^ 2) + σ ^ 2 ≤ 4 * c ^ 2 ∧
          v = c * expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, s i * bitSign (x i)) σ) -
            (∑ i : Fin K, binEntI (s i)) - σ ^ 2 / 2} = obj '' Dom := by
        ext v; constructor
        · rintro ⟨s, σ, hs, hσ, hball, rfl⟩; exact ⟨(s, σ), ⟨hs, hσ, hball⟩, rfl⟩
        · rintro ⟨⟨s, σ⟩, ⟨hs, hσ, hball⟩, rfl⟩; exact ⟨s, σ, hs, hσ, hball, rfl⟩
      unfold VK; rw [himg]
      exact le_antisymm
        (csSup_le (hDom_ne.image obj) (by rintro _ ⟨p, hp, rfl⟩; exact hp_max hp))
        (le_csSup (hDom_compact.image_of_continuousOn hobj_cont).bddAbove ⟨p_max, hp_max_mem, rfl⟩)
    -- Step 1: `VK K c ≤ V c` by appending `N` equal weights `σ / √N` and applying `lindeberg_swap_abs`
    have hVK_le_V : VK K c ≤ V c := by
      rw [hVK_eq_max, hV_eq_SD]
      rcases p_max with ⟨s, σ⟩
      rcases hp_max_mem with ⟨hs, hσ, hball⟩
      -- For every ε > 0, show `obj (s, σ) ≤ sSup SD + ε`
      by_contra hlt; push Not at hlt
      set ε := obj (s, σ) - sSup SD
      have hε : 0 < ε := by linarith
      -- Choose large `N ≥ 1` so `σ / √N ≤ 1/2` and Lindeberg + entropy error `< ε`
      obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * σ ^ 2 + 1) (max ((3 * c * σ / ε) ^ 4 + 1) (σ ^ 4 / ε + 1)))
      have hN_pos : 0 < N := by
        have : (1 : ℝ) < N := lt_of_le_of_lt (le_trans (by nlinarith [sq_nonneg σ] : (1 : ℝ) ≤ 4 * σ ^ 2 + 1) (le_max_left _ _)) hN
        exact_mod_cast (by linarith : (0 : ℝ) < N)
      have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      let t : Fin N → ℝ := fun _ => σ / Real.sqrt N
      let s_ext : Fin (K + N) → ℝ := Fin.append s t
      have ht_le_half : ∀ j : Fin N, |t j| ≤ 1 / 2 := fun j => by
        dsimp [t]; rw [abs_of_nonneg (by positivity)]
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_real)]
        have h1 : 4 * σ ^ 2 < N := by
          have := lt_of_le_of_lt (le_max_left _ _) hN; linarith
        nlinarith [Real.sq_sqrt hN_real.le, Real.sqrt_nonneg (N : ℝ)]
      have hs_ext_mem : ∀ i : Fin (K + N), s_ext i ∈ Set.Icc (-1 : ℝ) 1 := fun i => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [s_ext, Fin.append_left]; exact ⟨by linarith [(hs a).1], (hs a).2⟩
        · simp only [s_ext, Fin.append_right]
          have := abs_le.mp (ht_le_half b); exact ⟨by linarith, by linarith⟩
      -- Split expectation on `BoolCube (K + N)` into `BoolCube K × BoolCube N`
      have hexp_split : expect (fun z : BoolCube (K + N) => |∑ i : Fin (K + N), s_ext i * bitSign (z i)|) =
          expect (fun x : BoolCube K => expect (fun y : BoolCube N =>
            |(∑ i : Fin K, s i * bitSign (x i)) + ∑ j : Fin N, t j * bitSign (y j)|)) := by
        let e : BoolCube K × BoolCube N ≃ BoolCube (K + N) :=
          { toFun := fun p => Fin.append p.1 p.2
            invFun := fun z => (fun i => z (Fin.castAdd N i), fun j => z (Fin.natAdd K j))
            left_inv := fun p => by ext i <;> simp [Fin.append_left, Fin.append_right]
            right_inv := fun z => by
              ext i; refine Fin.addCases (fun a => by simp [Fin.append_left]) (fun b => by simp [Fin.append_right]) i }
        unfold expect
        rw [pow_add, mul_inv, ← Equiv.sum_comp e, Fintype.sum_prod_type, mul_assoc]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; refine Finset.sum_congr rfl fun y _ => ?_
        congr 1; rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by simp [e, s_ext, Fin.append_left]
        · refine Finset.sum_congr rfl fun j _ => by simp [e, s_ext, Fin.append_right]
      -- Sum of `t_j^2 = σ^2` and `∑ t_j^4 = σ^4 / N`
      have ht2 : ∑ j : Fin N, t j ^ 2 = σ ^ 2 := by
        simp [t, div_pow, Real.sq_sqrt hN_real.le, Finset.sum_const, nsmul_eq_mul]
        field_simp [hN_real.ne']
      have ht4 : ∑ j : Fin N, t j ^ 4 = σ ^ 4 / N := by
        have hpow : ∀ j : Fin N, t j ^ 4 = σ ^ 4 / (N : ℝ) ^ 2 := fun j => by
          dsimp [t]; rw [div_pow, show (Real.sqrt N) ^ 4 = ((Real.sqrt N) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hN_real.le]
        simp_rw [hpow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hN_real.ne']
      -- Entropy penalty on tail: `∑ I(t_j) ≤ σ^2 / 2 + σ^4 / (3 N)`
      have hI_ext : ∑ i : Fin (K + N), binEntI (s_ext i) ≤
          (∑ i : Fin K, binEntI (s i)) + σ ^ 2 / 2 + σ ^ 4 / (3 * N) := by
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin K, binEntI (s_ext (Fin.castAdd N i)) = ∑ i : Fin K, binEntI (s i) :=
          Finset.sum_congr rfl fun i _ => by simp [s_ext, Fin.append_left]
        have h2 : ∑ j : Fin N, binEntI (s_ext (Fin.natAdd K j)) ≤ σ ^ 2 / 2 + σ ^ 4 / (3 * N) := by
          calc ∑ j : Fin N, binEntI (s_ext (Fin.natAdd K j))
              = ∑ j : Fin N, binEntI (t j) := Finset.sum_congr rfl fun j _ => by simp [s_ext, Fin.append_right]
            _ ≤ ∑ j : Fin N, (t j ^ 2 / 2 + t j ^ 4 / 3) := Finset.sum_le_sum fun j _ => binEntI_le_half_sq_add_fourth (ht_le_half j)
            _ = (∑ j : Fin N, t j ^ 2) / 2 + (∑ j : Fin N, t j ^ 4) / 3 := by
                rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
            _ = σ ^ 2 / 2 + σ ^ 4 / (3 * N) := by rw [ht2, ht4]; ring
        linarith
      -- Lindeberg bound on expectation
      have hswap : |expect (fun z : BoolCube (K + N) => |∑ i : Fin (K + N), s_ext i * bitSign (z i)|) -
          expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, s i * bitSign (x i)) σ)| ≤
          (3 / 2 : ℝ) * σ / (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hexp_split]
        by_cases hσ0 : σ = 0
        · subst hσ0
          have h0 : ∀ j : Fin N, t j = 0 := fun j => by simp [t]
          simp_rw [h0, zero_mul, Finset.sum_const_zero, add_zero, expect_const, gaussAbsExpect_zero_sigma]
          rw [sub_self, abs_zero]; positivity
        · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
          set δ := σ / (N : ℝ) ^ ((1 : ℝ) / 4)
          have hδ_pos : 0 < δ := by positivity
          have hpt : ∀ x : BoolCube K,
              |expect (fun y : BoolCube N => |(∑ i : Fin K, s i * bitSign (x i)) + ∑ j : Fin N, t j * bitSign (y j)|) -
                gaussAbsExpect (∑ i : Fin K, s i * bitSign (x i)) σ| ≤ (3 / 2 : ℝ) * δ := fun x => by
            have hl := lindeberg_swap_abs hδ_pos t (∑ i : Fin K, s i * bitSign (x i))
            rw [ht2, Real.sqrt_sq hσ, ht4] at hl
            have hrem : (1 / 2 : ℝ) * δ⁻¹ ^ 3 * (σ ^ 4 / N) = (1 / 2 : ℝ) * δ := by
              have hN4 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = N := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hN_real.le]; norm_num
              have hN4_ne : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hN_real _).ne'
              dsimp [δ]
              rw [inv_div, div_pow]
              field_simp [hσ_pos.ne', hN_real.ne', hN4_ne]
              nlinarith [hN4]
            linarith
          rw [← expect_sub]
          exact le_trans (abs_expect_le _) (le_trans (expect_mono hpt) (by rw [expect_const]; exact le_of_eq (by dsimp [δ]; ring)))
      -- Compare `s_ext` value in `SD` with `obj (s, σ)`
      have hmem_SD : c * expect (fun z : BoolCube (K + N) => |∑ i, s_ext i * bitSign (z i)|) -
          ∑ i, binEntI (s_ext i) ≤ sSup SD :=
        le_csSup hSD_bdd ⟨K + N, by omega, s_ext, hs_ext_mem, rfl⟩
      have herr1 : c * ((3 / 2 : ℝ) * σ / (N : ℝ) ^ ((1 : ℝ) / 4)) < ε / 2 := by
        by_cases hσ0 : σ = 0
        · subst hσ0; simp; linarith
        · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
          have hN_gt : (3 * c * σ / ε) ^ 4 < N := by
            have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN; linarith
          have h4 : 3 * c * σ / ε < (N : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4),
              ← Real.rpow_mul hN_real.le]
            norm_num; exact hN_gt
          rw [div_lt_iff₀ hε] at h4
          rw [mul_div_assoc', div_lt_iff₀ (Real.rpow_pos_of_pos hN_real _)]
          linarith
      have herr2 : σ ^ 4 / (3 * N) < ε / 2 := by
        by_cases hσ0 : σ = 0
        · subst hσ0; simp; linarith
        · have hN_gt : σ ^ 4 / ε < N := by
            have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN; linarith
          have h1 : σ ^ 4 < N * ε := (div_lt_iff₀ hε).mp hN_gt
          rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hswap_lo := (abs_le.mp hswap).1
      have hε_eq : ε = c * expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, s i * bitSign (x i)) σ) -
          (∑ i : Fin K, binEntI (s i)) - σ ^ 2 / 2 - sSup SD := rfl
      linarith [mul_le_mul_of_nonneg_left hswap_lo hc.le, hε_eq]
    -- Step 2: `V c - VK K c ≤ 3 c^2 / (K + 1)^{1/4}`
    have hV_sub_VK : V c - VK K c ≤ 3 * c ^ 2 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
      rw [hV_eq_SD]
      have hgoal : sSup SD ≤ VK K c + 3 * c ^ 2 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
        refine csSup_le hSD_ne ?_
        rintro v ⟨n, hn, s, hs, rfl⟩
        -- Step 2a: If `∑ s_i^2 > 4 c^2`, then `D(s) < 0 ≤ VK K c`
        have hVK_nonneg : 0 ≤ VK K c := by
          rw [hVK_eq_max]
          have h0 : obj (fun _ => 0, (0 : ℝ)) ≤ obj p_max :=
            hp_max (show (fun _ => 0, (0 : ℝ)) ∈ Dom from ⟨fun _ => ⟨le_rfl, by norm_num⟩, le_rfl, by simp; positivity⟩)
          have h0_eq : obj (fun _ => 0, (0 : ℝ)) = 0 := by
            dsimp only [obj]
            simp [gaussAbsExpect_zero_sigma, binEntI_zero, expect_const]
          rw [h0_eq] at h0; exact h0
        by_cases hball : ∑ i : Fin n, s i ^ 2 ≤ 4 * c ^ 2
        · -- Step 2b: Replace `s_i` by `|s_i|`, pad to `m = max n K`, sort descending
          have habs_eq : expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) =
              expect (fun x : BoolCube n => |∑ i, |s i| * bitSign (x i)|) := by
            let e : BoolCube n ≃ BoolCube n :=
              { toFun := fun x i => if 0 ≤ s i then x i else !x i
                invFun := fun x i => if 0 ≤ s i then x i else !x i
                left_inv := fun x => by ext i; dsimp; split_ifs <;> simp
                right_inv := fun x => by ext i; dsimp; split_ifs <;> simp }
            unfold expect; congr 1
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [e]; split_ifs with h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg (not_le.mp h)]; cases x i <;> simp [bitSign]
          have hI_abs : ∑ i : Fin n, binEntI (s i) = ∑ i : Fin n, binEntI |s i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases le_or_gt 0 (s i) with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg h, binEntI_neg]
          rw [habs_eq, hI_abs]
          -- Sort `|s i|` in nonincreasing order via a permutation `π : Fin n ≃ Fin n`
          -- Pad with zeros if `n < K` into `Fin (K + n)` sorted descending
          let w_pad : Fin (K + n) → ℝ := Fin.append (fun _ => 0) (fun i => |s i|)
          let π : Fin (K + n) ≃ Fin (K + n) := Tuple.sort (OrderDual.toDual ∘ w_pad)
          let u : Fin (K + n) → ℝ := w_pad ∘ π
          have hu_anti : Antitone u := fun i j hij => Tuple.monotone_sort (OrderDual.toDual ∘ w_pad) hij
          have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
            dsimp [u, w_pad]; refine Fin.addCases (fun a => ?_) (fun b => ?_) (π i)
            · simp [Fin.append_left]
            · simp only [Fin.append_right]
              exact ⟨abs_nonneg _, abs_le.mpr (hs b)⟩
          have hu_sq : ∑ i : Fin (K + n), u i ^ 2 = ∑ i : Fin n, s i ^ 2 := by
            dsimp [u]; rw [Equiv.sum_comp π (fun j => w_pad j ^ 2), Fin.sum_univ_add]
            simp [w_pad, Fin.append_left, Fin.append_right]
          have hu_I : ∑ i : Fin (K + n), binEntI (u i) = ∑ i : Fin n, binEntI |s i| := by
            dsimp [u]; rw [Equiv.sum_comp π (fun j => binEntI (w_pad j)), Fin.sum_univ_add]
            simp [w_pad, Fin.append_left, Fin.append_right, binEntI_zero]
          have hu_exp : expect (fun z : BoolCube (K + n) => |∑ i : Fin (K + n), u i * bitSign (z i)|) =
              expect (fun x : BoolCube n => |∑ i : Fin n, |s i| * bitSign (x i)|) := by
            -- Permute coordinates by `π`, then marginalize over the `K` zero weights
            have hperm : expect (fun z : BoolCube (K + n) => |∑ i : Fin (K + n), u i * bitSign (z i)|) =
                expect (fun z : BoolCube (K + n) => |∑ j : Fin (K + n), w_pad j * bitSign (z j)|) := by
              let ep : BoolCube (K + n) ≃ BoolCube (K + n) :=
                { toFun := fun z i => z (π i)
                  invFun := fun z j => z (π.symm j)
                  left_inv := fun z => by ext i; simp
                  right_inv := fun z => by ext j; simp }
              unfold expect; congr 1
              rw [← Equiv.sum_comp ep]
              refine Finset.sum_congr rfl fun z _ => ?_
              congr 1; dsimp [u, ep]
              exact Equiv.sum_comp π (fun j => w_pad j * bitSign (z j))
            rw [hperm]
            let es : BoolCube K × BoolCube n ≃ BoolCube (K + n) :=
              { toFun := fun p => Fin.append p.1 p.2
                invFun := fun z => (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd K j))
                left_inv := fun p => by ext i <;> simp [Fin.append_left, Fin.append_right]
                right_inv := fun z => by
                  ext i; refine Fin.addCases (fun a => by simp [Fin.append_left]) (fun b => by simp [Fin.append_right]) i }
            unfold expect
            rw [pow_add, mul_inv, ← Equiv.sum_comp es, Fintype.sum_prod_type]
            have hinner : ∀ (x : BoolCube K) (y : BoolCube n),
                |∑ j : Fin (K + n), w_pad j * bitSign (es (x, y) j)| =
                |∑ i : Fin n, |s i| * bitSign (y i)| := fun x y => by
              congr 1; rw [Fin.sum_univ_add]
              simp [w_pad, es, Fin.append_left, Fin.append_right]
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcardK : (Fintype.card (BoolCube K) : ℝ) = (2 : ℝ) ^ K := by simp [BoolCube]
            rw [hcardK]
            have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
            field_simp [h2K]
          rw [← hu_exp, ← hu_I]
          -- Split `u` into head `u_head : Fin K → ℝ` and tail `u_tail : Fin n → ℝ`
          let u_head : Fin K → ℝ := fun i => u (Fin.castAdd n i)
          let u_tail : Fin n → ℝ := fun j => u (Fin.natAdd K j)
          set σ := Real.sqrt (∑ j : Fin n, u_tail j ^ 2)
          have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
          have hhead_tail_sq : (∑ i : Fin K, u_head i ^ 2) + σ ^ 2 = ∑ i : Fin n, s i ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hu_sq, Fin.sum_univ_add]
          have hdom_mem : (u_head, σ) ∈ Dom := ⟨fun i => hu_mem _, hσ_nn, by linarith⟩
          have hobj_le_VK : obj (u_head, σ) ≤ VK K c := by rw [hVK_eq_max]; exact hp_max hdom_mem
          -- Bound tail 4th power: `∑ u_tail_j^4 ≤ (2 c)^4 / (K + 1)`
          have htail4 : ∑ j : Fin n, u_tail j ^ 4 ≤ (2 * c) ^ 4 / ((K : ℝ) + 1) := by
            have hmax_sq : ∀ j : Fin n, u_tail j ^ 2 ≤ (2 * c) ^ 2 / ((K : ℝ) + 1) := by
              intro j
              have hj_le : ∀ i : Fin K, u_tail j ≤ u_head i := fun i => by
                apply hu_anti; simp [Fin.le_iff_val_le_val]; omega
              have hsum_ge : ((K : ℝ) + 1) * u_tail j ^ 2 ≤ ∑ i : Fin (K + n), u i ^ 2 := by
                rw [Fin.sum_univ_add]
                have h1 : (K : ℝ) * u_tail j ^ 2 ≤ ∑ i : Fin K, u_head i ^ 2 := by
                  calc (K : ℝ) * u_tail j ^ 2
                      = ∑ _i : Fin K, u_tail j ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ ∑ i : Fin K, u_head i ^ 2 := Finset.sum_le_sum fun i _ =>
                        pow_le_pow_left₀ (hu_mem _).1 (hj_le i) 2
                have h2 : u_tail j ^ 2 ≤ ∑ l : Fin n, u_tail l ^ 2 :=
                  Finset.single_le_sum (fun l _ => sq_nonneg (u_tail l)) (Finset.mem_univ j)
                dsimp [u_head, u_tail] at h1 h2 ⊢; linarith
              rw [le_div_iff₀ (by positivity)]
              have : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
              linarith [hu_sq]
            calc ∑ j : Fin n, u_tail j ^ 4
                = ∑ j : Fin n, u_tail j ^ 2 * u_tail j ^ 2 := Finset.sum_congr rfl fun j _ => by ring
              _ ≤ ∑ j : Fin n, ((2 * c) ^ 2 / ((K : ℝ) + 1)) * u_tail j ^ 2 :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hmax_sq j) (sq_nonneg _)
              _ = ((2 * c) ^ 2 / ((K : ℝ) + 1)) * ∑ j : Fin n, u_tail j ^ 2 := (Finset.mul_sum _ _ _).symm
              _ ≤ ((2 * c) ^ 2 / ((K : ℝ) + 1)) * (2 * c) ^ 2 := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have hnn : 0 ≤ ∑ i : Fin K, u_head i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                  have hσ2 : σ ^ 2 = ∑ j : Fin n, u_tail j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  nlinarith [hhead_tail_sq]
              _ = (2 * c) ^ 4 / ((K : ℝ) + 1) := by ring
          -- Split expectation into `BoolCube K × BoolCube n` and apply `lindeberg_swap_abs` with `δ = 2c / (K+1)^{1/4}`
          set δ := 2 * c / ((K : ℝ) + 1) ^ ((1 : ℝ) / 4)
          have hδ_pos : 0 < δ := by positivity
          have hexp_split2 : expect (fun z : BoolCube (K + n) => |∑ i : Fin (K + n), u i * bitSign (z i)|) =
              expect (fun x : BoolCube K => expect (fun y : BoolCube n =>
                |(∑ i : Fin K, u_head i * bitSign (x i)) + ∑ j : Fin n, u_tail j * bitSign (y j)|)) := by
            let e : BoolCube K × BoolCube n ≃ BoolCube (K + n) :=
              { toFun := fun p => Fin.append p.1 p.2
                invFun := fun z => (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd K j))
                left_inv := fun p => by ext i <;> simp [Fin.append_left, Fin.append_right]
                right_inv := fun z => by
                  ext i; refine Fin.addCases (fun a => by simp [Fin.append_left]) (fun b => by simp [Fin.append_right]) i }
            unfold expect
            rw [pow_add, mul_inv, ← Equiv.sum_comp e, Fintype.sum_prod_type, mul_assoc]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1; refine Finset.sum_congr rfl fun y _ => ?_
            congr 1; rw [Fin.sum_univ_add]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => by simp [e, u_head, Fin.append_left]
            · refine Finset.sum_congr rfl fun j _ => by simp [e, u_tail, Fin.append_right]
          have hdiff_exp : expect (fun z : BoolCube (K + n) => |∑ i : Fin (K + n), u i * bitSign (z i)|) -
              expect (fun x : BoolCube K => gaussAbsExpect (∑ i : Fin K, u_head i * bitSign (x i)) σ) ≤
              (3 / 2 : ℝ) * δ := by
            rw [hexp_split2, ← expect_sub]
            refine le_trans (expect_mono fun x => ?_) (by rw [expect_const])
            have hl := (abs_le.mp (lindeberg_swap_abs hδ_pos u_tail (∑ i : Fin K, u_head i * bitSign (x i)))).2
            have hrem : (1 / 2 : ℝ) * δ⁻¹ ^ 3 * ∑ j : Fin n, u_tail j ^ 4 ≤ (1 / 2 : ℝ) * δ := by
              calc (1 / 2 : ℝ) * δ⁻¹ ^ 3 * ∑ j : Fin n, u_tail j ^ 4
                  ≤ (1 / 2 : ℝ) * δ⁻¹ ^ 3 * ((2 * c) ^ 4 / ((K : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left htail4 (by positivity)
                _ = (1 / 2 : ℝ) * δ := by
                    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
                    have hK4 : (((K : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 4 = (K : ℝ) + 1 := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hK1.le]; norm_num
                    have hK4_pos : 0 < ((K : ℝ) + 1) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hK1 _
                    have hδ4 : δ ^ 4 = (2 * c) ^ 4 / ((K : ℝ) + 1) := by
                      dsimp [δ]; rw [div_pow, hK4]
                    rw [← hδ4, inv_pow]
                    field_simp [hδ_pos.ne']
            linarith
          have hI_split : ∑ i : Fin (K + n), binEntI (u i) ≥ (∑ i : Fin K, binEntI (u_head i)) + σ ^ 2 / 2 := by
            rw [Fin.sum_univ_add, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            have htail_I : (∑ j : Fin n, u_tail j ^ 2) / 2 ≤ ∑ j : Fin n, binEntI (u_tail j) := by
              rw [Finset.sum_div]
              exact Finset.sum_le_sum fun j _ => binEntI_ge_half_sq ⟨by linarith [(hu_mem (Fin.natAdd K j)).1], (hu_mem (Fin.natAdd K j)).2⟩
            dsimp [u_head, u_tail] at htail_I ⊢; linarith
          have hcδ : c * ((3 / 2 : ℝ) * δ) = 3 * c ^ 2 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
            dsimp [δ]; ring
          dsimp only [obj] at hobj_le_VK
          have hmul := mul_le_mul_of_nonneg_left hdiff_exp hc.le
          linarith
        · -- `∑ s_i^2 > 4 c^2`, so `D(s) < 0 ≤ VK K c`
          push Not at hball
          have hE : expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) ≤ Real.sqrt (∑ i, s i ^ 2) := by
            have hcs := abs_expect_mul_le_lpNorm_two (fun _ : BoolCube n => (1 : ℝ))
              (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|)
            have h1 : lpNorm 2 (fun _ : BoolCube n => (1 : ℝ)) = 1 := by
              rw [lpNorm_two_eq_sqrt]; simp [expect_const]
            have h2 : lpNorm 2 (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) = Real.sqrt (∑ i, s i ^ 2) := by
              rw [lpNorm_two_eq_sqrt]; congr 1; simp_rw [sq_abs]
              have hsq : ∀ x : BoolCube n, (∑ i, s i * bitSign (x i)) ^ 2 =
                  ∑ i : Fin n, ∑ j : Fin n, (s i * s j) * (bitSign (x i) * bitSign (x j)) := fun x => by
                rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
              simp_rw [hsq]; rw [expect_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [expect_sum]
              have hdiag : ∀ j : Fin n, expect (fun x : BoolCube n => (s i * s j) * (bitSign (x i) * bitSign (x j))) =
                  if j = i then s i ^ 2 else 0 := fun j => by
                rw [expect_mul_left]
                by_cases hji : j = i
                · subst hji
                  rw [show (fun x : BoolCube n => bitSign (x j) * bitSign (x j)) = fun _ => 1 from
                    funext fun x => by rw [← sq]; exact bitSign_sq (x j), expect_const, if_pos rfl]; ring
                · rw [if_neg hji]
                  have hchi : (fun x : BoolCube n => bitSign (x i) * bitSign (x j)) =
                      chi ({i, j} : Finset (Fin n)) := by
                    ext x; unfold chi; rw [Finset.prod_pair (Ne.symm hji)]
                  rw [hchi, expect_chi, if_neg (by simp), mul_zero]
              simp_rw [hdiag]; simp
            rw [h1, h2, one_mul] at hcs
            have hnonneg : 0 ≤ expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) :=
              expect_nonneg (fun _ => abs_nonneg _)
            simpa [abs_of_nonneg hnonneg] using hcs
          have hI : (∑ i : Fin n, s i ^ 2) / 2 ≤ ∑ i : Fin n, binEntI (s i) := by
            rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => binEntI_ge_half_sq (hs i)
          set r := Real.sqrt (∑ i : Fin n, s i ^ 2)
          have hr2 : r ^ 2 = ∑ i : Fin n, s i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hr_gt : 2 * c < r := by nlinarith [Real.sqrt_nonneg (∑ i : Fin n, s i ^ 2)]
          have hneg : c * expect (fun x : BoolCube n => |∑ i, s i * bitSign (x i)|) - ∑ i, binEntI (s i) < 0 := by
            nlinarith
          have hpos_err : 0 ≤ 3 * c ^ 2 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 4) := by positivity
          linarith
      linarith
    exact ⟨⟨p_max.1, p_max.2, hp_max_mem.1, hp_max_mem.2.1, hp_max_mem.2.2, hVK_eq_max⟩,
      by linarith, hV_sub_VK⟩
  exact ⟨htend_log_Uq, hV_eq_SD, hV_eq_SLTF, hVK⟩

/-! ### 3. Proposition 2 (`prop:single-weight`): Single-Macroscopic-Weight Exclusion -/

/-- Second-largest coordinate magnitude of `v : Fin n → ℝ`, defined permutation-invariantly as
    `max_{i ≠ j} min(|v i|, |v j|)` (and `0` if `n ≤ 1`). -/
noncomputable def secondMaxAbs {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).offDiag.Nonempty then
    Finset.sup' _ h (fun p => min |v p.1| |v p.2|)
  else 0

lemma secondMaxAbs_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ secondMaxAbs v := by
  unfold secondMaxAbs
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (le_min (abs_nonneg _) (abs_nonneg _)) (Finset.le_sup' (fun p : Fin n × Fin n => min |v p.1| |v p.2|) hp)
  · rfl

lemma hasDerivAt_stdGaussCdf (u : ℝ) : HasDerivAt stdGaussCdf (stdGaussPdf u) u := by
  have hsplit : ∀ t : ℝ, stdGaussCdf t = stdGaussCdf 0 + ∫ z in (0 : ℝ)..t, stdGaussPdf z := fun t => by
    unfold stdGaussCdf
    rcases le_or_gt 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht]
      have hunion : Set.Iic t = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 t := by
        ext z; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h => by rcases le_or_gt z 0 with h0 | h0; exact Or.inl h0; exact Or.inr ⟨h0, h⟩,
          fun h => h.elim (fun h0 => le_trans h0 ht) (fun h0 => h0.2)⟩
      rw [hunion, setIntegral_union (Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [Set.mem_Iic.mp hz1, hz2.1])
        measurableSet_Ioc integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn]
    · rw [intervalIntegral.integral_of_ge ht.le]
      have hunion : Set.Iic (0 : ℝ) = Set.Iic t ∪ Set.Ioc t 0 := by
        ext z; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h => by rcases le_or_gt z t with h0 | h0; exact Or.inl h0; exact Or.inr ⟨h0, h⟩,
          fun h => h.elim (fun h0 => le_trans h0 ht.le) (fun h0 => h0.2)⟩
      have hsum : ∫ z in Set.Iic (0 : ℝ), stdGaussPdf z =
          (∫ z in Set.Iic t, stdGaussPdf z) + ∫ z in Set.Ioc t 0, stdGaussPdf z := by
        rw [hunion, setIntegral_union (Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [Set.mem_Iic.mp hz1, hz2.1])
          measurableSet_Ioc integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn]
      linarith
  have heq : stdGaussCdf = fun t => stdGaussCdf 0 + ∫ z in (0 : ℝ)..t, stdGaussPdf z := funext hsplit
  rw [heq]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (integrable_stdGaussPdf.intervalIntegrable (a := 0) (b := u))
    (continuous_stdGaussPdf.stronglyMeasurableAtFilter _ _)
    continuous_stdGaussPdf.continuousAt
  simpa using hd.const_add (stdGaussCdf 0)

lemma stdGaussCdf_zero : stdGaussCdf 0 = 1 / 2 := by
  unfold stdGaussCdf
  have hsym : ∫ z in Set.Ioi (0 : ℝ), stdGaussPdf z = ∫ z in Set.Iic (0 : ℝ), stdGaussPdf z := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext z; simp [Set.mem_Iic]
    have h := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding stdGaussPdf (Set.Ici 0)
    rw [hpre] at h
    have hcongr : ∫ z in Set.Iic (0 : ℝ), stdGaussPdf (-z) = ∫ z in Set.Iic (0 : ℝ), stdGaussPdf z :=
      setIntegral_congr_fun measurableSet_Iic (fun z _ => stdGaussPdf_neg z)
    rw [hcongr, integral_Ici_eq_integral_Ioi] at h
    exact h.symm
  have htot : (∫ z in Set.Iic (0 : ℝ), stdGaussPdf z) + (∫ z in Set.Ioi (0 : ℝ), stdGaussPdf z) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ, integral_stdGaussPdf]
  linarith

lemma tendsto_stdGaussCdf_atTop : Filter.Tendsto stdGaussCdf Filter.atTop (nhds 1) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) integrable_stdGaussPdf.integrableOn Filter.tendsto_id
  have hIoi : ∫ z in Set.Ioi (0 : ℝ), stdGaussPdf z = 1 / 2 := by
    have htot : (∫ z in Set.Iic (0 : ℝ), stdGaussPdf z) + (∫ z in Set.Ioi (0 : ℝ), stdGaussPdf z) = 1 := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn,
        Set.Iic_union_Ioi, setIntegral_univ, integral_stdGaussPdf]
    have hcdf0 : ∫ z in Set.Iic (0 : ℝ), stdGaussPdf z = 1 / 2 := stdGaussCdf_zero
    linarith
  rw [hIoi] at h1
  have h2 : Filter.Tendsto (fun t : ℝ => stdGaussCdf 0 + ∫ z in (0 : ℝ)..t, stdGaussPdf z)
      Filter.atTop (nhds (1 / 2 + 1 / 2)) := by
    rw [stdGaussCdf_zero]; exact h1.const_add (1 / 2)
  norm_num at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  unfold stdGaussCdf
  rw [intervalIntegral.integral_of_le ht]
  have hunion : Set.Iic t = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 t := by
    ext z; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => by rcases le_or_gt z 0 with h0 | h0; exact Or.inl h0; exact Or.inr ⟨h0, h⟩,
      fun h => h.elim (fun h0 => le_trans h0 ht) (fun h0 => h0.2)⟩
  rw [hunion, setIntegral_union (Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [Set.mem_Iic.mp hz1, hz2.1])
    measurableSet_Ioc integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn]

/-- Helper: `H(w) = log cosh (c * a(w)) + (c^2 / π) * exp (-w^2)` has no interior local maximum,
    so `H(w) < max (log cosh c) (c^2 / π)` for every `w > 0`. -/
lemma single_weight_H_lt_max {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : 0 < w) :
    Real.log (Real.cosh (c * (2 * stdGaussCdf w - 1))) + (c ^ 2 / Real.pi) * Real.exp (-(w ^ 2)) <
      max (Real.log (Real.cosh c)) (c ^ 2 / Real.pi) := by
  let a : ℝ → ℝ := fun u => 2 * stdGaussCdf u - 1
  let H : ℝ → ℝ := fun u => Real.log (Real.cosh (c * a u)) + (c ^ 2 / Real.pi) * Real.exp (-(u ^ 2))
  let D : ℝ → ℝ := fun u => c⁻¹ * Real.tanh (c * a u) - 2 * u * stdGaussPdf u
  have ha0 : a 0 = 0 := by dsimp [a]; rw [stdGaussCdf_zero]; ring
  have ha_deriv : ∀ u : ℝ, HasDerivAt a (2 * stdGaussPdf u) u := fun u => by
    simpa [a] using ((hasDerivAt_stdGaussCdf u).const_mul 2).sub_const 1
  have ha_mono : StrictMono a := strictMono_of_deriv_pos fun u => by
    rw [(ha_deriv u).deriv]; positivity [stdGaussPdf_pos u]
  have ha_pos : ∀ u > 0, 0 < a u := fun u hu => by rw [← ha0]; exact ha_mono hu
  have hpdf_deriv : ∀ u : ℝ, HasDerivAt stdGaussPdf (-u * stdGaussPdf u) u := fun u => by
    unfold stdGaussPdf
    have hpoly : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-u) u := by
      have := ((hasDerivAt_pow 2 u).neg).div_const 2
      convert this using 1; ring
    convert hpoly.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring
  have hpdf_sq : ∀ u : ℝ, 2 * stdGaussPdf u ^ 2 = (1 / Real.pi) * Real.exp (-(u ^ 2)) := fun u => by
    unfold stdGaussPdf
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hexp : (2 : ℕ) * (-(u ^ 2) / 2) = -(u ^ 2) := by push_cast; ring
    rw [hexp]; field_simp [Real.pi_pos.ne']
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (2 * c ^ 2 * stdGaussPdf u * D u) u := fun u => by
    have h1 : HasDerivAt (fun t => Real.log (Real.cosh (c * a t)))
        (c * Real.tanh (c * a u) * (2 * stdGaussPdf u)) u := by
      have hca : HasDerivAt (fun t => c * a t) (c * (2 * stdGaussPdf u)) u := (ha_deriv u).const_mul c
      have hcosh : HasDerivAt (fun t => Real.cosh (c * a t)) (Real.sinh (c * a u) * (c * (2 * stdGaussPdf u))) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cosh (c * a u)).comp u hca
      have hlog := hcosh.log (Real.cosh_pos (c * a u)).ne'
      convert hlog using 1; rw [Real.tanh_eq_sinh_div_cosh]; ring
    have h2 : HasDerivAt (fun t => (c ^ 2 / Real.pi) * Real.exp (-(t ^ 2)))
        ((c ^ 2 / Real.pi) * (Real.exp (-(u ^ 2)) * (-2 * u))) u := by
      have hp : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-2 * u) u := by
        convert (hasDerivAt_pow 2 u).neg using 1; ring
      exact hp.exp.const_mul (c ^ 2 / Real.pi)
    convert h1.add h2 using 1
    dsimp [D]
    have hsq := hpdf_sq u
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hexp : (c ^ 2 / Real.pi) * Real.exp (-(u ^ 2)) = 2 * c ^ 2 * stdGaussPdf u ^ 2 := by
      have := congr_arg (fun t => c ^ 2 * t) hsq; field_simp [hpi_ne] at this ⊢; linarith
    symm
    calc c * Real.tanh (c * a u) * (2 * stdGaussPdf u) + (c ^ 2 / Real.pi) * (Real.exp (-(u ^ 2)) * (-2 * u))
        = c * Real.tanh (c * a u) * (2 * stdGaussPdf u) - 2 * u * ((c ^ 2 / Real.pi) * Real.exp (-(u ^ 2))) := by ring
      _ = c * Real.tanh (c * a u) * (2 * stdGaussPdf u) - 2 * u * (2 * c ^ 2 * stdGaussPdf u ^ 2) := by rw [hexp]
      _ = 2 * c ^ 2 * stdGaussPdf u * (c⁻¹ * Real.tanh (c * a u) - 2 * u * stdGaussPdf u) := by
          field_simp [hc_ne]
  have hD_deriv : ∀ u : ℝ, HasDerivAt D (2 * stdGaussPdf u * (u ^ 2 - Real.tanh (c * a u) ^ 2)) u := fun u => by
    have hd_tanh : ∀ s : ℝ, HasDerivAt Real.tanh (1 - Real.tanh s ^ 2) s := fun s => by
      have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
      have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
      rw [heq] at h; convert h using 1
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos s).ne']
    have h1 : HasDerivAt (fun t => c⁻¹ * Real.tanh (c * a t))
        (2 * stdGaussPdf u * (1 - Real.tanh (c * a u) ^ 2)) u := by
      have hca : HasDerivAt (fun t => c * a t) (c * (2 * stdGaussPdf u)) u := (ha_deriv u).const_mul c
      have hth := ((hd_tanh (c * a u)).comp u hca).const_mul c⁻¹
      dsimp only [Function.comp_def] at hth
      convert hth using 1; field_simp [hc.ne']
    have h2 : HasDerivAt (fun t => 2 * t * stdGaussPdf t) (2 * (1 - u ^ 2) * stdGaussPdf u) u := by
      have hl : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      convert hl.mul (hpdf_deriv u) using 1; ring
    convert h1.sub h2 using 1; ring
  -- Key monotonicity: `atanh(u) / a(u)` is strictly increasing on `(0, 1)`
  have hatanh_div_a_mono : StrictMonoOn (fun u : ℝ => ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) / a u)
      (Set.Ioo 0 1) := by
    -- `atanh(u) / u` is strictly increasing on `(0, 1)`, and `a(u) / u` is strictly decreasing on `(0, ∞)`
    have h1 : StrictMonoOn (fun u : ℝ => ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) / u) (Set.Ioo 0 1) := by
      have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun t => ((1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))) / t)
            ((1 / (1 - u ^ 2) * u - (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) / u ^ 2) u := fun u hu => by
        simpa using (hasDerivAt_atanh (abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩)).fun_div (hasDerivAt_id u) hu.1.ne'
      apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Ioo] at hu; rw [(hd u hu).deriv]
        refine div_pos ?_ (sq_pos_of_pos hu.1)
        -- `g(t) = t / (1 - t^2) - atanh(t)` has `g(0) = 0` and `g'(t) = 2 t^2 / (1 - t^2)^2 > 0`
        have hg_mono : StrictMonoOn (fun t : ℝ => t / (1 - t ^ 2) - (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)))
            (Set.Icc 0 u) := by
          have hdg : ∀ t ∈ Set.Icc (0 : ℝ) u,
              HasDerivAt (fun x : ℝ => x / (1 - x ^ 2) - (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
                (2 * t ^ 2 / (1 - t ^ 2) ^ 2) t := fun t ht => by
            have ht1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu.2]
            have hq : HasDerivAt (fun x : ℝ => x / (1 - x ^ 2)) ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
              have hb : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
                convert (hasDerivAt_pow 2 t).const_sub 1 using 1; ring
              convert (hasDerivAt_id' t).fun_div hb ht1.ne' using 1; ring
            convert hq.sub (hasDerivAt_atanh (abs_lt.mpr ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hu.2⟩)) using 1
            field_simp [ht1.ne']; ring
          apply strictMonoOn_of_deriv_pos (convex_Icc 0 u)
          · exact fun t ht => (hdg t ht).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Icc] at ht
            rw [(hdg t ⟨ht.1.le, ht.2.le⟩).deriv]
            have ht_pos : 0 < t := ht.1
            have ht1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu.2]
            positivity
        have h0 := hg_mono (Set.left_mem_Icc.mpr hu.1.le) (Set.right_mem_Icc.mpr hu.1.le) hu.1
        simp at h0; ring_nf at h0 ⊢; linarith
    have h2 : StrictAntiOn (fun u : ℝ => a u / u) (Set.Ioi 0) := by
      have hd : ∀ u ∈ Set.Ioi (0 : ℝ),
          HasDerivAt (fun t => a t / t) ((2 * stdGaussPdf u * u - a u) / u ^ 2) u := fun u hu => by
        simpa using (ha_deriv u).fun_div (hasDerivAt_id u) hu.ne'
      apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
      · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Ioi] at hu; rw [(hd u hu).deriv]
        refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hu)
        -- `a u = a u - a 0 = 2 φ(ξ) * u > 2 φ(u) * u` for some `ξ ∈ (0, u)`
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope a (fun t => 2 * stdGaussPdf t) (Set.mem_Ioi.mp hu)
          (fun t _ => (ha_deriv t).continuousAt.continuousWithinAt) (fun t _ => ha_deriv t)
        rw [ha0, sub_zero, sub_zero] at hmv
        have hpdf_lt : stdGaussPdf u < stdGaussPdf ξ := by
          unfold stdGaussPdf
          refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
          nlinarith [hξ.1, hξ.2]
        have hu_pos : 0 < u := hu
        have h1 : 2 * stdGaussPdf u * u < 2 * stdGaussPdf ξ * u := by nlinarith
        have h2 : 2 * stdGaussPdf ξ * u = a u := by
          rw [eq_div_iff hu.ne'] at hmv; linarith
        linarith
    intro u₁ hu₁ u₂ hu₂ hlt
    have heq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) / a u =
        (((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) / u) / (a u / u) := fun u hu => by
      field_simp [hu.1.ne', (ha_pos u hu.1).ne']
    dsimp only
    rw [heq u₁ hu₁, heq u₂ hu₂]
    have hnum_pos : 0 < ((1 / 2 : ℝ) * Real.log ((1 + u₁) / (1 - u₁))) / u₁ := by
      refine div_pos (mul_pos (by norm_num) (Real.log_pos ?_)) hu₁.1
      rw [one_lt_div (by linarith [hu₁.2])]; linarith [hu₁.1]
    have hden_pos : 0 < a u₂ / u₂ := div_pos (ha_pos u₂ hu₂.1) hu₂.1
    have hm1 := h1 hu₁ hu₂ hlt
    have hm2 := h2 hu₁.1 hu₂.1 hlt
    rw [div_lt_div_iff₀ (div_pos (ha_pos u₁ hu₁.1) hu₁.1) hden_pos]
    nlinarith
  -- Key structural lemma: if `D u ≥ 0` for `u > 0`, then `D t > 0` for all `t > u`.
  have hD_stays_pos : ∀ u > 0, 0 ≤ D u → ∀ t > u, 0 < D t := by
    intro u hu hDu t ht
    -- First show `D' s > 0` for all `s ∈ (u, t)` (in fact for all `s > u`)
    have hD'_pos : ∀ s > u, 0 < 2 * stdGaussPdf s * (s ^ 2 - Real.tanh (c * a s) ^ 2) := by
      intro s hs
      by_contra hle; push Not at hle
      have hsq_le : s ^ 2 ≤ Real.tanh (c * a s) ^ 2 := by
        have hpos : 0 < 2 * stdGaussPdf s := mul_pos (by norm_num) (stdGaussPdf_pos s)
        nlinarith
      have hs_lt1 : s < 1 := by
        have hth := abs_tanh_lt_one (c * a s)
        have hth2 : Real.tanh (c * a s) ^ 2 < 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.tanh (c * a s))]
        nlinarith
      have hth_pos : 0 ≤ Real.tanh (c * a s) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hc.le (ha_pos s (by linarith)).le))
          (Real.cosh_pos _).le
      have hs_le_th : s ≤ Real.tanh (c * a s) := by nlinarith
      -- Therefore `atanh(s) ≤ c * a(s)`, hence `atanh(s) / a(s) ≤ c`
      have hatanh_s_le : (1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s)) ≤ c * a s := by
        have hatanh_mono : MonotoneOn (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
            (Set.Ioo (-1) 1) :=
          (strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
            (fun x hx => (hasDerivAt_atanh (abs_lt.mpr hx)).continuousAt.continuousWithinAt)
            (fun x hx => by
              rw [interior_Ioo] at hx; rw [(hasDerivAt_atanh (abs_lt.mpr hx)).deriv]
              have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
              positivity)).monotoneOn
        have h := hatanh_mono ⟨by linarith, hs_lt1⟩ (abs_lt.mp (abs_tanh_lt_one (c * a s))) hs_le_th
        dsimp only at h; rwa [atanh_tanh] at h
      -- For every `x ∈ (0, s)`, `atanh(x)/a(x) < atanh(s)/a(s) ≤ c`, so `D'(x) < 0`
      have hD_anti : StrictAntiOn D (Set.Icc 0 s) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 s)
        · exact fun x _ => (hD_deriv x).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hD_deriv x).deriv]
          have hlt := hatanh_div_a_mono ⟨hx.1, lt_trans hx.2 hs_lt1⟩ ⟨by linarith, hs_lt1⟩ hx.2
          have hsc : ((1 / 2 : ℝ) * Real.log ((1 + s) / (1 - s))) / a s ≤ c :=
            (div_le_iff₀ (ha_pos s (by linarith))).mpr hatanh_s_le
          have hxc : (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) < c * a x :=
            (div_lt_iff₀ (ha_pos x hx.1)).mp (lt_of_lt_of_le hlt hsc)
          have hx_lt_th : x < Real.tanh (c * a x) := by
            by_contra hge; push Not at hge
            have hatanh_mono : MonotoneOn (fun y : ℝ => (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)))
                (Set.Ioo (-1) 1) :=
              (strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
                (fun y hy => (hasDerivAt_atanh (abs_lt.mpr hy)).continuousAt.continuousWithinAt)
                (fun y hy => by
                  rw [interior_Ioo] at hy; rw [(hasDerivAt_atanh (abs_lt.mpr hy)).deriv]
                  have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
                  positivity)).monotoneOn
            have h := hatanh_mono (abs_lt.mp (abs_tanh_lt_one (c * a x))) ⟨by linarith [hx.1], lt_trans hx.2 hs_lt1⟩ hge
            dsimp only at h; rw [atanh_tanh] at h; linarith
          have hneg : x ^ 2 - Real.tanh (c * a x) ^ 2 < 0 := by nlinarith [hx.1]
          exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (stdGaussPdf_pos x)) hneg
      have hD0 : D 0 = 0 := by dsimp [D]; rw [ha0]; simp
      have hDu_neg := hD_anti (Set.left_mem_Icc.mpr (by linarith)) ⟨hu.le, hs.le⟩ hu
      linarith
    have hD_mono : StrictMonoOn D (Set.Ici u) :=
      strictMonoOn_of_deriv_pos (convex_Ici u)
        (fun x _ => (hD_deriv x).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Ici] at hx; rw [(hD_deriv x).deriv]; exact hD'_pos x hx)
    have hlt := hD_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
    linarith
  -- Now split on `D w ≥ 0` vs `D w < 0`
  rcases le_or_gt 0 (D w) with hDw | hDw
  · -- `H` is strictly increasing on `[w, ∞)`, so `H w < lim_{t → ∞} H t = log cosh c`
    have hH_mono : StrictMonoOn H (Set.Ici w) :=
      strictMonoOn_of_deriv_pos (convex_Ici w)
        (fun x _ => (hH_deriv x).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx; rw [(hH_deriv x).deriv]
          exact mul_pos (mul_pos (by positivity) (stdGaussPdf_pos x)) (hD_stays_pos w hw hDw x hx))
    have hH_tend : Filter.Tendsto H Filter.atTop (nhds (Real.log (Real.cosh c))) := by
      have ha_tend : Filter.Tendsto a Filter.atTop (nhds 1) := by
        convert (tendsto_stdGaussCdf_atTop.const_mul 2).sub_const 1 using 1; norm_num
      have h1 : Filter.Tendsto (fun u => Real.log (Real.cosh (c * a u))) Filter.atTop (nhds (Real.log (Real.cosh c))) := by
        have hca := ha_tend.const_mul c
        rw [mul_one] at hca
        exact ((Real.continuousAt_log (Real.cosh_pos c).ne').comp Real.continuous_cosh.continuousAt).tendsto.comp hca
      have h2 : Filter.Tendsto (fun u => (c ^ 2 / Real.pi) * Real.exp (-(u ^ 2))) Filter.atTop (nhds 0) := by
        have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num)))
        simpa using hexp.const_mul (c ^ 2 / Real.pi)
      simpa [H] using h1.add h2
    have hlt1 : H w < H (w + 1) := hH_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hle_lim : H (w + 1) ≤ Real.log (Real.cosh c) :=
      ge_of_tendsto hH_tend (by
        filter_upwards [Filter.eventually_ge_atTop (w + 1)] with t ht
        exact hH_mono.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) ht)
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle_lim) (le_max_left _ _)
  · -- `D u < 0` for all `u ∈ (0, w]`, so `H` is strictly decreasing on `[0, w]`, hence `H w < H 0 = c^2 / π`
    have hD_neg : ∀ u ∈ Set.Ioo (0 : ℝ) w, D u < 0 := fun u hu => by
      by_contra hge; push Not at hge
      have := hD_stays_pos u hu.1 hge w hu.2
      linarith
    have hH_anti : StrictAntiOn H (Set.Icc 0 w) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 w)
        (fun x _ => (hH_deriv x).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(hH_deriv x).deriv]
          exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (stdGaussPdf_pos x)) (hD_neg x hx))
    have hH0 : H 0 = c ^ 2 / Real.pi := by dsimp [H]; rw [ha0]; simp
    have hlt := hH_anti (Set.left_mem_Icc.mpr hw.le) (Set.right_mem_Icc.mpr hw.le) hw
    rw [hH0] at hlt
    exact lt_of_lt_of_le hlt (le_max_right _ _)

/-- **Proposition 2 (`prop:single-weight`)**: Single-macroscopic-weight exclusion.
    If the second-largest degree-1 Fourier weight magnitude of a sequence of balanced sign
    functions tends to `0`, then `limsup ∑ log cosh(c a_i^{(k)}) ≤ max(log cosh c, c^2 / π)`,
    with strict inequality whenever `max_i |a_i^{(k)}| → a ∈ (0, 1)`. -/
theorem prop_single_weight {c : ℝ} (hc : 0 < c)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    (f : ∀ k, BoolCube (n k) → ℝ) (hf : ∀ k, IsBalancedSign (f k))
    (hsec : Filter.Tendsto (fun k => secondMaxAbs (deg1Coeff (f k))) Filter.atTop (nhds 0)) :
    let val : ℕ → ℝ := fun k => ∑ i : Fin (n k), Real.log (Real.cosh (c * deg1Coeff (f k) i))
    Filter.limsup val Filter.atTop ≤ max (Real.log (Real.cosh c)) (c ^ 2 / Real.pi) ∧
    (∀ a ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun k => Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hn k)))
        (fun i => |deg1Coeff (f k) i|)) Filter.atTop (nhds a) →
      Filter.limsup val Filter.atTop < max (Real.log (Real.cosh c)) (c ^ 2 / Real.pi)) := by
  intro val
  -- First establish the key per-step inequality for any balanced `g : BoolCube m → ℝ`:
  -- Picking `i₀` achieving `M = max_i |a_i|`, let `b = √(∑_{i ≠ i₀} a_i^2)` and `η = secondMaxAbs a`.
  -- Then for every `w ≥ 0` and `δ > 0`:
  --   `w * M + b ≤ w * (2 Φ(w) - 1) + 2 φ(w) + δ + (1/2) δ^{-3} η^2` (when `b > 0`),
  -- and `∑ log cosh(c a_i) ≤ log cosh(c M) + c^2 b^2 / 2`.
  have hstep_bound : ∀ (m : ℕ) (hm : 0 < m) (g : BoolCube m → ℝ), IsBalancedSign g →
      let M : ℝ := Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i => |deg1Coeff g i|)
      let b : ℝ := Real.sqrt (W1 g - M ^ 2)
      let η : ℝ := secondMaxAbs (deg1Coeff g)
      (0 ≤ M ∧ M ≤ 1 ∧ 0 ≤ b ∧ M ^ 2 + b ^ 2 ≤ 1) ∧
      (∑ i : Fin m, Real.log (Real.cosh (c * deg1Coeff g i)) ≤ Real.log (Real.cosh (c * M)) + c ^ 2 * b ^ 2 / 2) ∧
      (∀ w ≥ 0, ∀ δ > 0, w * M + b ≤ w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w +
        (if b = 0 then 0 else δ + (1 / 2 : ℝ) * δ⁻¹ ^ 3 * (η / b) ^ 2)) := by
    intro m hm g hg M b η
    haveI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) (fun i => |deg1Coeff g i|)
    have hM_eq : M = |deg1Coeff g i₀| := hi₀
    have hW1_split : W1 g - M ^ 2 = ∑ i ∈ Finset.univ.erase i₀, (deg1Coeff g i) ^ 2 := by
      unfold W1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hM_eq, sq_abs]; ring
    have hW1_nn : 0 ≤ W1 g - M ^ 2 := by rw [hW1_split]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb2 : b ^ 2 = W1 g - M ^ 2 := Real.sq_sqrt hW1_nn
    have hM_nn : 0 ≤ M := by rw [hM_eq]; exact abs_nonneg _
    have hW1_le : W1 g ≤ 1 := W1_le_one hg
    have hM_le1 : M ≤ 1 := by nlinarith [sq_nonneg M]
    have hsum_le : ∑ i : Fin m, Real.log (Real.cosh (c * deg1Coeff g i)) ≤
        Real.log (Real.cosh (c * M)) + c ^ 2 * b ^ 2 / 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : Real.log (Real.cosh (c * deg1Coeff g i₀)) = Real.log (Real.cosh (c * M)) := by
        rw [hM_eq]; rcases le_or_gt 0 (deg1Coeff g i₀) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, Real.cosh_neg]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, Real.log (Real.cosh (c * deg1Coeff g i)) ≤
          c ^ 2 * b ^ 2 / 2 := by
        rw [hb2, hW1_split, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        -- `log cosh u ≤ u^2 / 2`
        have hlc : ∀ u : ℝ, Real.log (Real.cosh u) ≤ u ^ 2 / 2 := fun u => by
          have h := sum_log_cosh_le_half_sq (isBalancedSign_dictatorSign (0 : Fin 1) true) u
          simp [Fin.sum_univ_one, deg1Coeff_dictatorSign_zero] at h; exact h
        calc Real.log (Real.cosh (c * deg1Coeff g i))
            ≤ (c * deg1Coeff g i) ^ 2 / 2 := hlc _
          _ = c ^ 2 * (deg1Coeff g i) ^ 2 / 2 := by ring
      linarith
    have hlin : ∀ w ≥ 0, ∀ δ > 0, w * M + b ≤ w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w +
        (if b = 0 then 0 else δ + (1 / 2 : ℝ) * δ⁻¹ ^ 3 * (η / b) ^ 2) := by
      intro w hw δ hδ
      by_cases hb0 : b = 0
      · rw [if_pos hb0, hb0, add_zero, add_zero]
        -- `w * M ≤ w ≤ w * (2 Φ(w) - 1) + 2 φ(w) = E|w + Z|`
        have hge : w ≤ gaussAbsExpect w 1 := by
          unfold gaussAbsExpect
          have hint := integrable_stdGaussPdf_mul_of_linear_growth continuous_abs (C := 1) (by norm_num)
            (fun x => by rw [abs_abs]; linarith) w 1
          have hlin_int : Integrable (fun z : ℝ => stdGaussPdf z * (w + 1 * z)) := by
            have heq : (fun z : ℝ => stdGaussPdf z * (w + 1 * z)) =
                fun z => w * stdGaussPdf z + stdGaussPdf z * z := by ext z; ring
            rw [heq]; exact (integrable_stdGaussPdf.const_mul w).add
              (integrable_stdGaussPdf_mul_pow 1 |>.congr (Filter.Eventually.of_forall fun z => by simp))
          have hle : ∫ z : ℝ, stdGaussPdf z * (w + 1 * z) ≤ ∫ z : ℝ, stdGaussPdf z * |w + 1 * z| :=
            integral_mono hlin_int hint (fun z => mul_le_mul_of_nonneg_left (le_abs_self _) (stdGaussPdf_nonneg z))
          have hval : ∫ z : ℝ, stdGaussPdf z * (w + 1 * z) = w := by
            have heq : (fun z : ℝ => stdGaussPdf z * (w + 1 * z)) =
                fun z => w * stdGaussPdf z + stdGaussPdf z * z := by ext z; ring
            rw [heq, integral_add (integrable_stdGaussPdf.const_mul w)
              (integrable_stdGaussPdf_mul_pow 1 |>.congr (Filter.Eventually.of_forall fun z => by simp)),
              integral_const_mul, integral_stdGaussPdf, integral_stdGaussPdf_mul_id]; ring
          linarith
        rw [gaussAbsExpect_one] at hge
        nlinarith
      · rw [if_neg hb0]
        have hb_pos : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
        -- `w * M + b = E[g(X) * (ε₀ w X_{i₀} + b⁻¹ ∑_{i ≠ i₀} a_i X_i)] ≤ E|w X_{i₀} + T|`
        let ε₀ : ℝ := if 0 ≤ deg1Coeff g i₀ then 1 else -1
        have hε₀_mul : ε₀ * deg1Coeff g i₀ = M := by
          rw [hM_eq]; dsimp [ε₀]; split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · rw [abs_of_neg (not_le.mp h)]; ring
        let t_all : Fin m → ℝ := fun i => if i = i₀ then w * ε₀ else deg1Coeff g i / b
        have hcorr : expect (fun x : BoolCube m => g x * ∑ i : Fin m, t_all i * bitSign (x i)) = w * M + b := by
          simp_rw [Finset.mul_sum]; rw [expect_sum]
          have hterm : ∀ i : Fin m, expect (fun x : BoolCube m => g x * (t_all i * bitSign (x i))) =
              t_all i * deg1Coeff g i := fun i => by
            have h1 : (fun x : BoolCube m => g x * (t_all i * bitSign (x i))) =
                fun x => t_all i * (g x * bitSign (x i)) := by ext x; ring
            rw [h1, expect_mul_left]; unfold deg1Coeff fourierCoeff chi
            simp only [Finset.prod_singleton]
          simp_rw [hterm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h0 : t_all i₀ * deg1Coeff g i₀ = w * M := by
            simp only [t_all, if_pos rfl]; rw [mul_assoc, hε₀_mul]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, t_all i * deg1Coeff g i = b := by
            have heq : ∑ i ∈ Finset.univ.erase i₀, t_all i * deg1Coeff g i =
                (∑ i ∈ Finset.univ.erase i₀, (deg1Coeff g i) ^ 2) / b := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi => ?_
              simp only [t_all, if_neg (Finset.mem_erase.mp hi).1]; ring
            rw [heq, ← hW1_split, ← hb2, sq, mul_div_cancel_right₀ b hb_pos.ne']
          linarith
        have hle_abs : w * M + b ≤ expect (fun x : BoolCube m => |∑ i : Fin m, t_all i * bitSign (x i)|) := by
          rw [← hcorr]
          exact expect_mono fun x => by
            rcases hg.1 x with hm1 | h1
            · rw [hm1]; linarith [neg_le_abs (∑ i : Fin m, t_all i * bitSign (x i))]
            · rw [h1, one_mul]; exact le_abs_self _
        -- Now isolate coordinate `i₀` and apply `lindeberg_swap_abs` to the remaining `m - 1` coordinates
        -- Let `m' = m - 1` via `i₀.succAbove`
        cases m with
        | zero => omega
        | succ m' =>
          let e_idx : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.swap i₀ 0
          let t_tail : Fin m' → ℝ := fun j => deg1Coeff g (e_idx.symm j.succ) / b
          have ht_tail_sq : ∑ j : Fin m', t_tail j ^ 2 = 1 := by
            have hsum_all : ∑ i : Fin (m' + 1), (if i = i₀ then 0 else (deg1Coeff g i / b) ^ 2) = 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), if_pos rfl, zero_add]
              have heq : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then 0 else (deg1Coeff g i / b) ^ 2) =
                  (∑ i ∈ Finset.univ.erase i₀, (deg1Coeff g i) ^ 2) / b ^ 2 := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi => ?_
                rw [if_neg (Finset.mem_erase.mp hi).1, div_pow]
              rw [heq, ← hW1_split, ← hb2, div_self (sq_pos_of_pos hb_pos).ne']
            rw [← Equiv.sum_comp e_idx.symm, Fin.sum_univ_succ] at hsum_all
            have h0 : e_idx.symm 0 = i₀ := by simp [e_idx]
            rw [if_pos h0, zero_add] at hsum_all
            rw [← hsum_all]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hne : e_idx.symm j.succ ≠ i₀ := by
              intro heq; have := e_idx.symm.injective (heq.trans h0.symm); exact Fin.succ_ne_zero j this
            rw [if_neg hne]
          have ht_tail_4 : ∑ j : Fin m', t_tail j ^ 4 ≤ (η / b) ^ 2 := by
            have hle_η : ∀ j : Fin m', |t_tail j| ≤ η / b := fun j => by
              dsimp [t_tail]; rw [abs_div, abs_of_pos hb_pos]
              apply div_le_div_of_nonneg_right _ hb_pos.le
              have hne : e_idx.symm j.succ ≠ i₀ := by
                intro heq; have h0 : e_idx.symm 0 = i₀ := by simp [e_idx]
                exact Fin.succ_ne_zero j (e_idx.symm.injective (heq.trans h0.symm))
              have hmem : (e_idx.symm j.succ, i₀) ∈ (Finset.univ : Finset (Fin (m' + 1))).offDiag := by
                simp [hne]
              have hne_off : (Finset.univ : Finset (Fin (m' + 1))).offDiag.Nonempty := ⟨_, hmem⟩
              have hle_sup : min |deg1Coeff g (e_idx.symm j.succ)| |deg1Coeff g i₀| ≤ η := by
                dsimp [η]; unfold secondMaxAbs; rw [dif_pos hne_off]
                exact Finset.le_sup' (f := fun p : Fin (m' + 1) × Fin (m' + 1) =>
                  min |deg1Coeff g p.1| |deg1Coeff g p.2|) hmem
              have hmin : min |deg1Coeff g (e_idx.symm j.succ)| |deg1Coeff g i₀| =
                  |deg1Coeff g (e_idx.symm j.succ)| := by
                apply min_eq_left
                rw [← hM_eq]; exact Finset.le_sup' (f := fun i => |deg1Coeff g i|) (Finset.mem_univ _)
              rw [hmin] at hle_sup; exact hle_sup
            calc ∑ j : Fin m', t_tail j ^ 4
                = ∑ j : Fin m', |t_tail j| ^ 2 * t_tail j ^ 2 := Finset.sum_congr rfl fun j _ => by rw [sq_abs]; ring
              _ ≤ ∑ j : Fin m', (η / b) ^ 2 * t_tail j ^ 2 :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (abs_nonneg _) (hle_η j) 2) (sq_nonneg _)
              _ = (η / b) ^ 2 * ∑ j : Fin m', t_tail j ^ 2 := (Finset.mul_sum _ _ _).symm
              _ = (η / b) ^ 2 := by rw [ht_tail_sq, mul_one]
          -- Split `expect` on `BoolCube (m' + 1)` over `x i₀` and `y : BoolCube m'`
          have hexp_eq : expect (fun x : BoolCube (m' + 1) => |∑ i : Fin (m' + 1), t_all i * bitSign (x i)|) =
              expect (fun y : BoolCube m' => |w + ∑ j : Fin m', t_tail j * bitSign (y j)|) := by
            let ec : Bool × BoolCube m' ≃ BoolCube (m' + 1) :=
              { toFun := fun p i => (Fin.cons p.1 p.2 : BoolCube (m' + 1)) (e_idx i)
                invFun := fun x => (x i₀, fun j => x (e_idx.symm j.succ))
                left_inv := fun p => by
                  ext
                  · simp [e_idx]
                  · simp [e_idx]
                right_inv := fun x => by
                  ext i
                  by_cases hi : i = i₀
                  · subst hi; simp [e_idx]
                  · have hne0 : e_idx i ≠ 0 := by
                      intro h0; exact hi (e_idx.injective (h0.trans (by simp [e_idx])))
                    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
                    dsimp only
                    rw [← hj]; simp only [Fin.cons_succ]
                    have : e_idx.symm j.succ = i := by rw [hj]; simp
                    rw [this] }
            unfold expect
            rw [pow_succ, mul_inv, ← Equiv.sum_comp ec, Fintype.sum_prod_type, Fintype.sum_bool]
            have hsum_ec : ∀ (b0 : Bool) (y : BoolCube m'),
                ∑ i : Fin (m' + 1), t_all i * bitSign (ec (b0, y) i) =
                w * (ε₀ * bitSign b0) + ∑ j : Fin m', t_tail j * bitSign (y j) := fun b0 y => by
              rw [← Equiv.sum_comp e_idx.symm, Fin.sum_univ_succ]
              have h0 : e_idx.symm 0 = i₀ := by simp [e_idx]
              have hterm0 : t_all (e_idx.symm 0) * bitSign (ec (b0, y) (e_idx.symm 0)) = w * (ε₀ * bitSign b0) := by
                have hec0 : ec (b0, y) (e_idx.symm 0) = b0 := by dsimp [ec]; simp
                rw [hec0, h0]; simp only [t_all, if_pos rfl]; ring
              rw [hterm0]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : e_idx.symm j.succ ≠ i₀ := by
                intro heq; exact Fin.succ_ne_zero j (e_idx.symm.injective (heq.trans h0.symm))
              have hecj : ec (b0, y) (e_idx.symm j.succ) = y j := by dsimp [ec]; simp
              rw [hecj]; simp only [t_all, if_neg hne, t_tail]
            simp_rw [hsum_ec]
            -- Both `b0 = true` and `b0 = false` give the same sum over `y` (flip `y → !y` when `ε₀ * bitSign b0 = -1`)
            have hflip : ∀ (s : ℝ), s = 1 ∨ s = -1 →
                ∑ y : BoolCube m', |w * s + ∑ j : Fin m', t_tail j * bitSign (y j)| =
                ∑ y : BoolCube m', |w + ∑ j : Fin m', t_tail j * bitSign (y j)| := fun s hs => by
              rcases hs with rfl | rfl
              · simp
              · let eneg : BoolCube m' ≃ BoolCube m' :=
                  { toFun := fun y j => !y j
                    invFun := fun y j => !y j
                    left_inv := fun y => by ext j; simp
                    right_inv := fun y => by ext j; simp }
                rw [← Equiv.sum_comp eneg]
                refine Finset.sum_congr rfl fun y _ => ?_
                have hneg : w * (-1) + ∑ j : Fin m', t_tail j * bitSign (!y j) =
                    -(w + ∑ j : Fin m', t_tail j * bitSign (y j)) := by
                  rw [neg_add, ← Finset.sum_neg_distrib]; congr 1
                  · ring
                  · refine Finset.sum_congr rfl fun j _ => ?_; cases y j <;> simp [bitSign]
                dsimp [eneg]; rw [hneg, abs_neg]
            have hs1 : ε₀ * bitSign true = 1 ∨ ε₀ * bitSign true = -1 := by
              dsimp [ε₀, bitSign]; split_ifs <;> norm_num
            have hs2 : ε₀ * bitSign false = 1 ∨ ε₀ * bitSign false = -1 := by
              dsimp [ε₀, bitSign]; split_ifs <;> norm_num
            rw [hflip _ hs1, hflip _ hs2]; ring
          have hswap := (abs_le.mp (lindeberg_swap_abs hδ t_tail w)).2
          rw [ht_tail_sq, Real.sqrt_one, gaussAbsExpect_one] at hswap
          rw [hexp_eq] at hle_abs
          have hrem : (1 / 2 : ℝ) * δ⁻¹ ^ 3 * ∑ j : Fin m', t_tail j ^ 4 ≤
              (1 / 2 : ℝ) * δ⁻¹ ^ 3 * (η / b) ^ 2 :=
            mul_le_mul_of_nonneg_left ht_tail_4 (by positivity)
          linarith
    exact ⟨⟨hM_nn, hM_le1, Real.sqrt_nonneg _, by linarith⟩, hsum_le, hlin⟩
  -- For any `a ∈ [0, 1]` and `b ∈ [0, 1]` satisfying `∀ w ≥ 0, w * a + b ≤ w * (2 Φ(w) - 1) + 2 φ(w)`,
  -- we have `log cosh(c a) + c^2 b^2 / 2 ≤ max(log cosh c, c^2 / π)`, strict when `a ∈ (0, 1)`.
  have hlim_ineq : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b →
      (∀ w ≥ 0, w * a + b ≤ w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w) →
      Real.log (Real.cosh (c * a)) + c ^ 2 * b ^ 2 / 2 ≤ max (Real.log (Real.cosh c)) (c ^ 2 / Real.pi) ∧
      (0 < a → a < 1 →
        Real.log (Real.cosh (c * a)) + c ^ 2 * b ^ 2 / 2 < max (Real.log (Real.cosh c)) (c ^ 2 / Real.pi)) := by
    intro a b ha0 ha1 hb0 hdom
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have hb_eq0 : b = 0 := by
        -- Letting `w → ∞`, `2 * stdGaussPdf w → 0` and `2 * stdGaussCdf w - 1 ≤ 1`, so `b ≤ 2 * stdGaussPdf w → 0`
        have hle_pdf : ∀ w ≥ 0, b ≤ 2 * stdGaussPdf w := fun w hw => by
          have hcdf_le1 : stdGaussCdf w ≤ 1 := by
            unfold stdGaussCdf
            calc ∫ z in Set.Iic w, stdGaussPdf z
                ≤ ∫ z : ℝ, stdGaussPdf z :=
                  setIntegral_le_integral integrable_stdGaussPdf (Filter.Eventually.of_forall stdGaussPdf_nonneg)
              _ = 1 := integral_stdGaussPdf
          have := hdom w hw
          nlinarith
        have hpdf0 : Filter.Tendsto (fun w : ℝ => 2 * stdGaussPdf w) Filter.atTop (nhds 0) := by
          have h := (tendsto_pow_mul_exp_neg_half_sq_atTop 0).const_mul (2 * (Real.sqrt (2 * Real.pi))⁻¹)
          simp only [mul_zero] at h
          exact h.congr (fun w => by unfold stdGaussPdf; simp; ring)
        have hle0 : b ≤ 0 := ge_of_tendsto hpdf0 (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with w hw; exact hle_pdf w hw)
        linarith
      subst hb_eq0
      simp only [mul_one, sq, mul_zero, zero_div, add_zero]
      exact ⟨le_max_left _ _, fun _ h => (lt_irrefl 1 h).elim⟩
    · have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1
      -- Find unique `w ≥ 0` with `2 * stdGaussCdf w - 1 = a` via IVT
      have hex_w : ∃ w ≥ 0, 2 * stdGaussCdf w - 1 = a := by
        have hcont : Continuous (fun u : ℝ => 2 * stdGaussCdf u - 1) :=
          Differentiable.continuous fun u => (((hasDerivAt_stdGaussCdf u).const_mul 2).sub_const 1).differentiableAt
        have htend : Filter.Tendsto (fun u : ℝ => 2 * stdGaussCdf u - 1) Filter.atTop (nhds 1) := by
          convert (tendsto_stdGaussCdf_atTop.const_mul 2).sub_const 1 using 1; norm_num
        -- Use `Filter.Tendsto.eventually` to pick `W ≥ 0` with `2 * stdGaussCdf W - 1 > a`
        have hev : ∀ᶠ u in Filter.atTop, a < 2 * stdGaussCdf u - 1 :=
          htend.eventually (Ioi_mem_nhds ha_lt1)
        obtain ⟨W₀, hW₀⟩ := Filter.eventually_atTop.mp hev
        let W1 := max W₀ 0
        have hW1_gt : a < 2 * stdGaussCdf W1 - 1 := hW₀ W1 (le_max_left _ _)
        have hmem : a ∈ Set.Icc (2 * stdGaussCdf 0 - 1) (2 * stdGaussCdf W1 - 1) := by
          rw [stdGaussCdf_zero]; exact ⟨by linarith, hW1_gt.le⟩
        obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (le_max_right W₀ 0) hcont.continuousOn hmem
        exact ⟨w, hw_mem.1, hw_eq⟩
      obtain ⟨w, hw0, hw_eq⟩ := hex_w
      have hb_le : b ≤ 2 * stdGaussPdf w := by
        have := hdom w hw0; rw [hw_eq] at this; linarith
      have hH_ge : Real.log (Real.cosh (c * a)) + c ^ 2 * b ^ 2 / 2 ≤
          Real.log (Real.cosh (c * (2 * stdGaussCdf w - 1))) + (c ^ 2 / Real.pi) * Real.exp (-(w ^ 2)) := by
        rw [hw_eq]
        have hb2_le : b ^ 2 ≤ 4 * stdGaussPdf w ^ 2 := by nlinarith
        have hpdf_sq : 2 * stdGaussPdf w ^ 2 = (1 / Real.pi) * Real.exp (-(w ^ 2)) := by
          unfold stdGaussPdf
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
          have hexp : (2 : ℕ) * (-(w ^ 2) / 2) = -(w ^ 2) := by push_cast; ring
          rw [hexp]; field_simp [Real.pi_pos.ne']
        have hterm : c ^ 2 * b ^ 2 / 2 ≤ (c ^ 2 / Real.pi) * Real.exp (-(w ^ 2)) := by
          have : c ^ 2 * (4 * stdGaussPdf w ^ 2) / 2 = c ^ 2 * (2 * stdGaussPdf w ^ 2) := by ring
          rw [hpdf_sq] at this
          have h1 : c ^ 2 * b ^ 2 / 2 ≤ c ^ 2 * (4 * stdGaussPdf w ^ 2) / 2 := by nlinarith
          linarith [show c ^ 2 * ((1 / Real.pi) * Real.exp (-(w ^ 2))) = (c ^ 2 / Real.pi) * Real.exp (-(w ^ 2)) by ring]
        linarith
      by_cases hw_pos : 0 < w
      · have hlt := single_weight_H_lt_max hc hw_pos
        exact ⟨le_trans hH_ge hlt.le, fun _ _ => lt_of_le_of_lt hH_ge hlt⟩
      · have hw_zero : w = 0 := le_antisymm (not_lt.mp hw_pos) hw0
        subst hw_zero
        have ha_zero : a = 0 := by rw [← hw_eq, stdGaussCdf_zero]; ring
        rw [hw_eq, ha_zero] at hH_ge
        rw [ha_zero]
        simp only [mul_zero, Real.cosh_zero, Real.log_one, zero_add] at hH_ge ⊢
        have hexp0 : Real.exp (-(0 : ℝ) ^ 2) = 1 := by norm_num
        rw [hexp0, mul_one] at hH_ge
        exact ⟨le_trans hH_ge (le_max_right _ _), fun hpos _ => by linarith⟩
  -- Use compactness of `[0, 1] × [0, 1]` to pass from `limsup` to a convergent subsequence `(M_k, b_k) → (a, b)`
  let M_seq : ℕ → ℝ := fun k => Finset.sup' Finset.univ
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hn k))) (fun i => |deg1Coeff (f k) i|)
  let b_seq : ℕ → ℝ := fun k => Real.sqrt (W1 (f k) - (M_seq k) ^ 2)
  have hval_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop val :=
    ⟨c ^ 2 / 2, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k : ℕ => sum_log_cosh_le_half_sq (hf k) c)⟩
  have hval_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop val :=
    ⟨0, fun a ha => by
      obtain ⟨k, hk⟩ := (Filter.eventually_map.mp ha).exists
      exact le_trans (sum_log_cosh_nonneg (f k) c) hk⟩
  -- Subsequence achieving `L = limsup val`
  have hsubseq : ∀ (L : ℝ), L = Filter.limsup val Filter.atTop →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (val ∘ φ) Filter.atTop (nhds L) ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧
          Filter.Tendsto (M_seq ∘ φ) Filter.atTop (nhds a) ∧
          Filter.Tendsto (b_seq ∘ φ) Filter.atTop (nhds b) ∧
          (∀ w ≥ 0, w * a + b ≤ w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w) ∧
          L ≤ Real.log (Real.cosh (c * a)) + c ^ 2 * b ^ 2 / 2 := by
    intro L hL
    have hex_near : ∀ (m N : ℕ), ∃ k ≥ N, |val k - L| < 1 / ((m : ℝ) + 1) := by
      intro m N
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hev : ∀ᶠ k in Filter.atTop, val k < L + 1 / ((m : ℝ) + 1) :=
        Filter.eventually_lt_of_limsup_lt (by rw [← hL]; linarith) hval_bdd
      have hfreq : ∃ᶠ k in Filter.atTop, L - 1 / ((m : ℝ) + 1) < val k :=
        Filter.frequently_lt_of_lt_limsup hval_cobdd (by rw [← hL]; linarith)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨k, hk_ge, hk_gt⟩ := Filter.frequently_atTop.mp hfreq (max M N)
      exact ⟨k, le_trans (le_max_right M N) hk_ge,
        abs_lt.mpr ⟨by linarith, by linarith [hM k (le_trans (le_max_left M N) hk_ge)]⟩⟩
    choose next_k hnext_ge hnext_lt using hex_near
    let φ₁ : ℕ → ℕ := Nat.rec (next_k 0 0) (fun m prev => next_k (m + 1) (prev + 1))
    have hφ₁_mono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun m => by
      change φ₁ m < next_k (m + 1) (φ₁ m + 1)
      exact Nat.lt_of_succ_le (hnext_ge (m + 1) (φ₁ m + 1))
    have hφ₁_bound : ∀ m : ℕ, |val (φ₁ m) - L| < 1 / ((m : ℝ) + 1) := fun m => by
      cases m with
      | zero => exact hnext_lt 0 0
      | succ m => exact hnext_lt (m + 1) (φ₁ m + 1)
    have hφ₁_tend : Filter.Tendsto (val ∘ φ₁) Filter.atTop (nhds L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, fun m hm => ?_⟩
      rw [Function.comp_apply, Real.dist_eq]
      have h1 : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hM' : 1 < ε * (M : ℝ) := by rw [div_lt_iff₀ hε] at hM; linarith
        have hm' : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
        nlinarith
      exact lt_trans (hφ₁_bound m) h1
    -- Extract further subsequence where `(M_seq ∘ φ₁, b_seq ∘ φ₁) ∈ [0, 1] × [0, 1]` converges
    have hmem : ∀ k, (M_seq (φ₁ k), b_seq (φ₁ k)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun k => by
      have hb := (hstep_bound (n (φ₁ k)) (hn (φ₁ k)) (f (φ₁ k)) (hf (φ₁ k))).1
      exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, by nlinarith [hb.2.2.2, sq_nonneg (M_seq (φ₁ k)), sq_nonneg (b_seq (φ₁ k))]⟩⟩
    obtain ⟨⟨a, b⟩, hab_mem, φ₂, hφ₂_mono, hφ₂_tend⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
    let φ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
    have hval_tend : Filter.Tendsto (val ∘ φ) Filter.atTop (nhds L) :=
      hφ₁_tend.comp hφ₂_mono.tendsto_atTop
    have hM_tend : Filter.Tendsto (M_seq ∘ φ) Filter.atTop (nhds a) :=
      (continuous_fst.tendsto (a, b)).comp hφ₂_tend
    have hb_tend : Filter.Tendsto (b_seq ∘ φ) Filter.atTop (nhds b) :=
      (continuous_snd.tendsto (a, b)).comp hφ₂_tend
    have hη_tend : Filter.Tendsto (fun k => secondMaxAbs (deg1Coeff (f (φ k)))) Filter.atTop (nhds 0) :=
      hsec.comp hφ_mono.tendsto_atTop
    have hdom : ∀ w ≥ 0, w * a + b ≤ w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w := by
      intro w hw
      by_cases hb0 : b = 0
      · subst hb0
        have hge : w ≤ gaussAbsExpect w 1 := by
          unfold gaussAbsExpect
          have hint := integrable_stdGaussPdf_mul_of_linear_growth continuous_abs (C := 1) (by norm_num)
            (fun x => by rw [abs_abs]; linarith) w 1
          have hlin_int : Integrable (fun z : ℝ => stdGaussPdf z * (w + 1 * z)) := by
            have heq : (fun z : ℝ => stdGaussPdf z * (w + 1 * z)) =
                fun z => w * stdGaussPdf z + stdGaussPdf z * z := by ext z; ring
            rw [heq]; exact (integrable_stdGaussPdf.const_mul w).add
              (integrable_stdGaussPdf_mul_pow 1 |>.congr (Filter.Eventually.of_forall fun z => by simp))
          have hle : ∫ z : ℝ, stdGaussPdf z * (w + 1 * z) ≤ ∫ z : ℝ, stdGaussPdf z * |w + 1 * z| :=
            integral_mono hlin_int hint (fun z => mul_le_mul_of_nonneg_left (le_abs_self _) (stdGaussPdf_nonneg z))
          have hval : ∫ z : ℝ, stdGaussPdf z * (w + 1 * z) = w := by
            have heq : (fun z : ℝ => stdGaussPdf z * (w + 1 * z)) =
                fun z => w * stdGaussPdf z + stdGaussPdf z * z := by ext z; ring
            rw [heq, integral_add (integrable_stdGaussPdf.const_mul w)
              (integrable_stdGaussPdf_mul_pow 1 |>.congr (Filter.Eventually.of_forall fun z => by simp)),
              integral_const_mul, integral_stdGaussPdf, integral_stdGaussPdf_mul_id]; ring
          linarith
        rw [gaussAbsExpect_one] at hge
        nlinarith [hab_mem.1.2]
      · have hb_pos : 0 < b := lt_of_le_of_ne hab_mem.2.1 (Ne.symm hb0)
        -- For every δ > 0, `w * a + b ≤ w * (2 Φ(w) - 1) + 2 φ(w) + δ`
        suffices hδ : ∀ δ > 0, w * a + b ≤ w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w + δ by
          by_contra hgt; push Not at hgt
          have := hδ ((w * a + b - (w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w)) / 2) (by linarith)
          linarith
        intro δ hδ
        have hLHS_tend : Filter.Tendsto (fun k => w * M_seq (φ k) + b_seq (φ k)) Filter.atTop (nhds (w * a + b)) :=
          (hM_tend.const_mul w).add hb_tend
        have hRHS_tend : Filter.Tendsto (fun k => w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w +
            δ + (1 / 2 : ℝ) * δ⁻¹ ^ 3 * (secondMaxAbs (deg1Coeff (f (φ k))) / b_seq (φ k)) ^ 2)
            Filter.atTop (nhds (w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w + δ)) := by
          have hdiv : Filter.Tendsto (fun k => secondMaxAbs (deg1Coeff (f (φ k))) / b_seq (φ k))
              Filter.atTop (nhds (0 / b)) := hη_tend.div hb_tend hb_pos.ne'
          simp only [zero_div] at hdiv
          have hrem : Filter.Tendsto (fun k => (1 / 2 : ℝ) * δ⁻¹ ^ 3 * (secondMaxAbs (deg1Coeff (f (φ k))) / b_seq (φ k)) ^ 2)
              Filter.atTop (nhds 0) := by
            have h := (hdiv.pow 2).const_mul ((1 / 2 : ℝ) * δ⁻¹ ^ 3)
            simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using h
          simpa [add_assoc] using hrem.const_add (w * (2 * stdGaussCdf w - 1) + 2 * stdGaussPdf w + δ)
        have hev_pos : ∀ᶠ k in Filter.atTop, b_seq (φ k) ≠ 0 :=
          (hb_tend.eventually (Ioi_mem_nhds hb_pos)).mono fun k hk => hk.ne'
        refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (hev_pos.mono fun k hk => ?_)
        have hbd := (hstep_bound (n (φ k)) (hn (φ k)) (f (φ k)) (hf (φ k))).2.2 w hw δ hδ
        rw [if_neg hk] at hbd; linarith
    have hL_le : L ≤ Real.log (Real.cosh (c * a)) + c ^ 2 * b ^ 2 / 2 := by
      have hRHS_tend : Filter.Tendsto (fun k => Real.log (Real.cosh (c * M_seq (φ k))) + c ^ 2 * (b_seq (φ k)) ^ 2 / 2)
          Filter.atTop (nhds (Real.log (Real.cosh (c * a)) + c ^ 2 * b ^ 2 / 2)) :=
        (((Real.continuousAt_log (Real.cosh_pos _).ne').comp Real.continuous_cosh.continuousAt).tendsto.comp
          (hM_tend.const_mul c)).add (((hb_tend.pow 2).const_mul (c ^ 2)).div_const 2)
      refine le_of_tendsto_of_tendsto hval_tend hRHS_tend (Filter.Eventually.of_forall fun k => ?_)
      exact (hstep_bound (n (φ k)) (hn (φ k)) (f (φ k)) (hf (φ k))).2.1
    exact ⟨φ, hφ_mono, hval_tend, a, b, hab_mem.1.1, hab_mem.1.2, hab_mem.2.1, hM_tend, hb_tend, hdom, hL_le⟩
  constructor
  · obtain ⟨_, _, _, a, b, ha0, ha1, hb0, _, _, hdom, hL_le⟩ := hsubseq _ rfl
    exact le_trans hL_le (hlim_ineq a b ha0 ha1 hb0 hdom).1
  · intro a ha hM_tend_a
    obtain ⟨φ, hφ_mono, _, a', b, ha0, ha1, hb0, hM_tend_a', _, hdom, hL_le⟩ := hsubseq _ rfl
    have ha_eq : a' = a := tendsto_nhds_unique hM_tend_a' (hM_tend_a.comp hφ_mono.tendsto_atTop)
    subst ha_eq
    exact lt_of_le_of_lt hL_le ((hlim_ineq a' b ha0 ha1 hb0 hdom).2 ha.1 ha.2)

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
