import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Section III: Global Supporting-Line Theorem at ρ = 1

Formalizes:
- **Lemma 1** (`lem:g_monotone`): monotonicity of the `q`-eliminating Hölder weight `g(α)`
  as a function of `t = |1 - 2α| ∈ [0, 1]`.
- **Lemma 2** (`lem:hu_monotone`): comonotonicity of `h_u(α) = (α^r + (1-α)^r) g(α)^{-1/(s-1)}`
  via the exact hyperbolic identity.
- **Theorem 1** (`thm:supporting_line`): two-stage global supporting-line inequality
  `A_W(ρ) ≤ a_z + (ρ - 1) - (1 + ρ) E_{Q_Y^*}[log₂(α^{2/(1+ρ)} + (1-α)^{2/(1+ρ)})] ≤ a_z + (ρ - 1) t_W^*`,
  strict outer inequality for all `ρ ∈ [0, ∞) \ {1}`, and differentiability `HasDerivAt (AW W) (tWStar W) 1`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real Filter Topology
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-! ### Lemma 1: Monotonicity of the Hölder Weight `g` -/

/-- The `q`-eliminating Hölder weight `g(α)` on `[0, 1]` for `r ∈ (0, 2) \ {1}`. -/
def gWeight (r α : ℝ) : ℝ :=
  if α = 1 / 2 then (2 : ℝ) ^ (r - 1) / r
  else (2 * α - 1) / (α ^ r - (1 - α) ^ r)

/-- Auxiliary function `φ_g(r, t) = ((1 + t)^r - (1 - t)^r) / t` for `t ∈ (0, 1]`, `2 r` at `t = 0`. -/
def phiG (r t : ℝ) : ℝ :=
  if t = 0 then 2 * r else ((1 + t) ^ r - (1 - t) ^ r) / t

lemma gWeight_symm (r α : ℝ) : gWeight r (1 - α) = gWeight r α := by
  unfold gWeight
  by_cases h : α = 1 / 2
  · have h1 : 1 - α = 1 / 2 := by linarith
    rw [if_pos h1, if_pos h]
  · have h1 : 1 - α ≠ 1 / 2 := by intro heq; exact h (by linarith)
    simp only [h, h1, ↓reduceIte, sub_sub_cancel]
    have hnum : 2 * (1 - α) - 1 = -(2 * α - 1) := by ring
    have hden : (1 - α) ^ r - α ^ r = -(α ^ r - (1 - α) ^ r) := by ring
    rw [hnum, hden, neg_div_neg_eq]

lemma gWeight_pos {r α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : 0 < gWeight r α := by
  unfold gWeight
  split_ifs with h
  · positivity
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hnum : 2 * α - 1 < 0 := by linarith
      have hden : α ^ r - (1 - α) ^ r < 0 := sub_neg.mpr (Real.rpow_lt_rpow hα0 (by linarith) hr)
      exact div_pos_of_neg_of_neg hnum hden
    · have hnum : 0 < 2 * α - 1 := by linarith
      have hden : 0 < α ^ r - (1 - α) ^ r := sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) hr)
      exact div_pos hnum hden

lemma gWeight_mul_diff {r α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    gWeight r α * (α ^ r - (1 - α) ^ r) = 2 * α - 1 := by
  unfold gWeight
  split_ifs with h
  · subst h; norm_num
  · have hden : α ^ r - (1 - α) ^ r ≠ 0 := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact ne_of_lt (sub_neg.mpr (Real.rpow_lt_rpow hα0 (by linarith) hr))
      · exact ne_of_gt (sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) hr))
    exact div_mul_cancel₀ _ hden

lemma gWeight_eval_t {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gWeight r ((1 - t) / 2) = (2 : ℝ) ^ r / phiG r t := by
  unfold gWeight phiG
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp only [sub_zero, ↓reduceIte]
    have h2 : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
    rw [h2]
    field_simp [ne_of_gt hr]
  · have hne : (1 - t) / 2 ≠ 1 / 2 := by intro h; linarith
    have htne : t ≠ 0 := ne_of_gt ht0'
    simp only [hne, htne, ↓reduceIte]
    have h1 : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
    rw [h1, Real.div_rpow (by linarith) (by norm_num), Real.div_rpow (by linarith) (by norm_num)]
    have h2r : (2 : ℝ) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos zero_lt_two r)
    have hdiff : (1 + t) ^ r - (1 - t) ^ r ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) hr))
    have hdiff' : (1 - t) ^ r - (1 + t) ^ r ≠ 0 := by intro h; exact hdiff (by linarith)
    have hnum : 2 * ((1 - t) / 2) - 1 = -t := by ring
    rw [hnum, ← sub_div]
    field_simp [h2r, hdiff, hdiff', htne]
    ring

lemma phiG_pos {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < phiG r t := by
  unfold phiG
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [hr]
  · rw [if_neg (ne_of_gt ht0')]
    exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) hr)) ht0'

lemma continuousOn_phiG {r : ℝ} (hr : 0 < r) : ContinuousOn (phiG r) (Set.Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0'
  · -- Continuity at `t = 0` via derivative of `((1+t)^r - (1-t)^r)` at `0`
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) ^ r) r 0 := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id 0).const_add 1
      have h := hadd.rpow_const (p := r) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
      refine h.congr_deriv ?_; norm_num
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ r) (-r) 0 := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := (hasDerivAt_id 0).const_sub 1
      have h := hsub.rpow_const (p := r) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
      refine h.congr_deriv ?_; norm_num
    have hsub := hd1.sub hd2
    have hlim : Tendsto (fun x : ℝ => ((1 + x) ^ r - (1 - x) ^ r) / x) (𝓝[≠] 0) (𝓝 (2 * r)) := by
      have := hsub.tendsto_slope_zero
      simpa [sub_neg_eq_add, two_mul, smul_eq_mul, div_eq_inv_mul] using this
    rw [ContinuousWithinAt, phiG, if_pos rfl]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    refine ⟨δ, hδ, fun x _ hx => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [phiG, hε]
    · simp only [phiG, hx0, ↓reduceIte]
      exact hball hx0 hx
  · -- Continuity at `t ∈ (0, 1]`
    have hcont : ContinuousWithinAt (fun x : ℝ => ((1 + x) ^ r - (1 - x) ^ r) / x) (Set.Icc 0 1) t := by
      refine ContinuousWithinAt.div ?_ continuousWithinAt_id (ne_of_gt ht0')
      refine ContinuousWithinAt.sub ?_ ?_
      · exact ((continuous_const.add continuous_id).continuousWithinAt).rpow_const
          (Or.inr hr.le)
      · exact ((continuous_const.sub continuous_id).continuousWithinAt).rpow_const
          (Or.inr hr.le)
    refine hcont.congr_of_eventuallyEq ?_ (by simp [phiG, ne_of_gt ht0'])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht0')] with x hx
    simp [phiG, ne_of_gt (Set.mem_Ioi.mp hx)]

/-- Numerator of `d/dt phiG(r, t)` on `(0, 1)`. -/
def phiGNum (r t : ℝ) : ℝ :=
  t * r * ((1 + t) ^ (r - 1) + (1 - t) ^ (r - 1)) - ((1 + t) ^ r - (1 - t) ^ r)

lemma hasDerivAt_phiGNum {r t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (phiGNum r) (t * r * (r - 1) * ((1 + t) ^ (r - 2) - (1 - t) ^ (r - 2))) t := by
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hp1 : HasDerivAt (fun x => (1 + x) ^ (r - 1)) ((r - 1) * (1 + t) ^ (r - 2)) t := by
    have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := r - 1) (Or.inl h1p)
    refine h.congr_deriv ?_; dsimp only [id]; rw [show r - 1 - 1 = r - 2 by ring]; ring
  have hm1 : HasDerivAt (fun x => (1 - x) ^ (r - 1)) (-(r - 1) * (1 - t) ^ (r - 2)) t := by
    have h := ((hasDerivAt_id t).const_sub 1).rpow_const (p := r - 1) (Or.inl h1m)
    refine h.congr_deriv ?_; dsimp only [id]; rw [show r - 1 - 1 = r - 2 by ring]; ring
  have hp0 : HasDerivAt (fun x => (1 + x) ^ r) (r * (1 + t) ^ (r - 1)) t := by
    have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl h1p)
    refine h.congr_deriv ?_; dsimp only [id]; ring
  have hm0 : HasDerivAt (fun x => (1 - x) ^ r) (-r * (1 - t) ^ (r - 1)) t := by
    have h := ((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl h1m)
    refine h.congr_deriv ?_; dsimp only [id]; ring
  have hterm1 := ((hasDerivAt_id t).mul_const r).mul (hp1.add hm1)
  have hterm2 := hp0.sub hm0
  refine (hterm1.sub hterm2).congr_deriv ?_
  dsimp only [id, Pi.add_apply, Pi.sub_apply]
  ring

lemma hasDerivAt_phiG {r t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (phiG r) (phiGNum r t / t ^ 2) t := by
  have heq : phiG r =ᶠ[𝓝 t] fun x => ((1 + x) ^ r - (1 - x) ^ r) / x := by
    filter_upwards [Ioi_mem_nhds ht0] with x hx
    simp [phiG, ne_of_gt (Set.mem_Ioi.mp hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hp0 : HasDerivAt (fun x => (1 + x) ^ r) (r * (1 + t) ^ (r - 1)) t := by
    have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl h1p)
    refine h.congr_deriv ?_; dsimp only [id]; ring
  have hm0 : HasDerivAt (fun x => (1 - x) ^ r) (-r * (1 - t) ^ (r - 1)) t := by
    have h := ((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl h1m)
    refine h.congr_deriv ?_; dsimp only [id]; ring
  have hdiv := (hp0.sub hm0).div (hasDerivAt_id t) (ne_of_gt ht0)
  refine hdiv.congr_deriv ?_
  dsimp only [id, Pi.add_apply, Pi.sub_apply]
  unfold phiGNum
  ring

lemma phiGNum_sign {r t : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 < r → phiGNum r t < 0) ∧ (r < 1 → 0 < phiGNum r t) := by
  have hzero : phiGNum r 0 = 0 := by simp [phiGNum]
  have hcont : ContinuousOn (phiGNum r) (Set.Icc 0 t) := by
    unfold phiGNum
    refine ContinuousOn.sub ?_ ?_
    · refine ((continuousOn_id.mul continuousOn_const).mul ?_)
      refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).rpow_const (fun x hx => Or.inl (show 1 + x ≠ 0 by linarith [hx.1]))
      · exact (continuousOn_const.sub continuousOn_id).rpow_const (fun x hx => Or.inl (show 1 - x ≠ 0 by linarith [hx.2, ht1]))
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).rpow_const (fun x hx => Or.inl (show 1 + x ≠ 0 by linarith [hx.1]))
      · exact (continuousOn_const.sub continuousOn_id).rpow_const (fun x hx => Or.inl (show 1 - x ≠ 0 by linarith [hx.2, ht1]))
  constructor
  · intro hr1
    rw [← hzero]
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont ?_ ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_phiGNum hx.1 (lt_trans hx.2 ht1)).deriv]
    have hlt : (1 + x) ^ (r - 2) < (1 - x) ^ (r - 2) :=
      Real.rpow_lt_rpow_of_neg (by linarith [hx.2, ht1]) (by linarith [hx.1]) (by linarith)
    have hpos : 0 < x * r * (r - 1) := mul_pos (mul_pos hx.1 hr0) (sub_pos.mpr hr1)
    nlinarith
  · intro hr1
    rw [← hzero]
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont ?_ ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_phiGNum hx.1 (lt_trans hx.2 ht1)).deriv]
    have hlt : (1 + x) ^ (r - 2) < (1 - x) ^ (r - 2) :=
      Real.rpow_lt_rpow_of_neg (by linarith [hx.2, ht1]) (by linarith [hx.1]) (by linarith)
    have hneg : x * r * (r - 1) < 0 := mul_neg_of_pos_of_neg (mul_pos hx.1 hr0) (sub_neg.mpr hr1)
    nlinarith

/-- **Lemma 1 (`lem:g_monotone`):** As a function of `t = |1 - 2α| ∈ [0, 1]`,
    `t ↦ g((1 - t)/2)` is strictly increasing when `r ∈ (1, 2)` and strictly decreasing when `r ∈ (0, 1)`. -/
theorem lem_g_monotone {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    (1 < r → StrictMonoOn (fun t => gWeight r ((1 - t) / 2)) (Set.Icc 0 1)) ∧
    (r < 1 → StrictAntiOn (fun t => gWeight r ((1 - t) / 2)) (Set.Icc 0 1)) := by
  have hcont := continuousOn_phiG hr0
  constructor
  · intro hr1
    have hphi : StrictAntiOn (phiG r) (Set.Icc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_phiG hx.1 hx.2).deriv]
      exact div_neg_of_neg_of_pos ((phiGNum_sign hr0 hr2 hx.1 hx.2).1 hr1) (sq_pos_of_pos hx.1)
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only
    rw [gWeight_eval_t hr0 ht₁.1 ht₁.2, gWeight_eval_t hr0 ht₂.1 ht₂.2]
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos zero_lt_two r)
      (phiG_pos hr0 ht₂.1 ht₂.2) (hphi ht₁ ht₂ hlt)
  · intro hr1
    have hphi : StrictMonoOn (phiG r) (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_phiG hx.1 hx.2).deriv]
      exact div_pos ((phiGNum_sign hr0 hr2 hx.1 hx.2).2 hr1) (sq_pos_of_pos hx.1)
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only
    rw [gWeight_eval_t hr0 ht₁.1 ht₁.2, gWeight_eval_t hr0 ht₂.1 ht₂.2]
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos zero_lt_two r)
      (phiG_pos hr0 ht₁.1 ht₁.2) (hphi ht₁ ht₂ hlt)

/-! ### Lemma 2: Comonotonicity of `h_u` via Exact Hyperbolic Identity -/

/-- `u(α) = α^r + (1 - α)^r`. -/
def uWeight (r α : ℝ) : ℝ := α ^ r + (1 - α) ^ r

/-- `h_u(α) = u(α) * g(α)^{-1/(s-1)}` for `s > 1, s ≠ 2, r = 2/s`. -/
def huWeight (s α : ℝ) : ℝ :=
  uWeight (2 / s) α * (gWeight (2 / s) α) ^ (-(1 / (s - 1)))

lemma uWeight_symm (r α : ℝ) : uWeight r (1 - α) = uWeight r α := by
  unfold uWeight; rw [sub_sub_cancel, add_comm]

lemma huWeight_symm (s α : ℝ) : huWeight s (1 - α) = huWeight s α := by
  unfold huWeight; rw [uWeight_symm, gWeight_symm]

lemma uWeight_pos {r α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : 0 < uWeight r α := by
  unfold uWeight
  rcases eq_or_lt_of_le hα0 with rfl | hα0'
  · simp [Real.zero_rpow (ne_of_gt hr)]
  · have h1 : 0 < α ^ r := Real.rpow_pos_of_pos hα0' r
    have h2 : 0 ≤ (1 - α) ^ r := Real.rpow_nonneg (by linarith) r
    linarith

lemma huWeight_pos {s α : ℝ} (hs : 1 < s) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : 0 < huWeight s α := by
  unfold huWeight
  have hr : 0 < 2 / s := by positivity
  exact mul_pos (uWeight_pos hr hα0 hα1) (Real.rpow_pos_of_pos (gWeight_pos hr hα0 hα1) _)

/-- Exact hyperbolic identity of Lemma 2:
    `e^y Φ_r(e^{2y}) sinh(ry) cosh(ry) sinh(y) = (1/2) [(r - 1) sinh(2y) - sinh(2(r - 1)y)]`. -/
def phiR (r x : ℝ) : ℝ :=
  (2 - r) * (x ^ (r - 1) - 1) / (x ^ r + 1) +
  r * (x ^ (r - 1) + 1) / (x ^ r - 1) -
  2 / (x - 1)

lemma hyperbolic_identity (r y : ℝ) (hr : 0 < r) (hy : 0 < y) :
    Real.exp y * phiR r (Real.exp (2 * y)) * Real.sinh (r * y) * Real.cosh (r * y) * Real.sinh y =
      (1 / 2) * ((r - 1) * Real.sinh (2 * y) - Real.sinh (2 * (r - 1) * y)) := by
  unfold phiR
  have hpow1 : (Real.exp (2 * y)) ^ (r - 1) = Real.exp (2 * (r - 1) * y) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hpow2 : (Real.exp (2 * y)) ^ r = Real.exp (2 * r * y) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [hpow1, hpow2]
  have he2y_gt : 1 < Real.exp (2 * y) := Real.one_lt_exp_iff.mpr (by linarith)
  have he2ry_gt : 1 < Real.exp (2 * r * y) := Real.one_lt_exp_iff.mpr (by nlinarith)
  have hd1 : Real.exp (2 * r * y) + 1 ≠ 0 := by linarith
  have hd2 : Real.exp (2 * r * y) - 1 ≠ 0 := by linarith
  have hd3 : Real.exp (2 * y) - 1 ≠ 0 := by linarith
  simp only [Real.sinh_eq, Real.cosh_eq]
  -- Express every `exp` in terms of `A = exp y`, `B = exp (r * y)`
  set A := Real.exp y
  set B := Real.exp (r * y)
  have hA : A ≠ 0 := ne_of_gt (Real.exp_pos y)
  have hB : B ≠ 0 := ne_of_gt (Real.exp_pos (r * y))
  have hA2 : Real.exp (2 * y) = A ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hAn2 : Real.exp (-(2 * y)) = A⁻¹ ^ 2 := by rw [← Real.exp_neg, sq, ← Real.exp_add]; congr 1; ring
  have hB2 : Real.exp (2 * r * y) = B ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hBn : Real.exp (-(r * y)) = B⁻¹ := Real.exp_neg _
  have hAn : Real.exp (-y) = A⁻¹ := Real.exp_neg _
  have hAB : Real.exp (2 * (r - 1) * y) = B ^ 2 * A⁻¹ ^ 2 := by
    rw [← Real.exp_neg, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hABn : Real.exp (-(2 * (r - 1) * y)) = B⁻¹ ^ 2 * A ^ 2 := by
    rw [← Real.exp_neg, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hA2, hAn2, hB2, hBn, hAn, hAB, hABn]
  have hB2p : B ^ 2 + 1 ≠ 0 := by positivity
  have hB2m : B ^ 2 - 1 ≠ 0 := by rw [← hB2]; exact hd2
  have hA2m : A ^ 2 - 1 ≠ 0 := by rw [← hA2]; exact hd3
  field_simp [hA, hB, hB2p, hB2m, hA2m]
  ring

/-- Sign of `θ sinh(z₀) - sinh(θ z₀)` for `|θ| < 1` and `z₀ > 0`. -/
lemma theta_sinh_sub_sinh_sign {θ z₀ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) (hz : 0 < z₀) :
    (0 < θ → 0 < θ * Real.sinh z₀ - Real.sinh (θ * z₀)) ∧
    (θ < 0 → θ * Real.sinh z₀ - Real.sinh (θ * z₀) < 0) := by
  set ψ : ℝ → ℝ := fun x => θ * Real.sinh x - Real.sinh (θ * x)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hd : ∀ x : ℝ, HasDerivAt ψ (θ * (Real.cosh x - Real.cosh (θ * x))) x := by
    intro x
    have h1 := (Real.hasDerivAt_sinh x).const_mul θ
    have h2 : HasDerivAt (fun t => Real.sinh (θ * t)) (Real.cosh (θ * x) * θ) x := by
      have h := ((hasDerivAt_id x).const_mul θ).sinh
      refine h.congr_deriv ?_; dsimp only [id]; ring
    refine (h1.sub h2).congr_deriv ?_; ring
  have hcosh_gt : ∀ x : ℝ, 0 < x → Real.cosh (θ * x) < Real.cosh x := by
    intro x hx
    rw [← Real.cosh_abs (θ * x), ← Real.cosh_abs x]
    have habs : |θ * x| < |x| := by
      rw [abs_mul, abs_of_pos hx]
      have hθa : |θ| < 1 := abs_lt.mpr ⟨hθ1, hθ2⟩
      nlinarith
    -- `cosh` is strictly increasing on `[0, ∞)`
    have hmono : StrictMonoOn Real.cosh (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn ?_
      intro u hu
      rw [interior_Ici] at hu
      rw [(Real.hasDerivAt_cosh u).deriv]
      exact Real.sinh_pos_iff.mpr hu
    exact hmono (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (abs_nonneg _)) habs
  have hcont : ContinuousOn ψ (Set.Icc 0 z₀) :=
    fun x _ => (hd x).continuousAt.continuousWithinAt
  constructor
  · intro hθp
    change 0 < ψ z₀
    rw [← hψ0]
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 z₀) hcont ?_ ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos hθp (sub_pos.mpr (hcosh_gt x hx.1))
  · intro hθn
    change ψ z₀ < 0
    rw [← hψ0]
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 z₀) hcont ?_ ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_neg_of_neg_of_pos hθn (sub_pos.mpr (hcosh_gt x hx.1))

/-- **Lemma 2 (`lem:hu_monotone`):** For `s > 1, s ≠ 2` and `r = 2/s ∈ (0, 2) \ {1}`,
    `t ↦ h_u((1 - t)/2)` is strictly increasing on `[0, 1]` when `r ∈ (1, 2)` and strictly decreasing when `r ∈ (0, 1)`. -/
theorem lem_hu_monotone {s : ℝ} (hs : 1 < s) (hs2 : s ≠ 2) :
    let r := 2 / s
    (1 < r → StrictMonoOn (fun t => huWeight s ((1 - t) / 2)) (Set.Icc 0 1)) ∧
    (r < 1 → StrictAntiOn (fun t => huWeight s ((1 - t) / 2)) (Set.Icc 0 1)) := by
  intro r
  have hr0 : 0 < r := by unfold r; positivity
  have hr2 : r < 2 := by unfold r; rw [div_lt_iff₀ (by linarith)]; linarith
  have h2mr : 0 < 2 - r := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hexp_eq : 1 / (s - 1) = r / (2 - r) := by
    unfold r; field_simp [ne_of_gt hs1, show s ≠ 0 by linarith, ne_of_gt h2mr]
  -- Express `huWeight s ((1 - t) / 2)` as `C * ((1 + t)^r + (1 - t)^r) * (phiG r t)^(r / (2 - r))`
  set F : ℝ → ℝ := fun t => ((1 + t) ^ r + (1 - t) ^ r) * (phiG r t) ^ (r / (2 - r))
  set C : ℝ := ((2 : ℝ) ^ r) ^ (-(1 + r / (2 - r)))
  have hCpos : 0 < C := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos zero_lt_two r) _
  have hhu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, huWeight s ((1 - t) / 2) = C * F t := by
    intro t ht
    unfold huWeight uWeight
    change (((1 - t) / 2) ^ r + (1 - (1 - t) / 2) ^ r) *
      (gWeight r ((1 - t) / 2)) ^ (-(1 / (s - 1))) = C * F t
    rw [gWeight_eval_t hr0 ht.1 ht.2, hexp_eq]
    have h1 : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
    rw [h1, Real.div_rpow (by linarith [ht.2]) (by norm_num),
        Real.div_rpow (by linarith [ht.1]) (by norm_num), ← add_div, add_comm ((1 - t) ^ r)]
    have h2rpos : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos zero_lt_two r
    have hphipos : 0 < phiG r t := phiG_pos hr0 ht.1 ht.2
    rw [Real.div_rpow h2rpos.le hphipos.le,
        Real.rpow_neg h2rpos.le, Real.rpow_neg hphipos.le, div_inv_eq_mul]
    unfold C F
    rw [Real.rpow_neg h2rpos.le, Real.rpow_add h2rpos, Real.rpow_one, mul_inv]
    ring
  have hF_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < F t := by
    intro t ht
    have h1 : 0 < (1 + t) ^ r + (1 - t) ^ r :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith [ht.1]) r)
        (Real.rpow_nonneg (by linarith [ht.2]) r)
    exact mul_pos h1 (Real.rpow_pos_of_pos (phiG_pos hr0 ht.1 ht.2) _)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuousOn_const.add continuousOn_id).rpow_const (fun _ _ => Or.inr hr0.le)).add
        ((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr hr0.le))
    · exact (continuousOn_phiG hr0).rpow_const (fun x hx => Or.inl (ne_of_gt (phiG_pos hr0 hx.1 hx.2)))
  have hlogF_cont : ContinuousOn (fun t => Real.log (F t)) (Set.Icc 0 1) :=
    fun t ht => (Real.continuousAt_log (ne_of_gt (hF_pos t ht))).comp_continuousWithinAt (hF_cont t ht)
  -- Derivative of `log (F t)` on `(0, 1)` equals `(r * (x + 1) / (2 * (2 - r))) * phiR r x`
  have hlogF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => Real.log (F u))
        (r * ((1 + t) / (1 - t) + 1) / (2 * (2 - r)) * phiR r ((1 + t) / (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have hsum_pos : 0 < (1 + t) ^ r + (1 - t) ^ r := by positivity
    have hdiff_pos : 0 < (1 + t) ^ r - (1 - t) ^ r :=
      sub_pos.mpr (Real.rpow_lt_rpow h1m.le (by linarith) hr0)
    have h_eq : (fun u => Real.log (F u)) =ᶠ[𝓝 t]
        fun u => Real.log ((1 + u) ^ r + (1 - u) ^ r) +
          (r / (2 - r)) * (Real.log ((1 + u) ^ r - (1 - u) ^ r) - Real.log u) := by
      filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
      have hu1p : 0 < 1 + u := by linarith [hu.1]
      have hu1m : 0 < 1 - u := by linarith [hu.2]
      have hspos : 0 < (1 + u) ^ r + (1 - u) ^ r := by positivity
      have hdpos : 0 < (1 + u) ^ r - (1 - u) ^ r :=
        sub_pos.mpr (Real.rpow_lt_rpow hu1m.le (by linarith [hu.1]) hr0)
      have hphiu : phiG r u = ((1 + u) ^ r - (1 - u) ^ r) / u := by simp [phiG, ne_of_gt hu.1]
      unfold F
      rw [hphiu, Real.log_mul (ne_of_gt hspos) (ne_of_gt (Real.rpow_pos_of_pos (div_pos hdpos hu.1) _)),
          Real.log_rpow (div_pos hdpos hu.1), Real.log_div (ne_of_gt hdpos) (ne_of_gt hu.1)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
    have hp0 : HasDerivAt (fun u => (1 + u) ^ r) (r * (1 + t) ^ (r - 1)) t := by
      have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl (ne_of_gt h1p))
      refine h.congr_deriv ?_; dsimp only [id]; ring
    have hm0 : HasDerivAt (fun u => (1 - u) ^ r) (-r * (1 - t) ^ (r - 1)) t := by
      have h := ((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl (ne_of_gt h1m))
      refine h.congr_deriv ?_; dsimp only [id]; ring
    have hd1 := (hp0.add hm0).log (ne_of_gt hsum_pos)
    have hd2 := ((hp0.sub hm0).log (ne_of_gt hdiff_pos)).sub (Real.hasDerivAt_log (ne_of_gt ht0))
    have htot := hd1.add (hd2.const_mul (r / (2 - r)))
    refine htot.congr_deriv ?_
    -- Algebraic simplification with `x = (1 + t) / (1 - t)`
    set x := (1 + t) / (1 - t)
    have hx_gt : 1 < x := (one_lt_div h1m).mpr (by linarith)
    have hx_r : x ^ r = (1 + t) ^ r / (1 - t) ^ r := Real.div_rpow h1p.le h1m.le r
    have hx_rm1 : x ^ (r - 1) = (1 + t) ^ (r - 1) / (1 - t) ^ (r - 1) := Real.div_rpow h1p.le h1m.le (r - 1)
    unfold phiR
    rw [hx_r, hx_rm1]
    have h1mr : (1 - t) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1m r)
    have h1mrm1 : (1 - t) ^ (r - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1m (r - 1))
    have h1m_rel : (1 - t) ^ r = (1 - t) ^ (r - 1) * (1 - t) := by
      rw [← Real.rpow_add_one (ne_of_gt h1m), sub_add_cancel]
    have h1m_ne : 1 - t ≠ 0 := ne_of_gt h1m
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h2mr_ne : 2 - r ≠ 0 := ne_of_gt h2mr
    have hx1_eq : x + 1 = 2 / (1 - t) := by unfold x; field_simp [h1m_ne]; ring
    have hxm1_eq : x - 1 = 2 * t / (1 - t) := by unfold x; field_simp [h1m_ne]; ring
    rw [hx1_eq, hxm1_eq]
    have hden1 : (1 + t) ^ r / (1 - t) ^ r + 1 = ((1 + t) ^ r + (1 - t) ^ r) / (1 - t) ^ r := by
      field_simp [h1mr]
    have hden2 : (1 + t) ^ r / (1 - t) ^ r - 1 = ((1 + t) ^ r - (1 - t) ^ r) / (1 - t) ^ r := by
      field_simp [h1mr]
    rw [hden1, hden2]
    have hsum_ne : (1 + t) ^ r + (1 - t) ^ r ≠ 0 := ne_of_gt hsum_pos
    have hdiff_ne : (1 + t) ^ r - (1 - t) ^ r ≠ 0 := ne_of_gt hdiff_pos
    dsimp only [Pi.add_apply, Pi.sub_apply]
    field_simp [h1mr, h1mrm1, h1m_ne, ht_ne, h2mr_ne, hsum_ne, hdiff_ne]
    rw [h1m_rel]
    ring
  -- Sign of `phiR r ((1 + t) / (1 - t))` for `t ∈ (0, 1)`
  have hphiR_sign : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 < r → 0 < phiR r ((1 + t) / (1 - t))) ∧
      (r < 1 → phiR r ((1 + t) / (1 - t)) < 0) := by
    intro t ht
    set x := (1 + t) / (1 - t)
    have hx_gt : 1 < x := (one_lt_div (by linarith [ht.2])).mpr (by linarith [ht.1])
    set y := Real.log x / 2
    have hy : 0 < y := div_pos (Real.log_pos hx_gt) zero_lt_two
    have hexp2y : Real.exp (2 * y) = x := by
      unfold y; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
    have hid := hyperbolic_identity r y hr0 hy
    rw [hexp2y] at hid
    have hfac_pos : 0 < Real.exp y * Real.sinh (r * y) * Real.cosh (r * y) * Real.sinh y := by
      have h1 := Real.exp_pos y
      have h2 := Real.sinh_pos_iff.mpr (mul_pos hr0 hy)
      have h3 := Real.cosh_pos (r * y)
      have h4 := Real.sinh_pos_iff.mpr hy
      positivity
    have hsign := theta_sinh_sub_sinh_sign (θ := r - 1) (z₀ := 2 * y) (by linarith) (by linarith) (by linarith)
    constructor
    · intro hr1
      have hrhs : 0 < (1 / 2) * ((r - 1) * Real.sinh (2 * y) - Real.sinh (2 * (r - 1) * y)) := by
        have h := hsign.1 (by linarith)
        have : (r - 1) * (2 * y) = 2 * (r - 1) * y := by ring
        rw [this] at h
        linarith
      nlinarith [hid, hfac_pos]
    · intro hr1
      have hrhs : (1 / 2) * ((r - 1) * Real.sinh (2 * y) - Real.sinh (2 * (r - 1) * y)) < 0 := by
        have h := hsign.2 (by linarith)
        have : (r - 1) * (2 * y) = 2 * (r - 1) * y := by ring
        rw [this] at h
        linarith
      nlinarith [hid, hfac_pos]
  constructor
  · intro hr1
    have hlog_mono : StrictMonoOn (fun t => Real.log (F t)) (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hlogF_cont ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hlogF_deriv t ht).deriv]
      have h1 : 0 < r * ((1 + t) / (1 - t) + 1) / (2 * (2 - r)) := by
        have : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2])
        positivity
      exact mul_pos h1 ((hphiR_sign t ht).1 hr1)
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only
    rw [hhu_eq t₁ ht₁, hhu_eq t₂ ht₂]
    refine mul_lt_mul_of_pos_left ?_ hCpos
    exact (Real.log_lt_log_iff (hF_pos t₁ ht₁) (hF_pos t₂ ht₂)).mp (hlog_mono ht₁ ht₂ hlt)
  · intro hr1
    have hlog_anti : StrictAntiOn (fun t => Real.log (F t)) (Set.Icc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hlogF_cont ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hlogF_deriv t ht).deriv]
      have h1 : 0 < r * ((1 + t) / (1 - t) + 1) / (2 * (2 - r)) := by
        have : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2])
        positivity
      exact mul_neg_of_pos_of_neg h1 ((hphiR_sign t ht).2 hr1)
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only
    rw [hhu_eq t₁ ht₁, hhu_eq t₂ ht₂]
    refine mul_lt_mul_of_pos_left ?_ hCpos
    exact (Real.log_lt_log_iff (hF_pos t₂ ht₂) (hF_pos t₁ ht₁)).mp (hlog_anti ht₁ ht₂ hlt)

/-! ### Finite Chebyshev Comonotonicity, Jensen, and Weighted AM–GM Helpers -/

/-- Finite Chebyshev association inequality: if `f` and `h` are comonotone on a finite type
    with probability weights `w`, then `∑ w_y f_y h_y ≥ (∑ w_y f_y)(∑ w_y h_y)`. -/
lemma finite_chebyshev {β : Type*} [Fintype β] (w f h : β → ℝ)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1)
    (hcom : ∀ y₁ y₂, 0 ≤ (f y₁ - f y₂) * (h y₁ - h y₂)) :
    (∑ y, w y * f y) * (∑ y, w y * h y) ≤ ∑ y, w y * (f y * h y) := by
  have hnonneg : 0 ≤ ∑ y₁ : β, ∑ y₂ : β, w y₁ * w y₂ * ((f y₁ - f y₂) * (h y₁ - h y₂)) :=
    Finset.sum_nonneg fun y₁ _ => Finset.sum_nonneg fun y₂ _ =>
      mul_nonneg (mul_nonneg (hw0 y₁) (hw0 y₂)) (hcom y₁ y₂)
  have hexpand : ∑ y₁ : β, ∑ y₂ : β, w y₁ * w y₂ * ((f y₁ - f y₂) * (h y₁ - h y₂)) =
      2 * (∑ y, w y * (f y * h y) - (∑ y, w y * f y) * (∑ y, w y * h y)) := by
    have hterm : ∀ y₁ y₂ : β, w y₁ * w y₂ * ((f y₁ - f y₂) * (h y₁ - h y₂)) =
        (w y₁ * (f y₁ * h y₁)) * w y₂ + w y₁ * (w y₂ * (f y₂ * h y₂)) -
        (w y₁ * f y₁) * (w y₂ * h y₂) - (w y₁ * h y₁) * (w y₂ * f y₂) := fun _ _ => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1]
    ring
  linarith

/-- Finite Jensen's inequality for `exp`: `exp (∑ w_y X_y) ≤ ∑ w_y exp(X_y)`. -/
lemma finite_jensen_exp {β : Type*} [Fintype β] (w X : β → ℝ)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1) :
    Real.exp (∑ y, w y * X y) ≤ ∑ y, w y * Real.exp (X y) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := w) (p := X)
    (fun y _ => hw0 y) hw1 (fun _ _ => Set.mem_univ _)
  simpa [smul_eq_mul] using h

/-- Strict finite Jensen for `exp` when `X` is nonconstant on the positive support of `w`. -/
lemma finite_jensen_exp_strict {β : Type*} [Fintype β] (w X : β → ℝ)
    (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1)
    {y₁ y₂ : β} (hy1 : 0 < w y₁) (hy2 : 0 < w y₂) (hne : X y₁ ≠ X y₂) :
    Real.exp (∑ y, w y * X y) < ∑ y, w y * Real.exp (X y) := by
  set μ := ∑ y, w y * X y
  have hdiff : ∀ y, 0 ≤ Real.exp (X y) - Real.exp μ * (1 + (X y - μ)) := by
    intro y
    have h1 := Real.add_one_le_exp (X y - μ)
    have h2 : Real.exp (X y) = Real.exp μ * Real.exp (X y - μ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    nlinarith [Real.exp_pos μ]
  have hexists : ∃ y₀, 0 < w y₀ ∧ X y₀ ≠ μ := by
    by_cases h1 : X y₁ = μ
    · exact ⟨y₂, hy2, by intro h2; exact hne (h1.trans h2.symm)⟩
    · exact ⟨y₁, hy1, h1⟩
  obtain ⟨y₀, hy0, hX0⟩ := hexists
  have hstrict : 0 < w y₀ * (Real.exp (X y₀) - Real.exp μ * (1 + (X y₀ - μ))) := by
    refine mul_pos hy0 ?_
    have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr hX0)
    have h2 : Real.exp (X y₀) = Real.exp μ * Real.exp (X y₀ - μ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    nlinarith [Real.exp_pos μ]
  have hsum_pos : 0 < ∑ y, w y * (Real.exp (X y) - Real.exp μ * (1 + (X y - μ))) :=
    Finset.sum_pos' (fun y _ => mul_nonneg (hw0 y) (hdiff y)) ⟨y₀, Finset.mem_univ y₀, hstrict⟩
  have hsum_eq : ∑ y, w y * (Real.exp (X y) - Real.exp μ * (1 + (X y - μ))) =
      (∑ y, w y * Real.exp (X y)) - Real.exp μ := by
    have h1 : ∀ y, w y * (Real.exp (X y) - Real.exp μ * (1 + (X y - μ))) =
        w y * Real.exp (X y) - Real.exp μ * w y - Real.exp μ * (w y * X y) + Real.exp μ * μ * w y :=
      fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
    change (∑ y, w y * Real.exp (X y)) - Real.exp μ * 1 - Real.exp μ * μ + Real.exp μ * μ * 1 = _
    ring
  linarith

/-- Step 5 weighted AM–GM: for `α ∈ [0, 1]` and `s > 0`,
    `α^{2/s} + (1 - α)^{2/s} ≥ 2^{-((2 - s)/s) h₂(α)}`, strictly when `α ∈ (0, 1) \ {1/2}` and `s ≠ 2`. -/
lemma step5_weighted_amgm {α s : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hs : 0 < s) :
    (2 : ℝ) ^ (-((2 - s) / s) * binaryEntropy α) ≤ α ^ (2 / s) + (1 - α) ^ (2 / s) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα0'
  · simp [binaryEntropy_zero, Real.zero_rpow (ne_of_gt (div_pos zero_lt_two hs))]
  rcases eq_or_lt_of_le hα1 with rfl | hα1'
  · simp [binaryEntropy_one, Real.zero_rpow (ne_of_gt (div_pos zero_lt_two hs))]
  have h1mα : 0 < 1 - α := by linarith
  have hexp_ne : 1 + (2 - s) / s ≠ 0 := by
    have : 1 + (2 - s) / s = 2 / s := by field_simp [ne_of_gt hs]; ring
    rw [this]; positivity
  have hsplit1 : α ^ (2 / s) = α * Real.exp (((2 - s) / s) * Real.log α) := by
    rw [mul_comm ((2 - s) / s), ← Real.rpow_def_of_pos hα0',
        ← Real.rpow_one_add' hα0'.le hexp_ne]
    congr 1; field_simp [ne_of_gt hs]; ring
  have hsplit2 : (1 - α) ^ (2 / s) = (1 - α) * Real.exp (((2 - s) / s) * Real.log (1 - α)) := by
    rw [mul_comm ((2 - s) / s), ← Real.rpow_def_of_pos h1mα,
        ← Real.rpow_one_add' h1mα.le hexp_ne]
    congr 1; field_simp [ne_of_gt hs]; ring
  rw [hsplit1, hsplit2]
  have hjen := convexOn_exp.2 (Set.mem_univ (((2 - s) / s) * Real.log α))
    (Set.mem_univ (((2 - s) / s) * Real.log (1 - α))) hα0'.le h1mα.le (by ring : α + (1 - α) = 1)
  simp only [smul_eq_mul] at hjen
  have hexp_eq : (2 : ℝ) ^ (-((2 - s) / s) * binaryEntropy α) =
      Real.exp (α * (((2 - s) / s) * Real.log α) + (1 - α) * (((2 - s) / s) * Real.log (1 - α))) := by
    rw [Real.rpow_def_of_pos zero_lt_two, binaryEntropy_eq_of_mem_Ioo hα0' hα1']
    congr 1
    unfold log2
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp [hln2]
    ring
  rw [hexp_eq]
  exact hjen

lemma step5_weighted_amgm_strict {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαhalf : α ≠ 1 / 2)
    (hs : 0 < s) (hs2 : s ≠ 2) :
    (2 : ℝ) ^ (-((2 - s) / s) * binaryEntropy α) < α ^ (2 / s) + (1 - α) ^ (2 / s) := by
  have h1mα : 0 < 1 - α := by linarith
  have hexp_ne : 1 + (2 - s) / s ≠ 0 := by
    have : 1 + (2 - s) / s = 2 / s := by field_simp [ne_of_gt hs]; ring
    rw [this]; positivity
  have hsplit1 : α ^ (2 / s) = α * Real.exp (((2 - s) / s) * Real.log α) := by
    rw [mul_comm ((2 - s) / s), ← Real.rpow_def_of_pos hα0,
        ← Real.rpow_one_add' hα0.le hexp_ne]
    congr 1; field_simp [ne_of_gt hs]; ring
  have hsplit2 : (1 - α) ^ (2 / s) = (1 - α) * Real.exp (((2 - s) / s) * Real.log (1 - α)) := by
    rw [mul_comm ((2 - s) / s), ← Real.rpow_def_of_pos h1mα,
        ← Real.rpow_one_add' h1mα.le hexp_ne]
    congr 1; field_simp [ne_of_gt hs]; ring
  rw [hsplit1, hsplit2]
  have hne : ((2 - s) / s) * Real.log α ≠ ((2 - s) / s) * Real.log (1 - α) := by
    intro h
    have hfac : (2 - s) / s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hs2)) (ne_of_gt hs)
    have hlog : Real.log α = Real.log (1 - α) := mul_left_cancel₀ hfac h
    have heq : α = 1 - α := (Real.log_injOn_pos hα0 h1mα) hlog
    exact hαhalf (by linarith)
  have hjen := strictConvexOn_exp.2 (Set.mem_univ (((2 - s) / s) * Real.log α))
    (Set.mem_univ (((2 - s) / s) * Real.log (1 - α))) hne hα0 h1mα (by ring : α + (1 - α) = 1)
  simp only [smul_eq_mul] at hjen
  have hexp_eq : (2 : ℝ) ^ (-((2 - s) / s) * binaryEntropy α) =
      Real.exp (α * (((2 - s) / s) * Real.log α) + (1 - α) * (((2 - s) / s) * Real.log (1 - α))) := by
    rw [Real.rpow_def_of_pos zero_lt_two, binaryEntropy_eq_of_mem_Ioo hα0 hα1]
    congr 1
    unfold log2
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp [hln2]
    ring
  rw [hexp_eq]
  exact hjen

/-! ### Theorem 1: Global Supporting-Line Theorem at `ρ = 1` -/

/-- Middle stage of Theorem 1:
    `a_z + (ρ - 1) - (1 + ρ) E_{Q_Y^*}[log₂(α^{2/(1+ρ)} + (1 - α)^{2/(1+ρ)})]`. -/
def supportingMid {β : Type*} [Fintype β] (W : DMC Bool β) (ρ : ℝ) : ℝ :=
  aParam (bhatt W) + (ρ - 1) -
    (1 + ρ) * ∑ y : β, QYStar W y * log2 (uWeight (2 / (1 + ρ)) (alphaPost W y))

/-- Step 1 change of measure to `Q_Y^*`: for `s > 0` and any `P : ProbDist Bool`,
    `2^{s - 1} Z(s, P; W) / (1 + z) = E_{Q_Y^*}[(2 P(false) α^r + 2 P(true) (1 - α)^r)^s]`. -/
lemma step1_change_of_measure {β : Type*} [Fintype β] (W : DMC Bool β)
    {s : ℝ} (hs : 0 < s) (P : ProbDist Bool) :
    (2 : ℝ) ^ (s - 1) * gallagerZ W s P / (1 + bhatt W) =
      ∑ y : β, QYStar W y *
        (2 * P.pmf false * (alphaPost W y) ^ (2 / s) +
         2 * P.pmf true * (1 - alphaPost W y) ^ (2 / s)) ^ s := by
  unfold gallagerZ
  have hz : 0 < 1 + bhatt W := by have := bhatt_nonneg W; linarith
  have h2z : 0 < 2 * (1 + bhatt W) := by linarith
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hQ0 : 0 ≤ QYStar W y := QYStar_nonneg W y
  have hα := alphaPost_mem_Icc W y
  have hP0 : W.trans false y = 2 * (1 + bhatt W) * QYStar W y * (alphaPost W y) ^ 2 :=
    (QYStar_mul_alpha_sq W y).symm
  have hP1 : W.trans true y = 2 * (1 + bhatt W) * QYStar W y * (1 - alphaPost W y) ^ 2 :=
    (QYStar_mul_one_sub_alpha_sq W y).symm
  simp only [Fintype.sum_bool]
  rw [hP0, hP1]
  have hC0 : 0 ≤ 2 * (1 + bhatt W) * QYStar W y := mul_nonneg h2z.le hQ0
  have hpow0 : (2 * (1 + bhatt W) * QYStar W y * (alphaPost W y) ^ 2) ^ (1 / s) =
      (2 * (1 + bhatt W) * QYStar W y) ^ (1 / s) * (alphaPost W y) ^ (2 / s) := by
    rw [Real.mul_rpow hC0 (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hα.1]
    congr 2; push_cast; ring
  have hpow1 : (2 * (1 + bhatt W) * QYStar W y * (1 - alphaPost W y) ^ 2) ^ (1 / s) =
      (2 * (1 + bhatt W) * QYStar W y) ^ (1 / s) * (1 - alphaPost W y) ^ (2 / s) := by
    rw [Real.mul_rpow hC0 (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hα.2])]
    congr 2; push_cast; ring
  rw [hpow0, hpow1]
  have hfac : P.pmf true * ((2 * (1 + bhatt W) * QYStar W y) ^ (1 / s) * (1 - alphaPost W y) ^ (2 / s)) +
      P.pmf false * ((2 * (1 + bhatt W) * QYStar W y) ^ (1 / s) * (alphaPost W y) ^ (2 / s)) =
      (2 * (1 + bhatt W) * QYStar W y) ^ (1 / s) *
        (P.pmf false * (alphaPost W y) ^ (2 / s) + P.pmf true * (1 - alphaPost W y) ^ (2 / s)) := by
    ring
  rw [hfac]
  have hlin0 : 0 ≤ P.pmf false * (alphaPost W y) ^ (2 / s) + P.pmf true * (1 - alphaPost W y) ^ (2 / s) := by
    have := P.nonneg false; have := P.nonneg true
    have := Real.rpow_nonneg hα.1 (2 / s)
    have := Real.rpow_nonneg (by linarith [hα.2] : 0 ≤ 1 - alphaPost W y) (2 / s)
    positivity
  rw [Real.mul_rpow (Real.rpow_nonneg hC0 _) hlin0, ← Real.rpow_mul hC0,
      one_div_mul_cancel (ne_of_gt hs), Real.rpow_one]
  have h2pull : (2 * P.pmf false * (alphaPost W y) ^ (2 / s) +
      2 * P.pmf true * (1 - alphaPost W y) ^ (2 / s)) ^ s =
      (2 : ℝ) ^ s * (P.pmf false * (alphaPost W y) ^ (2 / s) + P.pmf true * (1 - alphaPost W y) ^ (2 / s)) ^ s := by
    rw [← Real.mul_rpow (by norm_num) hlin0]; congr 1; ring
  rw [h2pull]
  have h2s : (2 : ℝ) ^ (s - 1) * 2 = (2 : ℝ) ^ s := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_mul_cancel₀ _ two_ne_zero]
  field_simp [ne_of_gt hz]
  rw [← h2s]; ring

/-- At `ρ = 1`, `A_W(1) = a_z` and `E₀(1, U; W) = a_z`. -/
lemma gallagerE0_one_uniform {β : Type*} [Fintype β] (W : DMC Bool β) :
    gallagerE0 W 1 ProbDist.uniform = aParam (bhatt W) := by
  unfold gallagerE0 gallagerZ aParam
  have hu : ∀ b : Bool, (ProbDist.uniform : ProbDist Bool).pmf b = 1 / 2 := fun b => by
    show (1 : ℝ) / (Fintype.card Bool : ℝ) = 1 / 2; simp
  have hZ : ∑ y : β, (∑ x : Bool, (ProbDist.uniform : ProbDist Bool).pmf x *
      (W.trans x y) ^ (1 / (1 + (1 : ℝ)))) ^ (1 + (1 : ℝ)) = (1 + bhatt W) / 2 := by
    have h1 : ∀ y : β, (∑ x : Bool, (ProbDist.uniform : ProbDist Bool).pmf x *
        (W.trans x y) ^ (1 / (1 + (1 : ℝ)))) ^ (1 + (1 : ℝ)) =
        (W.trans false y + W.trans true y + 2 * Real.sqrt (W.trans true y * W.trans false y)) / 4 := by
      intro y
      simp only [Fintype.sum_bool, hu]
      have h2 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hsq : ((1 / 2 : ℝ) * Real.sqrt (W.trans true y) + (1 / 2 : ℝ) * Real.sqrt (W.trans false y)) ^ (2 : ℝ) =
          ((1 / 2 : ℝ) * Real.sqrt (W.trans true y) + (1 / 2 : ℝ) * Real.sqrt (W.trans false y)) ^ (2 : ℕ) :=
        Real.rpow_two _
      rw [hsq, add_sq, mul_pow, mul_pow, Real.sq_sqrt (W.nonneg true y), Real.sq_sqrt (W.nonneg false y)]
      have hm : Real.sqrt (W.trans true y) * Real.sqrt (W.trans false y) =
          Real.sqrt (W.trans true y * W.trans false y) := (Real.sqrt_mul (W.nonneg true y) _).symm
      nlinarith [hm]
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, W.sum_one]
    unfold bhatt; ring
  rw [hZ, log2_div (by have := bhatt_nonneg W; linarith) two_ne_zero, log2_two]
  ring

lemma AW_one_eq_az {β : Type*} [Fintype β] (W : DMC Bool β) :
    AW W 1 = aParam (bhatt W) := by
  have hupper : ∀ P : ProbDist Bool, gallagerE0 W 1 P ≤ aParam (bhatt W) := by
    intro P
    have hstep := step1_change_of_measure W (s := 2) zero_lt_two P
    have hsumP : P.pmf false + P.pmf true = 1 := by
      have := P.sum_one; rw [Fintype.sum_bool] at this; linarith
    have hrhs_ge : 1 ≤ ∑ y : β, QYStar W y *
        (2 * P.pmf false * (alphaPost W y) ^ (2 / (2 : ℝ)) +
         2 * P.pmf true * (1 - alphaPost W y) ^ (2 / (2 : ℝ))) ^ (2 : ℝ) := by
      have hterm : ∀ y : β,
          (2 * P.pmf false * (alphaPost W y) ^ (2 / (2 : ℝ)) +
           2 * P.pmf true * (1 - alphaPost W y) ^ (2 / (2 : ℝ))) ^ (2 : ℝ) =
          1 + 2 * (2 * P.pmf false - 1) * (2 * alphaPost W y - 1) +
          (2 * P.pmf false - 1) ^ 2 * (2 * alphaPost W y - 1) ^ 2 := by
        intro y
        rw [div_self two_ne_zero, Real.rpow_one, Real.rpow_one, Real.rpow_two]
        have hpt : P.pmf true = 1 - P.pmf false := by linarith
        rw [hpt]; ring
      simp_rw [hterm]
      have hsplit : ∑ y : β, QYStar W y *
          (1 + 2 * (2 * P.pmf false - 1) * (2 * alphaPost W y - 1) +
           (2 * P.pmf false - 1) ^ 2 * (2 * alphaPost W y - 1) ^ 2) =
          (∑ y : β, QYStar W y) +
          2 * (2 * P.pmf false - 1) * (∑ y : β, QYStar W y * (2 * alphaPost W y - 1)) +
          (2 * P.pmf false - 1) ^ 2 * (∑ y : β, QYStar W y * (2 * alphaPost W y - 1) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one]
        congr 1
        · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      rw [hsplit, QYStar_sum_one W, QYStar_two_alpha_sub_one_mean W, mul_zero, add_zero]
      have hsq : 0 ≤ (2 * P.pmf false - 1) ^ 2 * ∑ y : β, QYStar W y * (2 * alphaPost W y - 1) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun y _ => mul_nonneg (QYStar_nonneg W y) (sq_nonneg _))
      linarith
    have hZ_ge : (1 + bhatt W) / 2 ≤ gallagerZ W 2 P := by
      have h1 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
      rw [h1] at hstep
      have hz : 0 < 1 + bhatt W := by have := bhatt_nonneg W; linarith
      have := (le_div_iff₀ hz).mp (hstep ▸ hrhs_ge)
      linarith
    unfold gallagerE0 aParam
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11]
    have hlog := log2_le_log2 (by have := bhatt_nonneg W; linarith : 0 < (1 + bhatt W) / 2) hZ_ge
    rw [log2_div (by have := bhatt_nonneg W; linarith) two_ne_zero, log2_two] at hlog
    linarith
  unfold AW
  apply le_antisymm
  · refine csSup_le ⟨gallagerE0 W 1 ProbDist.uniform, ProbDist.uniform, rfl⟩ ?_
    rintro v ⟨P, rfl⟩; exact hupper P
  · rw [← gallagerE0_one_uniform W]
    refine le_csSup ⟨aParam (bhatt W), ?_⟩ ⟨ProbDist.uniform, rfl⟩
    rintro v ⟨P, rfl⟩; exact hupper P

/-- At `ρ = 0`, `gallagerE0 W 0 P = 0` for all `P`, hence `A_W(0) = 0`. -/
lemma gallagerE0_zero {β : Type*} [Fintype β] (W : DMC Bool β) (P : ProbDist Bool) :
    gallagerE0 W 0 P = 0 := by
  unfold gallagerE0 gallagerZ
  simp only [add_zero, div_one, Real.rpow_one]
  have hsum : ∑ y : β, ∑ x : Bool, P.pmf x * W.trans x y = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one]
  rw [hsum, log2_one, neg_zero]

lemma AW_zero {β : Type*} [Fintype β] (W : DMC Bool β) : AW W 0 = 0 := by
  unfold AW
  have hset : { v : ℝ | ∃ P : ProbDist Bool, v = gallagerE0 W 0 P } = {0} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, gallagerE0_zero]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ProbDist.uniform, h⟩⟩
  rw [hset, csSup_singleton]

/-- **Theorem 1 (First & Second Inequalities):** For every binary-input DMC `W` with `0 < z < 1`
    and every `ρ ≥ 0`,
    `A_W(ρ) ≤ supportingMid W ρ ≤ a_z + (ρ - 1) * t_W^*`. -/
theorem thm_supporting_line_bounds {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    AW W ρ ≤ supportingMid W ρ ∧ supportingMid W ρ ≤ aParam (bhatt W) + (ρ - 1) * tWStar W := by
  -- First prove the second inequality (Step 5: weighted AM–GM) for all `ρ ≥ 0`
  have hstage2 : supportingMid W ρ ≤ aParam (bhatt W) + (ρ - 1) * tWStar W := by
    unfold supportingMid tWStar
    have hs : 0 < 1 + ρ := by linarith
    have hsum : ∑ y : β, QYStar W y * (-((2 - (1 + ρ)) / (1 + ρ)) * binaryEntropy (alphaPost W y)) ≤
        ∑ y : β, QYStar W y * log2 (uWeight (2 / (1 + ρ)) (alphaPost W y)) := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (QYStar_nonneg W y)
      have hα := alphaPost_mem_Icc W y
      have ham := step5_weighted_amgm hα.1 hα.2 hs
      have hlog := log2_le_log2 (Real.rpow_pos_of_pos zero_lt_two _) ham
      rw [log2_two_rpow] at hlog
      exact hlog
    have hrew : ∑ y : β, QYStar W y * (-((2 - (1 + ρ)) / (1 + ρ)) * binaryEntropy (alphaPost W y)) =
        -((2 - (1 + ρ)) / (1 + ρ)) * ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hs.le
    have hcancel : (1 + ρ) * (-((2 - (1 + ρ)) / (1 + ρ)) * ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y)) =
        (ρ - 1) * ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) := by
      field_simp [ne_of_gt hs]; ring
    rw [hcancel] at hmul
    linarith
  refine ⟨?_, hstage2⟩
  -- Now prove the first inequality `AW W ρ ≤ supportingMid W ρ`
  rcases eq_or_lt_of_le hρ with rfl | hρpos
  · -- Case `ρ = 0`: `A_W(0) = 0 ≤ a_z - 1 - E[log₂(α² + (1-α)²)]`
    rw [AW_zero]
    unfold supportingMid aParam
    -- `E[α² + (1-α)²] = 1 / (1 + z)`
    have hexp_sq : ∑ y : β, QYStar W y * uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y) =
        1 / (1 + bhatt W) := by
      have h1 : ∀ y : β, QYStar W y * uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y) =
          (W.trans false y + W.trans true y) / (2 * (1 + bhatt W)) := by
        intro y
        unfold uWeight
        have h2 : (2 : ℝ) / (1 + 0) = 2 := by norm_num
        rw [h2, Real.rpow_two, Real.rpow_two]
        have hP0 := QYStar_mul_alpha_sq W y
        have hP1 := QYStar_mul_one_sub_alpha_sq W y
        have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
        field_simp [h1z]
        linarith
      simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, W.sum_one]
      have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
      field_simp [h1z]; ring
    -- Apply Jensen to `exp` on `X_y = log (uWeight 2 (alphaPost W y))`
    have hjen := finite_jensen_exp (QYStar W) (fun y => Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y)))
      (QYStar_nonneg W) (QYStar_sum_one W)
    have hsum_eq : ∑ y : β, QYStar W y * Real.exp (Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y))) =
        1 / (1 + bhatt W) := by
      rw [← hexp_sq]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hα := alphaPost_mem_Icc W y
      rw [Real.exp_log (uWeight_pos (by norm_num) hα.1 hα.2)]
    rw [hsum_eq] at hjen
    have hlog := Real.log_le_log (Real.exp_pos _) hjen
    rw [Real.log_exp, Real.log_div one_ne_zero (by have := hW.1; linarith), Real.log_one, zero_sub] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
    have hlhs : (∑ y : β, QYStar W y * Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y))) / Real.log 2 =
        ∑ y : β, QYStar W y * log2 (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y)) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by unfold log2; ring
    rw [hlhs] at hdiv
    have hrhs : -Real.log (1 + bhatt W) / Real.log 2 = -log2 (1 + bhatt W) := by unfold log2; ring
    rw [hrhs] at hdiv
    linarith
  · -- Case `ρ > 0`: `s = 1 + ρ > 1`
    by_cases hρ1 : ρ = 1
    · subst hρ1
      rw [AW_one_eq_az]
      unfold supportingMid uWeight
      have h1 : ∀ y : β, log2 ((alphaPost W y) ^ (2 / (1 + (1 : ℝ))) +
          (1 - alphaPost W y) ^ (2 / (1 + (1 : ℝ)))) = 0 := by
        intro y
        have : (2 : ℝ) / (1 + 1) = 1 := by norm_num
        rw [this, Real.rpow_one, Real.rpow_one, add_sub_cancel, log2_one]
      simp [h1]
    · -- Main case `s = 1 + ρ > 1, s ≠ 2`: Steps 1–4
      set s := 1 + ρ
      have hs : 1 < s := by linarith
      have hs0 : 0 < s := by linarith
      have hs2 : s ≠ 2 := by intro h; exact hρ1 (by linarith)
      set r := 2 / s
      have hr0 : 0 < r := by positivity
      have hr2 : r < 2 := by unfold r; rw [div_lt_iff₀ hs0]; linarith
      set s' := s / (s - 1)
      have hs'pos : 0 < s' := div_pos hs0 (by linarith)
      have hconj : s.HolderConjugate s' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hs, ?_⟩
        unfold s'; field_simp [ne_of_gt hs0, show s - 1 ≠ 0 by linarith]; ring
      -- Step 3 (Chebyshev): `E[g u] ≥ E[g^{s'}] E[h_u]`
      have hcheb : (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') *
          (∑ y : β, QYStar W y * huWeight s (alphaPost W y)) ≤
          ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * uWeight r (alphaPost W y)) := by
        have hrew : ∀ y : β, gWeight r (alphaPost W y) * uWeight r (alphaPost W y) =
            (gWeight r (alphaPost W y)) ^ s' * huWeight s (alphaPost W y) := by
          intro y
          have hα := alphaPost_mem_Icc W y
          have hgpos := gWeight_pos hr0 hα.1 hα.2
          unfold huWeight
          rw [mul_left_comm, ← Real.rpow_add hgpos]
          have hexp : s' + -(1 / (s - 1)) = 1 := by unfold s'; field_simp [show s - 1 ≠ 0 by linarith]; ring
          rw [hexp, Real.rpow_one, mul_comm]
        simp_rw [hrew]
        refine finite_chebyshev (QYStar W) (fun y => (gWeight r (alphaPost W y)) ^ s')
          (fun y => huWeight s (alphaPost W y)) (QYStar_nonneg W) (QYStar_sum_one W) ?_
        intro y₁ y₂
        -- Express both functions in terms of `t = |1 - 2 α| ∈ [0, 1]`
        have hsym_g : ∀ y, gWeight r (alphaPost W y) = gWeight r ((1 - |1 - 2 * alphaPost W y|) / 2) := by
          intro y
          by_cases h : 1 - 2 * alphaPost W y ≥ 0
          · rw [abs_of_nonneg h]; congr 1; ring
          · rw [abs_of_neg (not_le.mp h), ← gWeight_symm]; congr 1; ring
        have hsym_hu : ∀ y, huWeight s (alphaPost W y) = huWeight s ((1 - |1 - 2 * alphaPost W y|) / 2) := by
          intro y
          by_cases h : 1 - 2 * alphaPost W y ≥ 0
          · rw [abs_of_nonneg h]; congr 1; ring
          · rw [abs_of_neg (not_le.mp h), ← huWeight_symm]; congr 1; ring
        set t₁ := |1 - 2 * alphaPost W y₁|
        set t₂ := |1 - 2 * alphaPost W y₂|
        have ht1 : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
          have hα := alphaPost_mem_Icc W y₁
          exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        have ht2 : t₂ ∈ Set.Icc (0 : ℝ) 1 := by
          have hα := alphaPost_mem_Icc W y₂
          exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        rw [hsym_g y₁, hsym_g y₂, hsym_hu y₁, hsym_hu y₂]
        have hrne1 : r ≠ 1 := by intro h; unfold r at h; apply hs2; field_simp [ne_of_gt hs0] at h; linarith
        rcases lt_or_gt_of_ne hrne1 with hrlt | hrgt
        · -- Both strictly decreasing in `t`
          have hganti := (lem_g_monotone hr0 hr2).2 hrlt
          have hhuanti := (lem_hu_monotone hs hs2).2 hrlt
          rcases le_total t₁ t₂ with hle | hle
          · have h1 : (gWeight r ((1 - t₂) / 2)) ^ s' ≤ (gWeight r ((1 - t₁) / 2)) ^ s' :=
              Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht2.2]) (by linarith [ht2.1])).le
                (hganti.antitoneOn ht1 ht2 hle) hs'pos.le
            have h2 : huWeight s ((1 - t₂) / 2) ≤ huWeight s ((1 - t₁) / 2) :=
              hhuanti.antitoneOn ht1 ht2 hle
            exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
          · have h1 : (gWeight r ((1 - t₁) / 2)) ^ s' ≤ (gWeight r ((1 - t₂) / 2)) ^ s' :=
              Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht1.2]) (by linarith [ht1.1])).le
                (hganti.antitoneOn ht2 ht1 hle) hs'pos.le
            have h2 : huWeight s ((1 - t₁) / 2) ≤ huWeight s ((1 - t₂) / 2) :=
              hhuanti.antitoneOn ht2 ht1 hle
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
        · -- Both strictly increasing in `t`
          have hgmono := (lem_g_monotone hr0 hr2).1 hrgt
          have hhumono := (lem_hu_monotone hs hs2).1 hrgt
          rcases le_total t₁ t₂ with hle | hle
          · have h1 : (gWeight r ((1 - t₁) / 2)) ^ s' ≤ (gWeight r ((1 - t₂) / 2)) ^ s' :=
              Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht1.2]) (by linarith [ht1.1])).le
                (hgmono.monotoneOn ht1 ht2 hle) hs'pos.le
            have h2 : huWeight s ((1 - t₁) / 2) ≤ huWeight s ((1 - t₂) / 2) :=
              hhumono.monotoneOn ht1 ht2 hle
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
          · have h1 : (gWeight r ((1 - t₂) / 2)) ^ s' ≤ (gWeight r ((1 - t₁) / 2)) ^ s' :=
              Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht2.2]) (by linarith [ht2.1])).le
                (hgmono.monotoneOn ht2 ht1 hle) hs'pos.le
            have h2 : huWeight s ((1 - t₂) / 2) ≤ huWeight s ((1 - t₁) / 2) :=
              hhumono.monotoneOn ht2 ht1 hle
            exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      -- Step 4 (Jensen cancellation of `g`):
      -- `(E[g^{s'}])^{1/s} * E[h_u] ≥ exp(E[ln u])`
      have hEg_pos : 0 < ∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s' := by
        have hjen := finite_jensen_exp (QYStar W) (fun y => s' * Real.log (gWeight r (alphaPost W y)))
          (QYStar_nonneg W) (QYStar_sum_one W)
        have heq : ∑ y : β, QYStar W y * Real.exp (s' * Real.log (gWeight r (alphaPost W y))) =
            ∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s' := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hα := alphaPost_mem_Icc W y
          rw [mul_comm s', ← Real.rpow_def_of_pos (gWeight_pos hr0 hα.1 hα.2)]
        rw [heq] at hjen
        exact lt_of_lt_of_le (Real.exp_pos _) hjen
      have hstep4 : Real.exp (∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) ≤
          (∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * uWeight r (alphaPost W y))) /
            (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s') := by
        have h1 : (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s) *
            (∑ y : β, QYStar W y * huWeight s (alphaPost W y)) ≤
            (∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * uWeight r (alphaPost W y))) /
              (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s') := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hEg_pos _)]
          rw [mul_right_comm, ← Real.rpow_add hEg_pos, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
          exact hcheb
        have hjen1 : Real.exp ((s' / s) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y))) ≤
            (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s) := by
          have h := finite_jensen_exp (QYStar W) (fun y => s' * Real.log (gWeight r (alphaPost W y)))
            (QYStar_nonneg W) (QYStar_sum_one W)
          have heq : ∑ y : β, QYStar W y * Real.exp (s' * Real.log (gWeight r (alphaPost W y))) =
              ∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s' := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hα := alphaPost_mem_Icc W y
            rw [mul_comm s', ← Real.rpow_def_of_pos (gWeight_pos hr0 hα.1 hα.2)]
          rw [heq] at h
          have hpow := Real.rpow_le_rpow (Real.exp_pos _).le h (by positivity : (0 : ℝ) ≤ 1 / s)
          rw [← Real.exp_mul] at hpow
          convert hpow using 2
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
        have hjen2 : Real.exp ((∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) -
            (1 / (s - 1)) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y))) ≤
            ∑ y : β, QYStar W y * huWeight s (alphaPost W y) := by
          have h := finite_jensen_exp (QYStar W)
            (fun y => Real.log (uWeight r (alphaPost W y)) - (1 / (s - 1)) * Real.log (gWeight r (alphaPost W y)))
            (QYStar_nonneg W) (QYStar_sum_one W)
          have heq : ∑ y : β, QYStar W y * Real.exp (Real.log (uWeight r (alphaPost W y)) -
              (1 / (s - 1)) * Real.log (gWeight r (alphaPost W y))) =
              ∑ y : β, QYStar W y * huWeight s (alphaPost W y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hα := alphaPost_mem_Icc W y
            unfold huWeight
            rw [Real.exp_sub, Real.exp_log (uWeight_pos hr0 hα.1 hα.2), Real.rpow_def_of_pos (gWeight_pos hr0 hα.1 hα.2)]
            rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
          rw [heq] at h
          convert h using 2
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun y _ => by ring
        have hprod := mul_le_mul hjen1 hjen2 (Real.exp_pos _).le (Real.rpow_nonneg hEg_pos.le _)
        rw [← Real.exp_add] at hprod
        have hcancel : (s' / s) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y)) +
            ((∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) -
             (1 / (s - 1)) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y))) =
            ∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y)) := by
          have : s' / s = 1 / (s - 1) := by unfold s'; field_simp [ne_of_gt hs0, show s - 1 ≠ 0 by linarith]
          rw [this]; ring
        rw [hcancel] at hprod
        exact hprod.trans h1
      -- Step 2 (Hölder) + Step 1 for any `P : ProbDist Bool`
      have hupper : ∀ P : ProbDist Bool, gallagerE0 W ρ P ≤ supportingMid W ρ := by
        intro P
        set X : β → ℝ := fun y =>
          2 * P.pmf false * (alphaPost W y) ^ r + 2 * P.pmf true * (1 - alphaPost W y) ^ r
        have hX0 : ∀ y, 0 ≤ X y := fun y => by
          have hα := alphaPost_mem_Icc W y
          have := P.nonneg false; have := P.nonneg true
          have := Real.rpow_nonneg hα.1 r
          have := Real.rpow_nonneg (by linarith [hα.2] : 0 ≤ 1 - alphaPost W y) r
          positivity
        have hsumP : P.pmf false + P.pmf true = 1 := by
          have := P.sum_one; rw [Fintype.sum_bool] at this; linarith
        -- `E[g * X] = E[g * u]`
        have hEgX : ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * X y) =
            ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * uWeight r (alphaPost W y)) := by
          have hpoint : ∀ y : β, gWeight r (alphaPost W y) * X y =
              gWeight r (alphaPost W y) * uWeight r (alphaPost W y) +
              (2 * P.pmf false - 1) * (2 * alphaPost W y - 1) := by
            intro y
            have hα := alphaPost_mem_Icc W y
            have hgd := gWeight_mul_diff hr0 hα.1 hα.2
            have hpt : P.pmf true = 1 - P.pmf false := by linarith
            unfold X uWeight
            rw [hpt]
            linear_combination (2 * P.pmf false - 1) * hgd
          simp_rw [hpoint, mul_add, Finset.sum_add_distrib]
          have hzero : ∑ y : β, QYStar W y * ((2 * P.pmf false - 1) * (2 * alphaPost W y - 1)) = 0 := by
            have : ∑ y : β, QYStar W y * ((2 * P.pmf false - 1) * (2 * alphaPost W y - 1)) =
                (2 * P.pmf false - 1) * ∑ y : β, QYStar W y * (2 * alphaPost W y - 1) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
            rw [this, QYStar_two_alpha_sub_one_mean W, mul_zero]
          rw [hzero, add_zero]
        -- Hölder's inequality: `E[g * X] ≤ (E[X^s])^{1/s} * (E[g^{s'}])^{1/s'}`
        have hholder : ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * X y) ≤
            (∑ y : β, QYStar W y * (X y) ^ s) ^ (1 / s) *
              (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s') := by
          have h := Real.inner_le_Lp_mul_Lq Finset.univ
            (fun y => (QYStar W y) ^ (1 / s) * X y)
            (fun y => (QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y)) hconj
          have hlhs : ∑ y : β, (QYStar W y) ^ (1 / s) * X y *
              ((QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y)) =
              ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * X y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hQ0 := QYStar_nonneg W y
            rcases eq_or_lt_of_le hQ0 with hQz | hQp
            · rw [← hQz, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hs0))]; ring
            · have hmul : (QYStar W y) ^ (1 / s) * (QYStar W y) ^ (1 / s') = QYStar W y := by
                rw [← Real.rpow_add hQp, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
              calc (QYStar W y) ^ (1 / s) * X y * ((QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y))
                  = ((QYStar W y) ^ (1 / s) * (QYStar W y) ^ (1 / s')) * (gWeight r (alphaPost W y) * X y) := by ring
                _ = QYStar W y * (gWeight r (alphaPost W y) * X y) := by rw [hmul]
          have hrhs1 : ∑ y : β, |(QYStar W y) ^ (1 / s) * X y| ^ s =
              ∑ y : β, QYStar W y * (X y) ^ s := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (QYStar_nonneg W y) _) (hX0 y)),
                Real.mul_rpow (Real.rpow_nonneg (QYStar_nonneg W y) _) (hX0 y),
                ← Real.rpow_mul (QYStar_nonneg W y), one_div_mul_cancel (ne_of_gt hs0), Real.rpow_one]
          have hrhs2 : ∑ y : β, |(QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y)| ^ s' =
              ∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s' := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hα := alphaPost_mem_Icc W y
            rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (QYStar_nonneg W y) _) (gWeight_pos hr0 hα.1 hα.2).le),
                Real.mul_rpow (Real.rpow_nonneg (QYStar_nonneg W y) _) (gWeight_pos hr0 hα.1 hα.2).le,
                ← Real.rpow_mul (QYStar_nonneg W y), one_div_mul_cancel (ne_of_gt hs'pos), Real.rpow_one]
          rw [hlhs, hrhs1, hrhs2] at h
          exact h
        -- Combine Steps 4, 2, 1
        have hEX_ge : Real.exp (∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) ≤
            (∑ y : β, QYStar W y * (X y) ^ s) ^ (1 / s) := by
          have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hEg_pos _)).mpr (hEgX ▸ hholder)
          exact hstep4.trans hdiv
        have hEXs_ge : Real.exp (s * ∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) ≤
            ∑ y : β, QYStar W y * (X y) ^ s := by
          have hnonneg : 0 ≤ ∑ y : β, QYStar W y * (X y) ^ s :=
            Finset.sum_nonneg fun y _ => mul_nonneg (QYStar_nonneg W y) (Real.rpow_nonneg (hX0 y) _)
          have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hEX_ge hs0.le
          rw [← Real.exp_mul, ← Real.rpow_mul hnonneg, one_div_mul_cancel (ne_of_gt hs0), Real.rpow_one] at hpow
          convert hpow using 2; ring
        have hstep1 := step1_change_of_measure W hs0 P
        have hZ_ge : (1 + bhatt W) / (2 : ℝ) ^ (s - 1) *
            Real.exp (s * ∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) ≤
            gallagerZ W s P := by
          have h1 : Real.exp (s * ∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) ≤
              (2 : ℝ) ^ (s - 1) * gallagerZ W s P / (1 + bhatt W) := hstep1 ▸ hEXs_ge
          have hz : 0 < 1 + bhatt W := by have := hW.1; linarith
          have h2s : 0 < (2 : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos zero_lt_two _
          have h2 := (le_div_iff₀ hz).mp h1
          rw [div_mul_eq_mul_div, div_le_iff₀ h2s]
          linarith
        have hpos_lhs : 0 < (1 + bhatt W) / (2 : ℝ) ^ (s - 1) *
            Real.exp (s * ∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) := by
          have hz : 0 < 1 + bhatt W := by have := hW.1; linarith
          positivity
        have hlog := log2_le_log2 hpos_lhs hZ_ge
        rw [log2_mul (ne_of_gt (div_pos (by have := hW.1; linarith) (Real.rpow_pos_of_pos zero_lt_two _)))
            (ne_of_gt (Real.exp_pos _)),
            log2_div (by have := hW.1; linarith) (ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)),
            log2_two_rpow] at hlog
        have hlog_exp : log2 (Real.exp (s * ∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y)))) =
            s * ∑ y : β, QYStar W y * log2 (uWeight r (alphaPost W y)) := by
          unfold log2
          rw [Real.log_exp, mul_div_assoc, Finset.sum_div]
          congr 1; exact Finset.sum_congr rfl fun y _ => by ring
        rw [hlog_exp] at hlog
        unfold gallagerE0 supportingMid aParam
        change -log2 (gallagerZ W s P) ≤ _
        have : s - 1 = ρ := by unfold s; ring
        linarith
      unfold AW
      refine csSup_le ⟨gallagerE0 W ρ ProbDist.uniform, ProbDist.uniform, rfl⟩ ?_
      rintro v ⟨P, rfl⟩
      exact hupper P

/-- **Theorem 1 (Strict outer inequality):** For every binary-input DMC `W` with `0 < z < 1`
    and every `ρ ≥ 0, ρ ≠ 1`, `A_W(ρ) < a_z + (ρ - 1) * t_W^*`. -/
theorem thm_supporting_line_strict {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≠ 1) :
    AW W ρ < aParam (bhatt W) + (ρ - 1) * tWStar W := by
  have hbounds := thm_supporting_line_bounds W hW hρ
  -- Case split: either some `y` has `QYStar W y > 0` and `α(y) ∈ (0, 1) \ {1/2}`,
  -- or all `y` with `QYStar W y > 0` satisfy `α(y) ∈ {0, 1/2, 1}` (in which case both `1/2` and `{0, 1}` occur).
  by_cases hex : ∃ y : β, 0 < QYStar W y ∧ 0 < alphaPost W y ∧ alphaPost W y < 1 ∧ alphaPost W y ≠ 1 / 2
  · -- Step 5 is strict at `y`!
    obtain ⟨y₀, hy0, hα0, hα1, hαh⟩ := hex
    refine lt_of_le_of_lt hbounds.1 ?_
    unfold supportingMid tWStar
    have hs : 0 < 1 + ρ := by linarith
    have hs2 : 1 + ρ ≠ 2 := by intro h; exact hρ1 (by linarith)
    have hstrict_sum : ∑ y : β, QYStar W y * (-((2 - (1 + ρ)) / (1 + ρ)) * binaryEntropy (alphaPost W y)) <
        ∑ y : β, QYStar W y * log2 (uWeight (2 / (1 + ρ)) (alphaPost W y)) := by
      refine Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (QYStar_nonneg W y))
        ⟨y₀, Finset.mem_univ y₀, mul_lt_mul_of_pos_left ?_ hy0⟩
      · have hα := alphaPost_mem_Icc W y
        have hlog := log2_le_log2 (Real.rpow_pos_of_pos zero_lt_two _) (step5_weighted_amgm hα.1 hα.2 hs)
        rw [log2_two_rpow] at hlog; exact hlog
      · have hlog := log2_lt_log2 (Real.rpow_pos_of_pos zero_lt_two _)
          (step5_weighted_amgm_strict hα0 hα1 hαh hs hs2)
        rw [log2_two_rpow] at hlog; exact hlog
    have hrew : ∑ y : β, QYStar W y * (-((2 - (1 + ρ)) / (1 + ρ)) * binaryEntropy (alphaPost W y)) =
        -((2 - (1 + ρ)) / (1 + ρ)) * ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew] at hstrict_sum
    have hmul := mul_lt_mul_of_pos_left hstrict_sum hs
    have hcancel : (1 + ρ) * (-((2 - (1 + ρ)) / (1 + ρ)) * ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y)) =
        (ρ - 1) * ∑ y : β, QYStar W y * binaryEntropy (alphaPost W y) := by
      field_simp [ne_of_gt hs]; ring
    rw [hcancel] at hmul
    linarith
  · -- All `y` with `QYStar W y > 0` have `α(y) ∈ {0, 1/2, 1}`
    push Not at hex
    have hall : ∀ y : β, 0 < QYStar W y → alphaPost W y = 0 ∨ alphaPost W y = 1 / 2 ∨ alphaPost W y = 1 := by
      intro y hy
      have hα := alphaPost_mem_Icc W y
      rcases eq_or_lt_of_le hα.1 with h0 | h0'
      · exact Or.inl h0.symm
      rcases eq_or_lt_of_le hα.2 with h1 | h1'
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl (hex y hy h0' h1'))
    -- Since `0 < z < 1`, there exists `y₁` with `QYStar W y₁ > 0, α(y₁) = 1/2`
    -- and `y₂` with `QYStar W y₂ > 0, α(y₂) ∈ {0, 1}`.
    have hy1_ex : ∃ y₁ : β, 0 < QYStar W y₁ ∧ alphaPost W y₁ = 1 / 2 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        rcases eq_or_lt_of_le (QYStar_nonneg W y) with hq | hq
        · simp [← hq]
        · rcases hall y hq with h0 | hhalf | h1
          · simp [h0]
          · exact absurd hhalf (hnone y hq)
          · simp [h1]
      rw [QYStar_four_alpha_one_sub_alpha_mean W] at hzero
      have hpos : 0 < 2 * bhatt W / (1 + bhatt W) := div_pos (by linarith [hW.1]) (by linarith [hW.1])
      linarith
    have hy2_ex : ∃ y₂ : β, 0 < QYStar W y₂ ∧ (alphaPost W y₂ = 0 ∨ alphaPost W y₂ = 1) := by
      by_contra hnone
      push Not at hnone
      have hone : ∑ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) = 1 := by
        have hterm : ∀ y : β, QYStar W y * (4 * alphaPost W y * (1 - alphaPost W y)) = QYStar W y := by
          intro y
          rcases eq_or_lt_of_le (QYStar_nonneg W y) with hq | hq
          · simp [← hq]
          · rcases hall y hq with h0 | hhalf | h1
            · exact absurd h0 (hnone y hq).1
            · rw [hhalf]; ring
            · exact absurd h1 (hnone y hq).2
        simp_rw [hterm, QYStar_sum_one W]
      rw [QYStar_four_alpha_one_sub_alpha_mean W] at hone
      have hlt : 2 * bhatt W / (1 + bhatt W) < 1 := (div_lt_one (by linarith [hW.1])).mpr (by linarith [hW.2])
      linarith
    obtain ⟨y₁, hy1, hα1⟩ := hy1_ex
    obtain ⟨y₂, hy2, hα2⟩ := hy2_ex
    -- Now Jensen on `g^{s'}` (for `ρ > 0`) or on `2^{-h₂(α)}` (for `ρ = 0`) is strict!
    rcases eq_or_lt_of_le hρ with rfl | hρpos
    · -- `ρ = 0`: `A_W(0) = 0 < a_z - t_W^*` because `uWeight 2 α` takes `1/2` at `y₁` and `1` at `y₂`
      rw [AW_zero]
      refine lt_of_lt_of_le ?_ hbounds.2
      unfold supportingMid aParam
      have hne : Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y₁)) ≠
          Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y₂)) := by
        have h1 : uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y₁) = 1 / 2 := by
          unfold uWeight; rw [hα1]; norm_num
        have h2 : uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y₂) = 1 := by
          unfold uWeight
          rcases hα2 with h0 | h1'
          · rw [h0]; norm_num
          · rw [h1']; norm_num
        rw [h1, h2, Real.log_one]
        exact ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
      have hjen := finite_jensen_exp_strict (QYStar W)
        (fun y => Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y)))
        (QYStar_nonneg W) (QYStar_sum_one W) hy1 hy2 hne
      have hexp_sq : ∑ y : β, QYStar W y * Real.exp (Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y))) =
          1 / (1 + bhatt W) := by
        have h1 : ∀ y : β, QYStar W y * Real.exp (Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y))) =
            (W.trans false y + W.trans true y) / (2 * (1 + bhatt W)) := by
          intro y
          have hα := alphaPost_mem_Icc W y
          rw [Real.exp_log (uWeight_pos (by norm_num) hα.1 hα.2)]
          unfold uWeight
          have h2 : (2 : ℝ) / (1 + 0) = 2 := by norm_num
          rw [h2, Real.rpow_two, Real.rpow_two]
          have hP0 := QYStar_mul_alpha_sq W y
          have hP1 := QYStar_mul_one_sub_alpha_sq W y
          have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
          field_simp [h1z]; linarith
        simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, W.sum_one]
        have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
        field_simp [h1z]; ring
      rw [hexp_sq] at hjen
      have hlog := Real.log_lt_log (Real.exp_pos _) hjen
      rw [Real.log_exp, Real.log_div one_ne_zero (by have := hW.1; linarith), Real.log_one, zero_sub] at hlog
      have hdiv := div_lt_div_of_pos_right hlog (Real.log_pos one_lt_two)
      have hlhs : (∑ y : β, QYStar W y * Real.log (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y))) / Real.log 2 =
          ∑ y : β, QYStar W y * log2 (uWeight (2 / (1 + (0 : ℝ))) (alphaPost W y)) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by unfold log2; ring
      rw [hlhs] at hdiv
      have hrhs : -Real.log (1 + bhatt W) / Real.log 2 = -log2 (1 + bhatt W) := by unfold log2; ring
      rw [hrhs] at hdiv
      linarith
    · -- `ρ > 0, ρ ≠ 1`: `g(1/2) = 2^{r-1}/r ≠ 1 = g(0) = g(1)`, so Jensen on `g^{s'}` is strict
      -- giving a uniform gap `δ > 0` for all `P`, hence `AW W ρ < supportingMid W ρ ≤ RHS`!
      refine lt_of_lt_of_le ?_ hbounds.2
      set s := 1 + ρ
      have hs : 1 < s := by linarith
      have hs0 : 0 < s := by linarith
      have hs2 : s ≠ 2 := by intro h; exact hρ1 (by linarith)
      set r := 2 / s
      have hr0 : 0 < r := by positivity
      have hr2 : r < 2 := by unfold r; rw [div_lt_iff₀ hs0]; linarith
      have hrne1 : r ≠ 1 := by intro h; unfold r at h; apply hs2; field_simp [ne_of_gt hs0] at h; linarith
      set s' := s / (s - 1)
      have hs'pos : 0 < s' := div_pos hs0 (by linarith)
      -- Show `gWeight r (alphaPost W y₁) ≠ gWeight r (alphaPost W y₂)`
      have hg_ne : gWeight r (alphaPost W y₁) ≠ gWeight r (alphaPost W y₂) := by
        have h1 : gWeight r (alphaPost W y₁) = gWeight r ((1 - 0) / 2) := by rw [hα1]; norm_num
        have h2 : gWeight r (alphaPost W y₂) = gWeight r ((1 - 1) / 2) := by
          rcases hα2 with h0 | h1'
          · rw [h0]; norm_num
          · rw [h1', ← gWeight_symm]; norm_num
        rw [h1, h2]
        rcases lt_or_gt_of_ne hrne1 with hrlt | hrgt
        · exact ne_of_gt ((lem_g_monotone hr0 hr2).2 hrlt ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one)
        · exact ne_of_lt ((lem_g_monotone hr0 hr2).1 hrgt ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one)
      have hlog_ne : s' * Real.log (gWeight r (alphaPost W y₁)) ≠
          s' * Real.log (gWeight r (alphaPost W y₂)) := by
        intro h
        have hlog := mul_left_cancel₀ (ne_of_gt hs'pos) h
        have h1 := gWeight_pos hr0 (alphaPost_mem_Icc W y₁).1 (alphaPost_mem_Icc W y₁).2
        have h2 := gWeight_pos hr0 (alphaPost_mem_Icc W y₂).1 (alphaPost_mem_Icc W y₂).2
        exact hg_ne ((Real.log_injOn_pos h1 h2) hlog)
      have hjen1_strict := finite_jensen_exp_strict (QYStar W)
        (fun y => s' * Real.log (gWeight r (alphaPost W y)))
        (QYStar_nonneg W) (QYStar_sum_one W) hy1 hy2 hlog_ne
      have heq_g : ∑ y : β, QYStar W y * Real.exp (s' * Real.log (gWeight r (alphaPost W y))) =
          ∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s' := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hα := alphaPost_mem_Icc W y
        rw [mul_comm s', ← Real.rpow_def_of_pos (gWeight_pos hr0 hα.1 hα.2)]
      rw [heq_g] at hjen1_strict
      -- Hence `E[g u] / E[g^{s'}]^{1/s'} > exp(E[ln u])` strictly by a `P`-independent factor!
      set ratio := (∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * uWeight r (alphaPost W y))) /
          (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s')
      have hEg_pos : 0 < ∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s' :=
        lt_trans (Real.exp_pos _) hjen1_strict
      have hratio_gt : Real.exp (∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) < ratio := by
        have hconj : s.HolderConjugate s' := by
          rw [Real.holderConjugate_iff]
          refine ⟨hs, ?_⟩
          unfold s'; field_simp [ne_of_gt hs0, show s - 1 ≠ 0 by linarith]; ring
        have hcheb : (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') *
            (∑ y : β, QYStar W y * huWeight s (alphaPost W y)) ≤
            ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * uWeight r (alphaPost W y)) := by
          -- Reuse the exact Chebyshev bound
          have hrew : ∀ y : β, gWeight r (alphaPost W y) * uWeight r (alphaPost W y) =
              (gWeight r (alphaPost W y)) ^ s' * huWeight s (alphaPost W y) := by
            intro y
            have hα := alphaPost_mem_Icc W y
            unfold huWeight
            rw [mul_left_comm, ← Real.rpow_add (gWeight_pos hr0 hα.1 hα.2)]
            have hexp : s' + -(1 / (s - 1)) = 1 := by unfold s'; field_simp [show s - 1 ≠ 0 by linarith]; ring
            rw [hexp, Real.rpow_one, mul_comm]
          simp_rw [hrew]
          refine finite_chebyshev (QYStar W) (fun y => (gWeight r (alphaPost W y)) ^ s')
            (fun y => huWeight s (alphaPost W y)) (QYStar_nonneg W) (QYStar_sum_one W) ?_
          intro a b
          have hsym_g : ∀ y, gWeight r (alphaPost W y) = gWeight r ((1 - |1 - 2 * alphaPost W y|) / 2) := by
            intro y; by_cases h : 1 - 2 * alphaPost W y ≥ 0
            · rw [abs_of_nonneg h]; congr 1; ring
            · rw [abs_of_neg (not_le.mp h), ← gWeight_symm]; congr 1; ring
          have hsym_hu : ∀ y, huWeight s (alphaPost W y) = huWeight s ((1 - |1 - 2 * alphaPost W y|) / 2) := by
            intro y; by_cases h : 1 - 2 * alphaPost W y ≥ 0
            · rw [abs_of_nonneg h]; congr 1; ring
            · rw [abs_of_neg (not_le.mp h), ← huWeight_symm]; congr 1; ring
          set t₁ := |1 - 2 * alphaPost W a|; set t₂ := |1 - 2 * alphaPost W b|
          have ht1 : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(alphaPost_mem_Icc W a).2], by linarith [(alphaPost_mem_Icc W a).1]⟩⟩
          have ht2 : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(alphaPost_mem_Icc W b).2], by linarith [(alphaPost_mem_Icc W b).1]⟩⟩
          rw [hsym_g a, hsym_g b, hsym_hu a, hsym_hu b]
          rcases lt_or_gt_of_ne hrne1 with hrlt | hrgt
          · have hganti := (lem_g_monotone hr0 hr2).2 hrlt
            have hhuanti := (lem_hu_monotone hs hs2).2 hrlt
            rcases le_total t₁ t₂ with hle | hle
            · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht2.2]) (by linarith [ht2.1])).le (hganti.antitoneOn ht1 ht2 hle) hs'pos.le))
                (sub_nonneg.mpr (hhuanti.antitoneOn ht1 ht2 hle))
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht1.2]) (by linarith [ht1.1])).le (hganti.antitoneOn ht2 ht1 hle) hs'pos.le))
                (sub_nonpos.mpr (hhuanti.antitoneOn ht2 ht1 hle))
          · have hgmono := (lem_g_monotone hr0 hr2).1 hrgt
            have hhumono := (lem_hu_monotone hs hs2).1 hrgt
            rcases le_total t₁ t₂ with hle | hle
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht1.2]) (by linarith [ht1.1])).le (hgmono.monotoneOn ht1 ht2 hle) hs'pos.le))
                (sub_nonpos.mpr (hhumono.monotoneOn ht1 ht2 hle))
            · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (gWeight_pos hr0 (by linarith [ht2.2]) (by linarith [ht2.1])).le (hgmono.monotoneOn ht2 ht1 hle) hs'pos.le))
                (sub_nonneg.mpr (hhumono.monotoneOn ht2 ht1 hle))
        have h1 : (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s) *
            (∑ y : β, QYStar W y * huWeight s (alphaPost W y)) ≤ ratio := by
          unfold ratio
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hEg_pos _), mul_right_comm, ← Real.rpow_add hEg_pos,
              one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
          exact hcheb
        have hpow_strict : Real.exp ((s' / s) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y))) <
            (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s) := by
          have h := Real.rpow_lt_rpow (Real.exp_pos _).le hjen1_strict (by positivity : (0 : ℝ) < 1 / s)
          rw [← Real.exp_mul] at h
          convert h using 2
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
        have hjen2 : Real.exp ((∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) -
            (1 / (s - 1)) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y))) ≤
            ∑ y : β, QYStar W y * huWeight s (alphaPost W y) := by
          have h := finite_jensen_exp (QYStar W)
            (fun y => Real.log (uWeight r (alphaPost W y)) - (1 / (s - 1)) * Real.log (gWeight r (alphaPost W y)))
            (QYStar_nonneg W) (QYStar_sum_one W)
          have heq : ∑ y : β, QYStar W y * Real.exp (Real.log (uWeight r (alphaPost W y)) -
              (1 / (s - 1)) * Real.log (gWeight r (alphaPost W y))) =
              ∑ y : β, QYStar W y * huWeight s (alphaPost W y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hα := alphaPost_mem_Icc W y
            unfold huWeight
            rw [Real.exp_sub, Real.exp_log (uWeight_pos hr0 hα.1 hα.2), Real.rpow_def_of_pos (gWeight_pos hr0 hα.1 hα.2)]
            rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
          rw [heq] at h
          convert h using 2
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun y _ => by ring
        have hprod : Real.exp (∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) <
            (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s) *
              (∑ y : β, QYStar W y * huWeight s (alphaPost W y)) := by
          have hm := lt_of_lt_of_le (mul_lt_mul_of_pos_right hpow_strict (Real.exp_pos _))
            (mul_le_mul_of_nonneg_left hjen2 (Real.rpow_pos_of_pos hEg_pos _).le)
          rw [← Real.exp_add] at hm
          have hcancel : (s' / s) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y)) +
              ((∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y))) -
               (1 / (s - 1)) * ∑ y : β, QYStar W y * Real.log (gWeight r (alphaPost W y))) =
              ∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y)) := by
            have : s' / s = 1 / (s - 1) := by unfold s'; field_simp [ne_of_gt hs0, show s - 1 ≠ 0 by linarith]
            rw [this]; ring
          rw [hcancel] at hm
          exact hm
        exact lt_of_lt_of_le hprod h1
      -- Bound `AW W ρ ≤ a_z + (ρ - 1) - s * log₂(ratio) < supportingMid W ρ`
      have hratio_pos : 0 < ratio := lt_trans (Real.exp_pos _) hratio_gt
      have hAW_le : AW W ρ ≤ aParam (bhatt W) + (ρ - 1) - s * log2 ratio := by
        unfold AW
        refine csSup_le ⟨gallagerE0 W ρ ProbDist.uniform, ProbDist.uniform, rfl⟩ ?_
        rintro v ⟨P, rfl⟩
        -- By Hölder + Step 1, `gallagerZ W s P ≥ (1 + z) / 2^(s - 1) * ratio^s`
        set X : β → ℝ := fun y =>
          2 * P.pmf false * (alphaPost W y) ^ r + 2 * P.pmf true * (1 - alphaPost W y) ^ r
        have hX0 : ∀ y, 0 ≤ X y := fun y => by
          have hα := alphaPost_mem_Icc W y
          have := P.nonneg false; have := P.nonneg true
          have := Real.rpow_nonneg hα.1 r
          have := Real.rpow_nonneg (by linarith [hα.2] : 0 ≤ 1 - alphaPost W y) r
          positivity
        have hsumP : P.pmf false + P.pmf true = 1 := by
          have := P.sum_one; rw [Fintype.sum_bool] at this; linarith
        have hEgX : ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * X y) =
            ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * uWeight r (alphaPost W y)) := by
          have hpoint : ∀ y : β, gWeight r (alphaPost W y) * X y =
              gWeight r (alphaPost W y) * uWeight r (alphaPost W y) +
              (2 * P.pmf false - 1) * (2 * alphaPost W y - 1) := by
            intro y
            have hα := alphaPost_mem_Icc W y
            have hgd := gWeight_mul_diff hr0 hα.1 hα.2
            have hpt : P.pmf true = 1 - P.pmf false := by linarith
            unfold X uWeight; rw [hpt]; linear_combination (2 * P.pmf false - 1) * hgd
          simp_rw [hpoint, mul_add, Finset.sum_add_distrib]
          have hzero : ∑ y : β, QYStar W y * ((2 * P.pmf false - 1) * (2 * alphaPost W y - 1)) = 0 := by
            have : ∑ y : β, QYStar W y * ((2 * P.pmf false - 1) * (2 * alphaPost W y - 1)) =
                (2 * P.pmf false - 1) * ∑ y : β, QYStar W y * (2 * alphaPost W y - 1) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
            rw [this, QYStar_two_alpha_sub_one_mean W, mul_zero]
          rw [hzero, add_zero]
        have hconj : s.HolderConjugate s' := by
          rw [Real.holderConjugate_iff]
          refine ⟨hs, ?_⟩
          unfold s'; field_simp [ne_of_gt hs0, show s - 1 ≠ 0 by linarith]; ring
        have hholder : ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * X y) ≤
            (∑ y : β, QYStar W y * (X y) ^ s) ^ (1 / s) *
              (∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s') ^ (1 / s') := by
          have h := Real.inner_le_Lp_mul_Lq Finset.univ
            (fun y => (QYStar W y) ^ (1 / s) * X y)
            (fun y => (QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y)) hconj
          have hlhs : ∑ y : β, (QYStar W y) ^ (1 / s) * X y *
              ((QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y)) =
              ∑ y : β, QYStar W y * (gWeight r (alphaPost W y) * X y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rcases eq_or_lt_of_le (QYStar_nonneg W y) with hQz | hQp
            · rw [← hQz, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hs0))]; ring
            · have hmul : (QYStar W y) ^ (1 / s) * (QYStar W y) ^ (1 / s') = QYStar W y := by
                rw [← Real.rpow_add hQp, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
              calc (QYStar W y) ^ (1 / s) * X y * ((QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y))
                  = ((QYStar W y) ^ (1 / s) * (QYStar W y) ^ (1 / s')) * (gWeight r (alphaPost W y) * X y) := by ring
                _ = QYStar W y * (gWeight r (alphaPost W y) * X y) := by rw [hmul]
          have hrhs1 : ∑ y : β, |(QYStar W y) ^ (1 / s) * X y| ^ s =
              ∑ y : β, QYStar W y * (X y) ^ s := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (QYStar_nonneg W y) _) (hX0 y)),
                Real.mul_rpow (Real.rpow_nonneg (QYStar_nonneg W y) _) (hX0 y),
                ← Real.rpow_mul (QYStar_nonneg W y), one_div_mul_cancel (ne_of_gt hs0), Real.rpow_one]
          have hrhs2 : ∑ y : β, |(QYStar W y) ^ (1 / s') * gWeight r (alphaPost W y)| ^ s' =
              ∑ y : β, QYStar W y * (gWeight r (alphaPost W y)) ^ s' := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hα := alphaPost_mem_Icc W y
            rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (QYStar_nonneg W y) _) (gWeight_pos hr0 hα.1 hα.2).le),
                Real.mul_rpow (Real.rpow_nonneg (QYStar_nonneg W y) _) (gWeight_pos hr0 hα.1 hα.2).le,
                ← Real.rpow_mul (QYStar_nonneg W y), one_div_mul_cancel (ne_of_gt hs'pos), Real.rpow_one]
          rw [hlhs, hrhs1, hrhs2] at h; exact h
        have hEX_ge : ratio ≤ (∑ y : β, QYStar W y * (X y) ^ s) ^ (1 / s) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hEg_pos _)).mpr (hEgX ▸ hholder)
        have hEXs_ge : ratio ^ s ≤ ∑ y : β, QYStar W y * (X y) ^ s := by
          have hnonneg : 0 ≤ ∑ y : β, QYStar W y * (X y) ^ s :=
            Finset.sum_nonneg fun y _ => mul_nonneg (QYStar_nonneg W y) (Real.rpow_nonneg (hX0 y) _)
          have hpow := Real.rpow_le_rpow hratio_pos.le hEX_ge hs0.le
          rw [← Real.rpow_mul hnonneg, one_div_mul_cancel (ne_of_gt hs0), Real.rpow_one] at hpow
          exact hpow
        have hstep1 := step1_change_of_measure W hs0 P
        have hz : 0 < 1 + bhatt W := by have := hW.1; linarith
        have h2s : 0 < (2 : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos zero_lt_two _
        have hZ_ge : (1 + bhatt W) / (2 : ℝ) ^ (s - 1) * ratio ^ s ≤ gallagerZ W s P := by
          have h1 : ratio ^ s ≤ (2 : ℝ) ^ (s - 1) * gallagerZ W s P / (1 + bhatt W) := hstep1 ▸ hEXs_ge
          have h2 := (le_div_iff₀ hz).mp h1
          rw [div_mul_eq_mul_div, div_le_iff₀ h2s]; linarith
        have hlog := log2_le_log2 (mul_pos (div_pos hz h2s) (Real.rpow_pos_of_pos hratio_pos _)) hZ_ge
        rw [log2_mul (ne_of_gt (div_pos hz h2s)) (ne_of_gt (Real.rpow_pos_of_pos hratio_pos _)),
            log2_div (ne_of_gt hz) (ne_of_gt h2s), log2_two_rpow, log2_rpow hratio_pos] at hlog
        unfold gallagerE0 aParam
        change -log2 (gallagerZ W s P) ≤ _
        have : s - 1 = ρ := by unfold s; ring
        linarith
      refine lt_of_le_of_lt hAW_le ?_
      unfold supportingMid
      have hlog_lt := log2_lt_log2 (Real.exp_pos _) hratio_gt
      have hlog_exp : log2 (Real.exp (∑ y : β, QYStar W y * Real.log (uWeight r (alphaPost W y)))) =
          ∑ y : β, QYStar W y * log2 (uWeight r (alphaPost W y)) := by
        unfold log2; rw [Real.log_exp, Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hlog_exp] at hlog_lt
      nlinarith [hs0]

/-- Pointwise upper bound `gallagerE0 W ρ P ≤ supportingMid W ρ` for any `P : ProbDist Bool`. -/
lemma gallagerE0_le_supportingMid {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) {ρ : ℝ} (hρ : 0 ≤ ρ) (P : ProbDist Bool) :
    gallagerE0 W ρ P ≤ supportingMid W ρ := by
  have hAW := (thm_supporting_line_bounds W hW hρ).1
  -- `gallagerE0 W ρ P ≤ supportingMid W ρ` directly via `AW_le`? Wait: we need `BddAbove` for `le_csSup`.
  -- Bound `gallagerZ W (1 + ρ) P ≥ (1 / Fintype.card β)^ρ` by Jensen on `t^{1 + ρ}`,
  -- or simpler: `gallagerZ W (1 + ρ) P` is bounded below uniformly in `P`!
  -- Actually for `ρ = 0`, `gallagerE0 = 0 ≤ supportingMid`; for `ρ > 0`, `P` is a convex combination of `false` and `true`.
  -- Let's prove `BddAbove` directly: `gallagerZ W (1 + ρ) P ≥ (1 / 2)^{1 + ρ} * (min_y?)`? No:
  -- For any `P`, either `P.pmf false ≥ 1/2` or `P.pmf true ≥ 1/2`.
  -- If `P.pmf x ≥ 1/2`, then `∑_y (∑_{x'} P(x') W(y|x')^{1/s})^s ≥ ∑_y ((1/2) W(y|x)^{1/s})^s = (1/2)^s * ∑_y W(y|x) = (1/2)^s`!
  have hZ_lb : ((1 : ℝ) / 2) ^ (1 + ρ) ≤ gallagerZ W (1 + ρ) P := by
    unfold gallagerZ
    have hs : 0 < 1 + ρ := by linarith
    have hsumP : P.pmf false + P.pmf true = 1 := by
      have := P.sum_one; rw [Fintype.sum_bool] at this; linarith
    have hex : ∃ x₀ : Bool, (1 : ℝ) / 2 ≤ P.pmf x₀ := by
      by_cases h : (1 : ℝ) / 2 ≤ P.pmf false
      · exact ⟨false, h⟩
      · exact ⟨true, by linarith⟩
    obtain ⟨x₀, hx0⟩ := hex
    calc ((1 : ℝ) / 2) ^ (1 + ρ) = ((1 : ℝ) / 2) ^ (1 + ρ) * ∑ y : β, W.trans x₀ y := by
            rw [W.sum_one, mul_one]
      _ = ∑ y : β, ((1 : ℝ) / 2 * (W.trans x₀ y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (W.nonneg x₀ y) _),
                ← Real.rpow_mul (W.nonneg x₀ y), one_div_mul_cancel (ne_of_gt hs), Real.rpow_one]
      _ ≤ ∑ y : β, (∑ x : Bool, P.pmf x * (W.trans x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
            refine Finset.sum_le_sum fun y _ => Real.rpow_le_rpow
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (W.nonneg x₀ y) _)) ?_ hs.le
            have hle1 : (1 : ℝ) / 2 * (W.trans x₀ y) ^ (1 / (1 + ρ)) ≤
                P.pmf x₀ * (W.trans x₀ y) ^ (1 / (1 + ρ)) :=
              mul_le_mul_of_nonneg_right hx0 (Real.rpow_nonneg (W.nonneg x₀ y) _)
            have hle2 : P.pmf x₀ * (W.trans x₀ y) ^ (1 / (1 + ρ)) ≤
                ∑ x : Bool, P.pmf x * (W.trans x y) ^ (1 / (1 + ρ)) :=
              Finset.single_le_sum (fun x _ => mul_nonneg (P.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _))
                (Finset.mem_univ x₀)
            exact hle1.trans hle2
  have hbdd : BddAbove { v : ℝ | ∃ Q : ProbDist Bool, v = gallagerE0 W ρ Q } := by
    refine ⟨1 + ρ, ?_⟩
    rintro v ⟨Q, rfl⟩
    unfold gallagerE0
    have hZ_lbQ : ((1 : ℝ) / 2) ^ (1 + ρ) ≤ gallagerZ W (1 + ρ) Q := by
      unfold gallagerZ
      have hs : 0 < 1 + ρ := by linarith
      have hsumQ : Q.pmf false + Q.pmf true = 1 := by
        have := Q.sum_one; rw [Fintype.sum_bool] at this; linarith
      have hex : ∃ x₀ : Bool, (1 : ℝ) / 2 ≤ Q.pmf x₀ := by
        by_cases h : (1 : ℝ) / 2 ≤ Q.pmf false
        · exact ⟨false, h⟩
        · exact ⟨true, by linarith⟩
      obtain ⟨x₀, hx0⟩ := hex
      calc ((1 : ℝ) / 2) ^ (1 + ρ) = ((1 : ℝ) / 2) ^ (1 + ρ) * ∑ y : β, W.trans x₀ y := by
              rw [W.sum_one, mul_one]
        _ = ∑ y : β, ((1 : ℝ) / 2 * (W.trans x₀ y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (W.nonneg x₀ y) _),
                  ← Real.rpow_mul (W.nonneg x₀ y), one_div_mul_cancel (ne_of_gt hs), Real.rpow_one]
        _ ≤ ∑ y : β, (∑ x : Bool, Q.pmf x * (W.trans x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
              refine Finset.sum_le_sum fun y _ => Real.rpow_le_rpow
                (mul_nonneg (by norm_num) (Real.rpow_nonneg (W.nonneg x₀ y) _)) ?_ hs.le
              have hle1 : (1 : ℝ) / 2 * (W.trans x₀ y) ^ (1 / (1 + ρ)) ≤
                  Q.pmf x₀ * (W.trans x₀ y) ^ (1 / (1 + ρ)) :=
                mul_le_mul_of_nonneg_right hx0 (Real.rpow_nonneg (W.nonneg x₀ y) _)
              have hle2 : Q.pmf x₀ * (W.trans x₀ y) ^ (1 / (1 + ρ)) ≤
                  ∑ x : Bool, Q.pmf x * (W.trans x y) ^ (1 / (1 + ρ)) :=
                Finset.single_le_sum (fun x _ => mul_nonneg (Q.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _))
                  (Finset.mem_univ x₀)
              exact hle1.trans hle2
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hZ_lbQ
    rw [log2_rpow (by norm_num), one_div, log2_inv, log2_two] at hlog
    linarith
  exact (le_csSup hbdd ⟨P, rfl⟩).trans hAW

/-- Derivative of `ρ ↦ gallagerE0 W ρ ProbDist.uniform` at `ρ = 1` equals `tWStar W`. -/
lemma hasDerivAt_gallagerE0_uniform_one {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) :
    HasDerivAt (fun ρ => gallagerE0 W ρ ProbDist.uniform) (tWStar W) 1 := by
  have hu : ∀ b : Bool, (ProbDist.uniform : ProbDist Bool).pmf b = 1 / 2 := fun b => by
    show (1 : ℝ) / (Fintype.card Bool : ℝ) = 1 / 2; simp
  -- Differentiate each `y`-summand of `gallagerZ W (1 + ρ) uniform` at `ρ = 1`
  have hterm_deriv : ∀ y : β,
      HasDerivAt (fun ρ : ℝ => (∑ x : Bool, (ProbDist.uniform : ProbDist Bool).pmf x *
          (W.trans x y) ^ (1 / (1 + ρ))) ^ (1 + ρ))
        ((1 / 2) * (1 + bhatt W) * QYStar W y * Real.log 2 * (binaryEntropy (alphaPost W y) - 1)) 1 := by
    intro y
    set p0 := W.trans false y
    set p1 := W.trans true y
    have hp0 : 0 ≤ p0 := W.nonneg false y
    have hp1 : 0 ≤ p1 := W.nonneg true y
    have hfun : (fun ρ : ℝ => (∑ x : Bool, (ProbDist.uniform : ProbDist Bool).pmf x *
        (W.trans x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)) =
        fun ρ : ℝ => ((1 / 2) * p1 ^ (1 / (1 + ρ)) + (1 / 2) * p0 ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
      ext ρ; simp [hu, p0, p1]
    rw [hfun]
    rcases eq_or_lt_of_le hp0 with hp0z | hp0p
    · rcases eq_or_lt_of_le hp1 with hp1z | hp1p
      · -- Both `p0 = 0` and `p1 = 0`
        have h_eq : (fun ρ : ℝ => ((1 / 2) * p1 ^ (1 / (1 + ρ)) + (1 / 2) * p0 ^ (1 / (1 + ρ))) ^ (1 + ρ)) =ᶠ[𝓝 (1 : ℝ)]
            fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with ρ hρ
          have hρ0 : 0 < ρ := Set.mem_Ioi.mp hρ
          have h1ρ : 1 + ρ ≠ 0 := by linarith
          have hinv : 1 / (1 + ρ) ≠ 0 := one_div_ne_zero h1ρ
          rw [← hp0z, ← hp1z, Real.zero_rpow hinv, mul_zero, add_zero, Real.zero_rpow h1ρ]
        have hQ0 : QYStar W y = 0 := by
          unfold QYStar; rw [show W.trans false y = 0 from hp0z.symm, show W.trans true y = 0 from hp1z.symm]; simp
        rw [hQ0]; simp only [mul_zero, zero_mul]
        exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h_eq
      · -- `p0 = 0`, `p1 > 0`
        have h_eq : (fun ρ : ℝ => ((1 / 2) * p1 ^ (1 / (1 + ρ)) + (1 / 2) * p0 ^ (1 / (1 + ρ))) ^ (1 + ρ)) =ᶠ[𝓝 (1 : ℝ)]
            fun ρ : ℝ => (1 / 2 : ℝ) ^ (1 + ρ) * p1 := by
          filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with ρ hρ
          have hρ0 : 0 < ρ := Set.mem_Ioi.mp hρ
          have h1ρ : 0 < 1 + ρ := by linarith
          rw [← hp0z, Real.zero_rpow (ne_of_gt (one_div_pos.mpr h1ρ)), mul_zero, add_zero,
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hp1 _),
              ← Real.rpow_mul hp1, one_div_mul_cancel (ne_of_gt h1ρ), Real.rpow_one]
        have hd : HasDerivAt (fun ρ : ℝ => (1 / 2 : ℝ) ^ (1 + ρ) * p1)
            (((1 / 2 : ℝ) ^ (1 + (1 : ℝ)) * Real.log (1 / 2)) * p1) 1 := by
          have h_exp : (fun ρ : ℝ => (1 / 2 : ℝ) ^ (1 + ρ) * p1) =
              fun ρ : ℝ => Real.exp (Real.log (1 / 2) * (1 + ρ)) * p1 := by
            ext ρ; rw [Real.rpow_def_of_pos (by norm_num)]
          rw [h_exp]
          have h1 := ((((hasDerivAt_id (1 : ℝ)).const_add 1).const_mul (Real.log (1 / 2))).exp).mul_const p1
          refine h1.congr_deriv ?_
          dsimp only [id]
          rw [← Real.rpow_def_of_pos (by norm_num)]; ring
        refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
        have hα0 : alphaPost W y = 0 := by
          unfold alphaPost; rw [show W.trans false y = 0 from hp0z.symm]; simp
        have hQ1 : (1 / 2) * (1 + bhatt W) * QYStar W y = p1 / 4 := by
          unfold QYStar
          rw [show W.trans false y = 0 from hp0z.symm, Real.sqrt_zero, zero_add,
              Real.sq_sqrt hp1]
          have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
          field_simp [h1z]; ring
        rw [hα0, binaryEntropy_zero, hQ1, one_div, Real.log_inv]
        norm_num; ring
    · rcases eq_or_lt_of_le hp1 with hp1z | hp1p
      · -- `p0 > 0`, `p1 = 0`
        have h_eq : (fun ρ : ℝ => ((1 / 2) * p1 ^ (1 / (1 + ρ)) + (1 / 2) * p0 ^ (1 / (1 + ρ))) ^ (1 + ρ)) =ᶠ[𝓝 (1 : ℝ)]
            fun ρ : ℝ => (1 / 2 : ℝ) ^ (1 + ρ) * p0 := by
          filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with ρ hρ
          have hρ0 : 0 < ρ := Set.mem_Ioi.mp hρ
          have h1ρ : 0 < 1 + ρ := by linarith
          rw [← hp1z, Real.zero_rpow (ne_of_gt (one_div_pos.mpr h1ρ)), mul_zero, zero_add,
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hp0 _),
              ← Real.rpow_mul hp0, one_div_mul_cancel (ne_of_gt h1ρ), Real.rpow_one]
        have hd : HasDerivAt (fun ρ : ℝ => (1 / 2 : ℝ) ^ (1 + ρ) * p0)
            (((1 / 2 : ℝ) ^ (1 + (1 : ℝ)) * Real.log (1 / 2)) * p0) 1 := by
          have h_exp : (fun ρ : ℝ => (1 / 2 : ℝ) ^ (1 + ρ) * p0) =
              fun ρ : ℝ => Real.exp (Real.log (1 / 2) * (1 + ρ)) * p0 := by
            ext ρ; rw [Real.rpow_def_of_pos (by norm_num)]
          rw [h_exp]
          have h1 := ((((hasDerivAt_id (1 : ℝ)).const_add 1).const_mul (Real.log (1 / 2))).exp).mul_const p0
          refine h1.congr_deriv ?_
          dsimp only [id]
          rw [← Real.rpow_def_of_pos (by norm_num)]; ring
        refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
        have hα1 : alphaPost W y = 1 := by
          unfold alphaPost
          have hs0 : Real.sqrt (W.trans false y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp0p)
          rw [show W.trans true y = 0 from hp1z.symm, Real.sqrt_zero, add_zero, if_neg hs0, div_self hs0]
        have hQ0 : (1 / 2) * (1 + bhatt W) * QYStar W y = p0 / 4 := by
          unfold QYStar
          rw [show W.trans true y = 0 from hp1z.symm, Real.sqrt_zero, add_zero, Real.sq_sqrt hp0]
          have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
          field_simp [h1z]; ring
        rw [hα1, binaryEntropy_one, hQ0, one_div, Real.log_inv]
        norm_num; ring
      · -- Both `p0 > 0` and `p1 > 0`
        set g : ℝ → ℝ := fun ρ => (1 / 2) * p1 ^ (1 / (1 + ρ)) + (1 / 2) * p0 ^ (1 / (1 + ρ))
        have hg1 : g 1 = (Real.sqrt p1 + Real.sqrt p0) / 2 := by
          unfold g; norm_num [← Real.sqrt_eq_rpow]; ring
        have hg1_pos : 0 < g 1 := by rw [hg1]; positivity
        have hinv_d : HasDerivAt (fun ρ : ℝ => 1 / (1 + ρ)) (-(1 / 4)) 1 := by
          have h1 : HasDerivAt (fun ρ : ℝ => 1 + ρ) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
          have h2 := h1.inv (by norm_num : (1 : ℝ) + 1 ≠ 0)
          convert h2 using 1 <;> [ext x; norm_num]
          simp [one_div]
        have hd_p1 : HasDerivAt (fun ρ : ℝ => p1 ^ (1 / (1 + ρ))) (Real.sqrt p1 * Real.log p1 * (-(1 / 4))) 1 := by
          have h_exp : (fun ρ : ℝ => p1 ^ (1 / (1 + ρ))) = fun ρ : ℝ => Real.exp (Real.log p1 * (1 / (1 + ρ))) := by
            ext ρ; rw [Real.rpow_def_of_pos hp1p]
          rw [h_exp]
          have h := (hinv_d.const_mul (Real.log p1)).exp
          refine h.congr_deriv ?_
          rw [← Real.rpow_def_of_pos hp1p]
          norm_num [← Real.sqrt_eq_rpow]; ring
        have hd_p0 : HasDerivAt (fun ρ : ℝ => p0 ^ (1 / (1 + ρ))) (Real.sqrt p0 * Real.log p0 * (-(1 / 4))) 1 := by
          have h_exp : (fun ρ : ℝ => p0 ^ (1 / (1 + ρ))) = fun ρ : ℝ => Real.exp (Real.log p0 * (1 / (1 + ρ))) := by
            ext ρ; rw [Real.rpow_def_of_pos hp0p]
          rw [h_exp]
          have h := (hinv_d.const_mul (Real.log p0)).exp
          refine h.congr_deriv ?_
          rw [← Real.rpow_def_of_pos hp0p]
          norm_num [← Real.sqrt_eq_rpow]; ring
        have hdg : HasDerivAt g
            ((1 / 2) * (Real.sqrt p1 * Real.log p1 * (-(1 / 4))) +
             (1 / 2) * (Real.sqrt p0 * Real.log p0 * (-(1 / 4)))) 1 :=
          (hd_p1.const_mul (1 / 2)).add (hd_p0.const_mul (1 / 2))
        have hd_exp : HasDerivAt (fun ρ : ℝ => Real.exp ((1 + ρ) * Real.log (g ρ)))
            (Real.exp ((1 + (1 : ℝ)) * Real.log (g 1)) *
              (1 * Real.log (g 1) + (1 + (1 : ℝ)) *
                (((1 / 2) * (Real.sqrt p1 * Real.log p1 * (-(1 / 4))) +
                  (1 / 2) * (Real.sqrt p0 * Real.log p0 * (-(1 / 4)))) / g 1))) 1 := by
          have h1 : HasDerivAt (fun ρ : ℝ => 1 + ρ) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
          have h2 := hdg.log (ne_of_gt hg1_pos)
          exact (h1.mul h2).exp
        have h_eq : (fun ρ : ℝ => (g ρ) ^ (1 + ρ)) =ᶠ[𝓝 (1 : ℝ)] fun ρ : ℝ => Real.exp ((1 + ρ) * Real.log (g ρ)) := by
          filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with ρ hρ
          have hgρ : 0 < g ρ := by
            unfold g; positivity
          rw [Real.rpow_def_of_pos hgρ, mul_comm]
        refine (hd_exp.congr_of_eventuallyEq h_eq).congr_deriv ?_
        -- Algebra: simplify to `(1/2)(1 + z) Q_Y^*(y) * ln 2 * (h₂(α(y)) - 1)`
        set s0 := Real.sqrt p0
        set s1 := Real.sqrt p1
        have hs0 : 0 < s0 := Real.sqrt_pos.mpr hp0p
        have hs1 : 0 < s1 := Real.sqrt_pos.mpr hp1p
        have hs01 : 0 < s0 + s1 := by linarith
        have hα_val : alphaPost W y = s0 / (s0 + s1) := by
          unfold alphaPost; rw [if_neg (ne_of_gt hs01)]
        have h1mα_val : 1 - alphaPost W y = s1 / (s0 + s1) := by
          rw [hα_val]; field_simp [ne_of_gt hs01]; ring
        have hα0 : 0 < alphaPost W y := by rw [hα_val]; positivity
        have hα1 : alphaPost W y < 1 := by rw [hα_val]; exact (div_lt_one hs01).mpr (by linarith)
        have hQ_val : (1 / 2) * (1 + bhatt W) * QYStar W y = (s0 + s1) ^ 2 / 4 := by
          unfold QYStar
          have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
          field_simp [h1z]; ring
        have hexp_val : Real.exp ((1 + (1 : ℝ)) * Real.log (g 1)) = (s0 + s1) ^ 2 / 4 := by
          rw [show (1 + (1 : ℝ)) * Real.log (g 1) = Real.log (g 1) * (2 : ℝ) by ring,
              ← Real.rpow_def_of_pos hg1_pos, hg1, Real.rpow_two]
          ring
        have hlogp0 : Real.log p0 = 2 * Real.log s0 := by
          rw [← Real.sq_sqrt hp0, Real.log_pow]; simp [s0]
        have hlogp1 : Real.log p1 = 2 * Real.log s1 := by
          rw [← Real.sq_sqrt hp1, Real.log_pow]; simp [s1]
        have hh2_val : Real.log 2 * (binaryEntropy (alphaPost W y) - 1) =
            Real.log ((s0 + s1) / 2) - (s0 * Real.log s0 + s1 * Real.log s1) / (s0 + s1) := by
          rw [binaryEntropy_eq_of_mem_Ioo hα0 hα1]
          unfold log2
          have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
          rw [h1mα_val, hα_val, Real.log_div (ne_of_gt hs0) (ne_of_gt hs01),
              Real.log_div (ne_of_gt hs1) (ne_of_gt hs01), Real.log_div (ne_of_gt hs01) two_ne_zero]
          field_simp [hln2, ne_of_gt hs01]
          ring
        rw [hQ_val, hexp_val, hg1, hlogp0, hlogp1, mul_assoc ((s0 + s1) ^ 2 / 4), hh2_val]
        have hcomm : (s1 + s0) / 2 = (s0 + s1) / 2 := by ring
        rw [hcomm]
        field_simp [ne_of_gt hs01]
        ring
  -- Sum over `y : β` to get `HasDerivAt (fun ρ => gallagerZ W (1 + ρ) uniform) (-(1/2)(1+z) ln 2 * tWStar W) 1`
  have hZ_deriv : HasDerivAt (fun ρ : ℝ => gallagerZ W (1 + ρ) ProbDist.uniform)
      (-(1 / 2) * (1 + bhatt W) * Real.log 2 * tWStar W) 1 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => hterm_deriv y)
    refine hsum.congr_deriv ?_
    have hfac : ∑ y : β, (1 / 2) * (1 + bhatt W) * QYStar W y * Real.log 2 *
        (binaryEntropy (alphaPost W y) - 1) =
        (1 / 2) * (1 + bhatt W) * Real.log 2 *
          ((∑ y : β, QYStar W y * binaryEntropy (alphaPost W y)) - ∑ y : β, QYStar W y) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hfac, QYStar_sum_one W]
    unfold tWStar; ring
  -- Compose with `-log₂` at `Z(2, U) = (1 + z) / 2`
  have hZ1 : gallagerZ W (1 + (1 : ℝ)) ProbDist.uniform = (1 + bhatt W) / 2 := by
    have h := gallagerE0_one_uniform W
    unfold gallagerE0 aParam at h
    have hpos : 0 < gallagerZ W (1 + (1 : ℝ)) ProbDist.uniform := by
      -- Since `gallagerE0 = aParam`, `log2 Z = log2 ((1+z)/2)`
      have hsum : ∀ y : β, 0 ≤ (∑ x : Bool, (ProbDist.uniform : ProbDist Bool).pmf x *
          (W.trans x y) ^ (1 / (1 + (1 : ℝ)))) ^ (1 + (1 : ℝ)) := fun y =>
        Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
          mul_nonneg (ProbDist.uniform.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)) _
      have hge := step1_change_of_measure W (s := 2) zero_lt_two ProbDist.uniform
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11]
      -- Directly from `gallagerE0_one_uniform`
      have hlog : log2 (gallagerZ W 2 ProbDist.uniform) = log2 ((1 + bhatt W) / 2) := by
        rw [h11] at h
        rw [log2_div (by have := hW.1; linarith) two_ne_zero, log2_two]
        linarith
      -- Wait: `gallagerZ W 2 uniform > 0` because `0 < bhatt W`
      have hZ_pos : 0 < gallagerZ W 2 ProbDist.uniform := by
        have hstep := step1_change_of_measure W (s := 2) zero_lt_two ProbDist.uniform
        have h1 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
        rw [h1] at hstep
        have hrhs : ∑ y : β, QYStar W y *
            (2 * (ProbDist.uniform : ProbDist Bool).pmf false * (alphaPost W y) ^ (2 / (2 : ℝ)) +
             2 * (ProbDist.uniform : ProbDist Bool).pmf true * (1 - alphaPost W y) ^ (2 / (2 : ℝ))) ^ (2 : ℝ) = 1 := by
          have ht : ∀ y : β, (2 * (ProbDist.uniform : ProbDist Bool).pmf false * (alphaPost W y) ^ (2 / (2 : ℝ)) +
              2 * (ProbDist.uniform : ProbDist Bool).pmf true * (1 - alphaPost W y) ^ (2 / (2 : ℝ))) ^ (2 : ℝ) = 1 := by
            intro y; rw [hu false, hu true, div_self two_ne_zero, Real.rpow_one, Real.rpow_one]; norm_num
          simp_rw [ht, mul_one, QYStar_sum_one W]
        rw [hrhs] at hstep
        have hz : 0 < 1 + bhatt W := by have := hW.1; linarith
        have := (div_eq_iff (ne_of_gt hz)).mp hstep
        linarith
      exact hZ_pos
    have hlog : Real.log (gallagerZ W (1 + (1 : ℝ)) ProbDist.uniform) = Real.log ((1 + bhatt W) / 2) := by
      unfold log2 at h
      have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      rw [Real.log_div (by have := hW.1; linarith) two_ne_zero]
      have h1 : Real.log (gallagerZ W (1 + (1 : ℝ)) ProbDist.uniform) / Real.log 2 =
          Real.log (1 + bhatt W) / Real.log 2 - 1 := by linarith
      have h2 := congr_arg (· * Real.log 2) h1
      field_simp [hln2] at h2 ⊢
      linarith
    exact Real.log_injOn_pos hpos (by have := hW.1; linarith : (0 : ℝ) < (1 + bhatt W) / 2) hlog
  have hZ1_pos : 0 < gallagerZ W (1 + (1 : ℝ)) ProbDist.uniform := by
    rw [hZ1]; have := hW.1; linarith
  have hE0_deriv : HasDerivAt (fun ρ : ℝ => -log2 (gallagerZ W (1 + ρ) ProbDist.uniform)) (tWStar W) 1 := by
    have h1 := ((hZ_deriv.log (ne_of_gt hZ1_pos)).div_const (Real.log 2)).neg
    refine h1.congr_deriv ?_
    rw [hZ1]
    have h1z : 1 + bhatt W ≠ 0 := by have := hW.1; linarith
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp [h1z, hln2]
  exact hE0_deriv

/-- **Theorem 1 (Differentiability at `ρ = 1`):** `HasDerivAt (AW W) (tWStar W) 1`. -/
theorem thm_supporting_line_deriv {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) :
    HasDerivAt (AW W) (tWStar W) 1 := by
  -- Squeeze `AW W` between `E_0(·, U; W)` and `a_z + (ρ - 1) * t_W^*`
  have hE0_deriv := hasDerivAt_gallagerE0_uniform_one W hW
  rw [hasDerivAt_iff_tendsto_slope_zero] at hE0_deriv ⊢
  have hAW1 : AW W 1 = aParam (bhatt W) := AW_one_eq_az W
  have hE01 : gallagerE0 W 1 ProbDist.uniform = aParam (bhatt W) := gallagerE0_one_uniform W
  -- On `t ∈ (-1/2, 1/2) \ {0}`, `slope (E0 U) 1 t ≤ slope AW 1 t ≤ tWStar W` for `t > 0`,
  -- and `tWStar W ≤ slope AW 1 t ≤ slope (E0 U) 1 t` for `t < 0`.
  have hE0_le_AW : ∀ ρ : ℝ, 0 ≤ ρ → gallagerE0 W ρ ProbDist.uniform ≤ AW W ρ := by
    intro ρ hρ
    unfold AW
    have hbdd : BddAbove { v : ℝ | ∃ P : ProbDist Bool, v = gallagerE0 W ρ P } :=
      ⟨supportingMid W ρ, by rintro v ⟨P, rfl⟩; exact gallagerE0_le_supportingMid W hW hρ P⟩
    exact le_csSup hbdd ⟨ProbDist.uniform, rfl⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hE0_deriv ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hE0_deriv ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun t ht0 htdist => ?_⟩
  have ht_lt_δ : dist t 0 < δ := lt_of_lt_of_le htdist (min_le_left _ _)
  have ht_lt_half : |t| < 1 / 2 := by simpa [Real.dist_eq] using lt_of_lt_of_le htdist (min_le_right _ _)
  have h1pt : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht_lt_half).1]
  have hlow := hE0_le_AW (1 + t) h1pt
  have hhigh := (thm_supporting_line_bounds W hW h1pt).1.trans (thm_supporting_line_bounds W hW h1pt).2
  have hball_t := hball ht0 ht_lt_δ
  rw [Real.dist_eq, smul_eq_mul, hE01] at hball_t
  rw [Real.dist_eq, smul_eq_mul, hAW1]
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · -- `t < 0`: `tWStar W ≤ t⁻¹ * (AW (1 + t) - a_z) ≤ t⁻¹ * (E0(1 + t) - a_z)`
    have h1 : tWStar W ≤ t⁻¹ * (AW W (1 + t) - aParam (bhatt W)) := by
      have : AW W (1 + t) - aParam (bhatt W) ≤ t * tWStar W := by linarith
      have := mul_le_mul_of_nonpos_left this (inv_neg''.mpr htneg).le
      rwa [inv_mul_cancel_left₀ ht0] at this
    have h2 : t⁻¹ * (AW W (1 + t) - aParam (bhatt W)) ≤
        t⁻¹ * (gallagerE0 W (1 + t) ProbDist.uniform - aParam (bhatt W)) :=
      mul_le_mul_of_nonpos_left (by linarith) (inv_neg''.mpr htneg).le
    rw [abs_lt] at hball_t ⊢
    constructor <;> linarith
  · -- `t > 0`: `t⁻¹ * (E0(1 + t) - a_z) ≤ t⁻¹ * (AW (1 + t) - a_z) ≤ tWStar W`
    have h1 : t⁻¹ * (gallagerE0 W (1 + t) ProbDist.uniform - aParam (bhatt W)) ≤
        t⁻¹ * (AW W (1 + t) - aParam (bhatt W)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr htpos).le
    have h2 : t⁻¹ * (AW W (1 + t) - aParam (bhatt W)) ≤ tWStar W := by
      have : AW W (1 + t) - aParam (bhatt W) ≤ t * tWStar W := by linarith
      have := mul_le_mul_of_nonneg_left this (inv_pos.mpr htpos).le
      rwa [inv_mul_cancel_left₀ ht0] at this
    rw [abs_lt] at hball_t ⊢
    constructor <;> linarith

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
