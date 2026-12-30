import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Basics
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FragmentationHelpers

/-!
# Multiscale Mask-Information Building Blocks & Appendix A `L²` Linearization

Prepares Steps 1–2 of Theorem 1 (`thm:multiscale-mask`) and Appendix A (`app:lin`):
1. Binary KL quadratic lower bound `ψ(t) ≥ ((1 - p) / (2 r ln 2)) (t - r)²` on `[0, r / (1 - p)]`.
2. Coupled mask distribution `(B, E)` with `D_i = B_i E_i`, posterior variance reduction
   `I(B; Z) ≥ (r / (2 (1 - p) ln 2)) ∑ e_i` (eq. (225)), and Cauchy--Schwarz covariance
   inequality `Cov(T(Z), ∑ v_i D_i)² ≤ Var(T(Z)) (∑ v_i²) (∑ e_i)` (eq. (229)).
3. Triangular window `triG`, cell statistic `cellStat`, and Appendix A `L²` linearization
   `‖E_I‖₂ ≤ C₀ √W` (`C₀ = 16/a² + 13/(2a) + 5/4`) via `CitedInputs.DoobMaximalBernoulli`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Step 1a: Binary KL divergence quadratic lower bound -/

/-- Binary KL divergence `ψ_r(t) = t log₂(t/r) + (1 - t) log₂((1 - t)/(1 - r))` with `0 log 0 = 0`. -/
noncomputable def binaryKL (r t : ℝ) : ℝ :=
  (if t ≤ 0 then 0 else t * log2 (t / r)) +
  (if 1 - t ≤ 0 then 0 else (1 - t) * log2 ((1 - t) / (1 - r)))

lemma binaryKL_self {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : binaryKL r r = 0 := by
  unfold binaryKL
  rw [if_neg (not_le.mpr hr0), if_neg (not_le.mpr (by linarith : 0 < 1 - r)),
    div_self hr0.ne', div_self (by linarith : 1 - r ≠ 0)]
  simp [log2]

set_option maxHeartbeats 400000 in
/-- Quadratic lower bound on binary KL divergence: for `0 < p < q ≤ 1`, `u = p / q`, `r = 1 - u`,
and `t ∈ [0, r / (1 - p)]`, `((1 - p) / (2 r ln 2)) (t - r)² ≤ binaryKL r t`. -/
lemma binaryKL_ge_quad {p q t : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ (1 - p / q) / (1 - p)) :
    ((1 - p) / (2 * (1 - p / q) * Real.log 2)) * (t - (1 - p / q)) ^ 2 ≤ binaryKL (1 - p / q) t := by
  set u : ℝ := p / q
  set r : ℝ := 1 - u
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hp1 : p < 1 := lt_of_lt_of_le hpq hq1
  have hu0 : 0 < u := div_pos hp0 hq0
  have hu1 : u < 1 := (div_lt_one hq0).mpr hpq
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1mp : 0 < 1 - p := by linarith
  have hmax_le1 : r / (1 - p) ≤ 1 := by
    rw [div_le_one h1mp]
    dsimp [r, u]
    have hpu : p ≤ p / q := by rw [le_div_iff₀ hq0]; nlinarith
    linarith
  have ht_le1 : t ≤ 1 := ht1.trans hmax_le1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := (1 - p) / (2 * r * Real.log 2)
  let φ : ℝ → ℝ := fun s => binaryKL r s - c * (s - r) ^ 2
  -- Show φ is continuous on [0, 1] and differentiable on (0, 1) with φ'(s) = log₂(s/r) - log₂((1-s)/(1-r)) - 2 c (s - r)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => if s ≤ 0 then 0 else s * log2 (s / r)) (Set.Icc 0 1) := by
      have heq : Set.EqOn (fun s : ℝ => if s ≤ 0 then 0 else s * log2 (s / r))
          (fun s : ℝ => (s * Real.log s - s * Real.log r) / Real.log 2) (Set.Icc 0 1) := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with rfl | hsp
        · simp
        · dsimp only; rw [if_neg (not_le.mpr hsp)]; unfold log2
          rw [Real.log_div hsp.ne' hr0.ne']; ring
      refine ContinuousOn.congr ?_ heq
      have hmul : ContinuousOn (fun s : ℝ => s * Real.log s) (Set.Icc 0 1) :=
        Real.continuous_mul_log.continuousOn
      exact (hmul.sub (continuousOn_id.mul continuousOn_const)).div_const _
    have h2 : ContinuousOn (fun s : ℝ => if 1 - s ≤ 0 then 0 else (1 - s) * log2 ((1 - s) / (1 - r))) (Set.Icc 0 1) := by
      have heq : Set.EqOn (fun s : ℝ => if 1 - s ≤ 0 then 0 else (1 - s) * log2 ((1 - s) / (1 - r)))
          (fun s : ℝ => ((1 - s) * Real.log (1 - s) - (1 - s) * Real.log (1 - r)) / Real.log 2) (Set.Icc 0 1) := fun s hs => by
        rcases eq_or_lt_of_le (sub_nonneg.mpr hs.2) with h0 | hsp
        · have hs1 : s = 1 := by linarith
          subst hs1; simp
        · dsimp only; rw [if_neg (not_le.mpr hsp)]; unfold log2
          rw [Real.log_div hsp.ne' (by linarith : 1 - r ≠ 0)]; ring
      refine ContinuousOn.congr ?_ heq
      have h1ms : ContinuousOn (fun s : ℝ => 1 - s) (Set.Icc 0 1) := continuousOn_const.sub continuousOn_id
      have hmul : ContinuousOn (fun s : ℝ => (1 - s) * Real.log (1 - s)) (Set.Icc 0 1) :=
        Real.continuous_mul_log.comp_continuousOn h1ms
      exact (hmul.sub (h1ms.mul continuousOn_const)).div_const _
    have h3 : ContinuousOn (fun s : ℝ => c * (s - r) ^ 2) (Set.Icc 0 1) := by fun_prop
    exact (h1.add h2).sub h3
  -- Derivative of φ on (0, 1)
  let φ' : ℝ → ℝ := fun s => log2 (s / r) - log2 ((1 - s) / (1 - r)) - 2 * c * (s - r)
  have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs => by
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun x : ℝ => if x ≤ 0 then 0 else x * log2 (x / r))
        (log2 (s / r) + 1 / Real.log 2) s := by
      have heq : (fun x : ℝ => if x ≤ 0 then 0 else x * log2 (x / r)) =ᶠ[𝓝 s]
          (fun x : ℝ => (x * Real.log x - x * Real.log r) / Real.log 2) := by
        filter_upwards [Ioi_mem_nhds hs0] with x hx
        rw [if_neg (not_le.mpr hx)]; unfold log2; rw [Real.log_div hx.ne' hr0.ne']; ring
      have ha : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log s + s * s⁻¹) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_log hs0.ne')
      have hb : HasDerivAt (fun x : ℝ => x * Real.log r) (1 * Real.log r) s :=
        (hasDerivAt_id s).mul_const _
      refine (((ha.sub hb).div_const (Real.log 2)).congr_deriv ?_).congr_of_eventuallyEq heq
      unfold log2; rw [Real.log_div hs0.ne' hr0.ne', mul_inv_cancel₀ hs0.ne']; ring
    have hd2 : HasDerivAt (fun x : ℝ => if 1 - x ≤ 0 then 0 else (1 - x) * log2 ((1 - x) / (1 - r)))
        (-(log2 ((1 - s) / (1 - r)) + 1 / Real.log 2)) s := by
      have heq : (fun x : ℝ => if 1 - x ≤ 0 then 0 else (1 - x) * log2 ((1 - x) / (1 - r))) =ᶠ[𝓝 s]
          (fun x : ℝ => ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - r)) / Real.log 2) := by
        filter_upwards [Iio_mem_nhds hs.2] with x hx
        have h1x : 0 < 1 - x := sub_pos.mpr hx
        rw [if_neg (not_le.mpr h1x)]; unfold log2; rw [Real.log_div h1x.ne' (by linarith : 1 - r ≠ 0)]; ring
      have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
        ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
      have ha : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
          ((-1) * Real.log (1 - s) + (1 - s) * ((1 - s)⁻¹ * (-1))) s :=
        h1x.mul ((Real.hasDerivAt_log hs1.ne').comp s h1x)
      have hb : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - r)) ((-1) * Real.log (1 - r)) s :=
        h1x.mul_const _
      refine (((ha.sub hb).div_const (Real.log 2)).congr_deriv ?_).congr_of_eventuallyEq heq
      unfold log2; rw [Real.log_div hs1.ne' (by linarith : 1 - r ≠ 0)]
      have hcancel : (1 - s) * ((1 - s)⁻¹ * (-1)) = -1 := by field_simp [hs1.ne']
      rw [hcancel]; ring
    have hd3 : HasDerivAt (fun x : ℝ => c * (x - r) ^ 2) (2 * c * (s - r)) s := by
      have hsub : HasDerivAt (fun x : ℝ => x - r) 1 s := (hasDerivAt_id s).sub_const r
      have hsq : HasDerivAt (fun x : ℝ => (x - r) ^ 2) (2 * (s - r)) s :=
        (hsub.pow 2).congr_deriv (by ring)
      exact (hsq.const_mul c).congr_deriv (by ring)
    exact ((hd1.add hd2).sub hd3).congr_deriv (by dsimp [φ']; ring)
  -- Derivative of φ' on (0, r / (1 - p)) is ≥ 0
  have hφ'_mono : MonotoneOn φ' (Set.Ioo 0 (r / (1 - p))) := by
    have hderiv2 : ∀ s ∈ Set.Ioo (0 : ℝ) (r / (1 - p)),
        HasDerivAt φ' ((1 / Real.log 2) * (1 / s + 1 / (1 - s) - (1 - p) / r)) s := fun s hs => by
      have hs0 : 0 < s := hs.1
      have hs1 : 0 < 1 - s := by linarith [hs.2, hmax_le1]
      have h1 : HasDerivAt (fun x : ℝ => log2 (x / r)) (1 / (s * Real.log 2)) s := by
        have hd_div : HasDerivAt (fun x : ℝ => x / r) (1 / r) s := (hasDerivAt_id s).div_const r
        have hcomp : HasDerivAt (fun x : ℝ => Real.log (x / r)) ((s / r)⁻¹ * (1 / r)) s := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_log (div_pos hs0 hr0).ne').comp s hd_div
        refine (hcomp.div_const (Real.log 2)).congr_deriv ?_
        field_simp [hs0.ne', hr0.ne', hl2.ne']
      have h2 : HasDerivAt (fun x : ℝ => log2 ((1 - x) / (1 - r))) (-(1 / ((1 - s) * Real.log 2))) s := by
        have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
          ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
        have hd_div : HasDerivAt (fun x : ℝ => (1 - x) / (1 - r)) (-1 / (1 - r)) s := h1x.div_const (1 - r)
        have hcomp : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - r))) (((1 - s) / (1 - r))⁻¹ * (-1 / (1 - r))) s := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_log (div_pos hs1 (by linarith : 0 < 1 - r)).ne').comp s hd_div
        refine (hcomp.div_const (Real.log 2)).congr_deriv ?_
        field_simp [hs1.ne', (by linarith : 1 - r ≠ 0), hl2.ne']
      have h3 : HasDerivAt (fun x : ℝ => 2 * c * (x - r)) (2 * c) s := by
        have hsub : HasDerivAt (fun x : ℝ => x - r) 1 s := (hasDerivAt_id s).sub_const r
        exact (hsub.const_mul (2 * c)).congr_deriv (by ring)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      dsimp only [c]; field_simp [hs0.ne', hs1.ne', hr0.ne', hl2.ne']; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun s hs => (hderiv2 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv2 s (by simpa [interior_Ioo] using hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : ℝ) (r / (1 - p)) := by simpa [interior_Ioo] using hs
      rw [(hderiv2 s hs').deriv]
      have h1 : (1 - p) / r ≤ 1 / s := by
        rw [div_le_div_iff₀ hr0 hs'.1]
        have := (lt_div_iff₀ h1mp).mp hs'.2
        linarith
      have h2 : 0 ≤ 1 / (1 - s) := div_nonneg zero_le_one (by linarith [hs'.2, hmax_le1])
      exact mul_nonneg (div_nonneg zero_le_one hl2.le) (by linarith)
  -- φ'(r) = 0, so φ'(s) ≤ 0 on (0, r] and φ'(s) ≥ 0 on [r, r/(1-p))
  have hφ'_r : φ' r = 0 := by
    dsimp [φ']; rw [div_self hr0.ne', div_self (by linarith : 1 - r ≠ 0)]; simp [log2]
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) (r / (1 - p)) := by
    refine ⟨hr0, ?_⟩
    rw [lt_div_iff₀ h1mp]; nlinarith
  have hφ_r : φ r = 0 := by dsimp [φ]; rw [binaryKL_self hr0 hr1]; ring
  -- Hence φ(t) ≥ φ(r) = 0 on [0, r / (1 - p)]!
  suffices hge : 0 ≤ φ t by dsimp [φ] at hge; linarith
  rw [← hφ_r]
  rcases le_total t r with htr | hrt
  · -- t ∈ [0, r]: φ is antitone on [0, r]
    have hanti : AntitoneOn φ (Set.Icc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
        (hφ_cont.mono (Set.Icc_subset_Icc_right hr1.le)) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact (hφ_deriv s ⟨hs.1, lt_trans hs.2 hr1⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hφ_deriv s ⟨hs.1, lt_trans hs.2 hr1⟩).deriv, ← hφ'_r]
        exact hφ'_mono ⟨hs.1, lt_trans hs.2 hr_mem.2⟩ hr_mem hs.2.le
    exact hanti ⟨ht0, htr⟩ ⟨hr0.le, le_rfl⟩ htr
  · -- t ∈ [r, r/(1-p)]: φ is monotone on [r, r/(1-p)]
    have hmono : MonotoneOn φ (Set.Icc r (r / (1 - p))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hφ_cont.mono (Set.Icc_subset_Icc hr0.le hmax_le1)) ?_ ?_
      · intro s hs; rw [interior_Icc] at hs
        exact (hφ_deriv s ⟨lt_trans hr0 hs.1, lt_of_lt_of_le hs.2 hmax_le1⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hφ_deriv s ⟨lt_trans hr0 hs.1, lt_of_lt_of_le hs.2 hmax_le1⟩).deriv, ← hφ'_r]
        exact hφ'_mono hr_mem ⟨lt_trans hr0 hs.1, hs.2⟩ hs.1.le
    exact hmono ⟨le_rfl, hr_mem.2.le⟩ ⟨hrt, ht1⟩ hrt

/-! ### Step 1b: Coupled masks `(B, E)`, posterior variances `e_i`, and Cauchy--Schwarz -/

/-- Independent product mask distribution `(B, E) ~ Bern(u)^N × Bern(q)^N`. -/
noncomputable def cascadeMaskDist {u q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) : ProbDist ((Fin N → Bool) × (Fin N → Bool)) where
  pmf be := maskWeight u be.1 * maskWeight q be.2
  nonneg be := mul_nonneg (maskWeight_nonneg hu0 hu1 be.1) (maskWeight_nonneg hq0 hq1 be.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_maskWeight, mul_one, sum_maskWeight]

/-- Joint distribution of `(B, Z)` where `D_i = B_i && E_i` and `Z = applyMaskOut x D`. -/
noncomputable def cascadeBZ {u q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {N : ℕ} (x : Word N) : ProbDist ((Fin N → Bool) × DelOut N) :=
  (cascadeMaskDist hu0 hu1 hq0 hq1 N).map (fun be => (be.1, applyMaskOut x (fun i => be.1 i && be.2 i)))

/-- Posterior mean `𝔼[D_i - p | Z = z]` under `D ~ Bern(p)^N`, `Z = applyMaskOut x D`. -/
noncomputable def postMeanD (p : ℝ) {N : ℕ} (x : Word N) (i : Fin N) (z : DelOut N) : ℝ :=
  let pz := ∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D else 0
  if pz ≤ 0 then 0
  else (∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) else 0) / pz

/-- Posterior variance `e_i = 𝔼[(𝔼[D_i - p | Z])²]` under `D ~ Bern(p)^N`, `Z = applyMaskOut x D`. -/
noncomputable def postVar (p : ℝ) {N : ℕ} (x : Word N) (i : Fin N) : ℝ :=
  ∑ z : DelOut N,
    (∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D else 0) *
    (postMeanD p x i z) ^ 2

/-- Marginal output probability `P_Z(z)` under `D ~ Bern(p)^N`. -/
noncomputable def delOutProb (p : ℝ) {N : ℕ} (x : Word N) (z : DelOut N) : ℝ :=
  ∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D else 0

lemma sum_delOutProb (p : ℝ) {N : ℕ} (x : Word N) :
    ∑ z : DelOut N, delOutProb p x z = 1 := by
  unfold delOutProb
  rw [Finset.sum_comm]
  have h1 : ∀ D : Fin N → Bool,
      ∑ z : DelOut N, (if applyMaskOut x D = z then maskWeight p D else 0) = maskWeight p D := fun D => by
    rw [Finset.sum_eq_single (applyMaskOut x D)]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, sum_maskWeight]

/-- **Cauchy--Schwarz covariance inequality (eq. (229)):**
For any statistic `T : DelOut N → ℝ`, weights `v : Fin N → ℝ`, and index subset `J : Finset (Fin N)`,
`Cov(T(Z), ∑_{i ∈ J} v_i D_i)² ≤ Var(T(Z)) * (∑_{i ∈ J} v_i²) * (∑_{i ∈ J} e_i)`. -/
lemma cov_sq_le_var_mul_sum_postVar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ} (x : Word N)
    (T : DelOut N → ℝ) (v : Fin N → ℝ) (J : Finset (Fin N)) :
    let μT : ℝ := ∑ z : DelOut N, delOutProb p x z * T z
    let cov : ℝ := ∑ D : Fin N → Bool, maskWeight p D *
      (T (applyMaskOut x D) - μT) * (∑ i ∈ J, v i * ((if D i then (1 : ℝ) else 0) - p))
    let varT : ℝ := ∑ z : DelOut N, delOutProb p x z * (T z - μT) ^ 2
    cov ^ 2 ≤ varT * (∑ i ∈ J, (v i) ^ 2) * (∑ i ∈ J, postVar p x i) := by
  intro μT cov varT
  -- Step 1: Condition on Z = z to rewrite cov = ∑ z, P_Z(z) * (T z - μT) * (∑ i ∈ J, v i * postMeanD p x i z)
  have hcov_eq : cov = ∑ z : DelOut N, delOutProb p x z * (T z - μT) *
      (∑ i ∈ J, v i * postMeanD p x i z) := by
    have hsplit : cov = ∑ z : DelOut N, ∑ D : Fin N → Bool,
        if applyMaskOut x D = z then
          maskWeight p D * (T z - μT) * (∑ i ∈ J, v i * ((if D i then (1 : ℝ) else 0) - p))
        else 0 := by
      dsimp only [cov]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_eq_single (applyMaskOut x D)]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hpz : delOutProb p x z ≤ 0
    · have hpz0 : delOutProb p x z = 0 := le_antisymm hpz
        (Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0 hp1 D; exact le_rfl)
      rw [hpz0, zero_mul, zero_mul]
      apply Finset.sum_eq_zero; intro D _
      by_cases hDz : applyMaskOut x D = z
      · rw [if_pos hDz]
        have hle : maskWeight p D ≤ delOutProb p x z := by
          unfold delOutProb
          have := Finset.single_le_sum (f := fun D' : Fin N → Bool => if applyMaskOut x D' = z then maskWeight p D' else 0)
            (fun D' _ => by split_ifs; exact maskWeight_nonneg hp0 hp1 D'; exact le_rfl) (Finset.mem_univ D)
          simpa [hDz] using this
        have hw0 : maskWeight p D = 0 := le_antisymm (by linarith) (maskWeight_nonneg hp0 hp1 D)
        rw [hw0, zero_mul, zero_mul]
      · rw [if_neg hDz]
    · have hpzp : 0 < delOutProb p x z := not_le.mp hpz
      have hinner : ∑ D : Fin N → Bool,
          (if applyMaskOut x D = z then
            maskWeight p D * (T z - μT) * (∑ i ∈ J, v i * ((if D i then (1 : ℝ) else 0) - p))
          else 0) =
          (T z - μT) * ∑ i ∈ J, v i * ∑ D : Fin N → Bool,
            if applyMaskOut x D = z then maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) else 0 := by
        rw [Finset.mul_sum]
        have hstep : ∀ D : Fin N → Bool,
            (if applyMaskOut x D = z then
              maskWeight p D * (T z - μT) * (∑ i ∈ J, v i * ((if D i then (1 : ℝ) else 0) - p))
            else 0) =
            ∑ i ∈ J, (T z - μT) * (v i *
              if applyMaskOut x D = z then maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) else 0) := fun D => by
          by_cases hDz : applyMaskOut x D = z
          · rw [if_pos hDz, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [if_pos hDz]; ring
          · rw [if_neg hDz]; symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg hDz]; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hinner]
      have hpm : ∀ i ∈ J, delOutProb p x z * (v i * postMeanD p x i z) =
          v i * ∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) else 0 := fun i _ => by
        unfold postMeanD
        have hpz' : ¬(∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D else 0) ≤ 0 := hpz
        rw [if_neg hpz']
        change delOutProb p x z * (v i * (_ / delOutProb p x z)) = _
        field_simp [hpzp.ne']
      calc (T z - μT) * ∑ i ∈ J, v i * ∑ D : Fin N → Bool, (if applyMaskOut x D = z then maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) else 0)
          = (T z - μT) * ∑ i ∈ J, delOutProb p x z * (v i * postMeanD p x i z) := by
              congr 1; exact Finset.sum_congr rfl fun i hi => (hpm i hi).symm
        _ = (T z - μT) * (delOutProb p x z * ∑ i ∈ J, v i * postMeanD p x i z) := by
              rw [← Finset.mul_sum]
        _ = delOutProb p x z * (T z - μT) * ∑ i ∈ J, v i * postMeanD p x i z := by ring
  -- Step 2: Cauchy--Schwarz over z, then Cauchy--Schwarz over i ∈ J!
  rw [hcov_eq]
  have hcs1 : (∑ z : DelOut N, delOutProb p x z * (T z - μT) * (∑ i ∈ J, v i * postMeanD p x i z)) ^ 2 ≤
      varT * ∑ z : DelOut N, delOutProb p x z * (∑ i ∈ J, v i * postMeanD p x i z) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun z : DelOut N => Real.sqrt (delOutProb p x z) * (T z - μT))
      (g := fun z : DelOut N => Real.sqrt (delOutProb p x z) * (∑ i ∈ J, v i * postMeanD p x i z))
    have hpz_nn : ∀ z, 0 ≤ delOutProb p x z := fun z =>
      Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0 hp1 D; exact le_rfl
    have hL : (∑ z : DelOut N, (Real.sqrt (delOutProb p x z) * (T z - μT)) *
        (Real.sqrt (delOutProb p x z) * (∑ i ∈ J, v i * postMeanD p x i z))) =
        ∑ z : DelOut N, delOutProb p x z * (T z - μT) * (∑ i ∈ J, v i * postMeanD p x i z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsq := Real.mul_self_sqrt (hpz_nn z)
      calc (Real.sqrt (delOutProb p x z) * (T z - μT)) *
            (Real.sqrt (delOutProb p x z) * (∑ i ∈ J, v i * postMeanD p x i z))
          = (Real.sqrt (delOutProb p x z) * Real.sqrt (delOutProb p x z)) *
              (T z - μT) * (∑ i ∈ J, v i * postMeanD p x i z) := by ring
        _ = _ := by rw [hsq]
    have hR1 : (∑ z : DelOut N, (Real.sqrt (delOutProb p x z) * (T z - μT)) ^ 2) = varT := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (hpz_nn z)]
    have hR2 : (∑ z : DelOut N, (Real.sqrt (delOutProb p x z) * (∑ i ∈ J, v i * postMeanD p x i z)) ^ 2) =
        ∑ z : DelOut N, delOutProb p x z * (∑ i ∈ J, v i * postMeanD p x i z) ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (hpz_nn z)]
    rw [hL, hR1, hR2] at h1
    exact h1
  have hcs2 : ∑ z : DelOut N, delOutProb p x z * (∑ i ∈ J, v i * postMeanD p x i z) ^ 2 ≤
      (∑ i ∈ J, (v i) ^ 2) * (∑ i ∈ J, postVar p x i) := by
    have hpt : ∀ z : DelOut N, (∑ i ∈ J, v i * postMeanD p x i z) ^ 2 ≤
        (∑ i ∈ J, (v i) ^ 2) * (∑ i ∈ J, (postMeanD p x i z) ^ 2) := fun z =>
      Finset.sum_mul_sq_le_sq_mul_sq J v (fun i => postMeanD p x i z)
    have hpz_nn : ∀ z, 0 ≤ delOutProb p x z := fun z =>
      Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0 hp1 D; exact le_rfl
    calc ∑ z : DelOut N, delOutProb p x z * (∑ i ∈ J, v i * postMeanD p x i z) ^ 2
        ≤ ∑ z : DelOut N, delOutProb p x z * ((∑ i ∈ J, (v i) ^ 2) * (∑ i ∈ J, (postMeanD p x i z) ^ 2)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hpz_nn z)
      _ = (∑ i ∈ J, (v i) ^ 2) * ∑ z : DelOut N, delOutProb p x z * ∑ i ∈ J, (postMeanD p x i z) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = (∑ i ∈ J, (v i) ^ 2) * ∑ i ∈ J, postVar p x i := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          rfl
  have hvarT_nn : 0 ≤ varT := Finset.sum_nonneg fun z _ =>
    mul_nonneg (Finset.sum_nonneg fun D _ => by split_ifs; exact maskWeight_nonneg hp0 hp1 D; exact le_rfl) (sq_nonneg _)
  calc (∑ z : DelOut N, delOutProb p x z * (T z - μT) * (∑ i ∈ J, v i * postMeanD p x i z)) ^ 2
      ≤ varT * ∑ z : DelOut N, delOutProb p x z * (∑ i ∈ J, v i * postMeanD p x i z) ^ 2 := hcs1
    _ ≤ varT * ((∑ i ∈ J, (v i) ^ 2) * (∑ i ∈ J, postVar p x i)) := mul_le_mul_of_nonneg_left hcs2 hvarT_nn
    _ = varT * (∑ i ∈ J, (v i) ^ 2) * (∑ i ∈ J, postVar p x i) := by ring

/-! ### Step 2: Triangular window `triG`, cumulative drift `driftR`, and Appendix A `L²` linearization -/

/-- Triangular window function `g(t) = max(0, min(t, 1 - t))`. -/
def triG (t : ℝ) : ℝ := max 0 (min t (1 - t))

lemma triG_nonneg (t : ℝ) : 0 ≤ triG t := le_max_left 0 _

lemma triG_le_half (t : ℝ) : triG t ≤ 1 / 2 := by
  unfold triG
  apply max_le (by norm_num)
  by_cases h : t ≤ 1 / 2
  · exact (min_le_left t (1 - t)).trans h
  · exact (min_le_right t (1 - t)).trans (by linarith)

lemma triG_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : triG t = 0 := by
  unfold triG; exact max_eq_left ((min_le_left t (1 - t)).trans ht)

lemma triG_zero_of_ge_one {t : ℝ} (ht : 1 ≤ t) : triG t = 0 := by
  unfold triG; exact max_eq_left ((min_le_right t (1 - t)).trans (by linarith))

lemma triG_lipschitz (s t : ℝ) : |triG s - triG t| ≤ |s - t| := by
  unfold triG
  rw [max_comm 0 (min s (1 - s)), max_comm 0 (min t (1 - t))]
  refine (abs_max_sub_max_le_abs (min s (1 - s)) (min t (1 - t)) 0).trans ?_
  have hmin : ∀ u : ℝ, min u (1 - u) = (1 - |2 * u - 1|) / 2 := fun u => by
    rcases le_total u (1 - u) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [hmin s, hmin t]
  have hsub : (1 - |2 * s - 1|) / 2 - (1 - |2 * t - 1|) / 2 = (|2 * t - 1| - |2 * s - 1|) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrev := abs_abs_sub_abs_le_abs_sub (2 * t - 1) (2 * s - 1)
  have h2 : |(2 * t - 1) - (2 * s - 1)| = 2 * |s - t| := by
    rw [show (2 * t - 1) - (2 * s - 1) = (-2) * (s - t) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h2] at hrev
  linarith

/-- Piecewise-linear slope `σ_i` of `triG` on cell `(k, k + W]` (`W` even). -/
def cellSlope (k W : ℕ) (i : ℕ) : ℝ :=
  if k < i ∧ i ≤ k + W / 2 then 1
  else if k + W / 2 < i ∧ i ≤ k + W then -1
  else 0

lemma abs_cellSlope_le_one (k W i : ℕ) : |cellSlope k W i| ≤ 1 := by
  unfold cellSlope; split_ifs <;> norm_num

/-- Cumulative survivor count `S_i(D) = ∑_{j < i} 1_{D_j = true}` (0-indexed: `0 ≤ i ≤ N`). -/
def cumSurv {N : ℕ} (D : Fin N → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => j.1 < i ∧ D j = true)).card

/-- Centered drift `R_i(D) = S_i(D) - p * i`. -/
noncomputable def driftR (p : ℝ) {N : ℕ} (D : Fin N → Bool) (i : ℕ) : ℝ :=
  (cumSurv D i : ℝ) - p * (i : ℝ)

lemma driftR_eq_sum (p : ℝ) {N : ℕ} (D : Fin N → Bool) {i : ℕ} (hi : i ≤ N) :
    driftR p D i = ∑ j : Fin N, if j.1 < i then ((if D j then (1 : ℝ) else 0) - p) else 0 := by
  unfold driftR cumSurv
  have h1 : (∑ j : Fin N, if j.1 < i then (if D j then (1 : ℝ) else 0) else 0) =
      ((Finset.univ.filter (fun j : Fin N => j.1 < i ∧ D j = true)).card : ℝ) := by
    rw [← Finset.sum_filter]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < i), (if D j then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun j : Fin N => j.1 < i ∧ D j = true)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_filter]; simp
    exact h2
  have h2 : (∑ j : Fin N, if j.1 < i then p else 0) = p * (i : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : (Finset.univ.filter (fun j : Fin N => j.1 < i)).card = i := by
      refine Finset.card_bij (fun (j : Fin N) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin i))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congr_arg (Fin.val (n := i)) h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩) |>.trans (by simp)
    exact_mod_cast hcard
  have hsplit : ∀ j : Fin N,
      (if j.1 < i then ((if D j then (1 : ℝ) else 0) - p) else 0) =
      (if j.1 < i then (if D j then (1 : ℝ) else 0) else 0) - (if j.1 < i then p else 0) := fun j => by
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib, h1, h2]

/-- Triangular window statistic `T_I(Z) = ∑_{j=1}^{|Z|} Z_j g((j/p - k)/W)` evaluated on `z : DelOut N`. -/
noncomputable def cellStat (p : ℝ) (k W : ℕ) {N : ℕ} (z : DelOut N) : ℝ :=
  ∑ j : Fin z.1.1, (if z.2 j then (1 : ℝ) else 0) * triG (((j.1 + 1 : ℝ) / p - (k : ℝ)) / (W : ℝ))

/-- Cell imbalance `h_I = (1/W) ∑_{i ∈ I} x_i σ_i` (1-indexed positions `i ∈ {k+1, ..., k+W}`). -/
noncomputable def cellImbalance {N : ℕ} (x : Word N) (k W : ℕ) : ℝ :=
  (1 / (W : ℝ)) * ∑ i : Fin N, (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)

/-- Deterministic center `μ_I = p ∑_{i ∈ I} x_i g((i - k)/W)`. -/
noncomputable def cellCenter (p : ℝ) {N : ℕ} (x : Word N) (k W : ℕ) : ℝ :=
  p * ∑ i : Fin N, (if x i then (1 : ℝ) else 0) * triG (((i.1 + 1 : ℝ) - (k : ℝ)) / (W : ℝ))

/-- Exact mask-sum representation of `cellStat` (eq. (238)):
`T_I(applyMaskOut x D) = ∑_{i=0}^{N-1} D_i x_i g(((i+1) - k + R_{i+1}/p) / W)`. -/
lemma cellStat_applyMaskOut {p : ℝ} (hp0 : 0 < p) (k W : ℕ) {N : ℕ} (x : Word N) (D : Fin N → Bool) :
    cellStat p k W (applyMaskOut x D) =
      ∑ i : Fin N, (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) *
        triG (((i.1 + 1 : ℝ) - (k : ℝ) + driftR p D (i.1 + 1) / p) / (W : ℝ)) := by
  unfold cellStat
  -- Bijection between surviving indices `j : Fin (applyMaskOut x D).1.1` and `{i : Fin N | D i = true}`!
  set filt := (List.finRange N).filter (fun i : Fin N => D i)
  have hlen : filt.length = (applyMaskOut x D).1.1 := by simp [filt, applyMaskOut, applyMask]
  have hnd : filt.Nodup := (List.nodup_finRange N).filter _
  have hpw : filt.Pairwise (· < ·) := (List.pairwise_lt_finRange N).filter _
  -- Rewrite RHS as sum over `{i | D i = true}`
  have hrhs : (∑ i : Fin N, (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) *
      triG (((i.1 + 1 : ℝ) - (k : ℝ) + driftR p D (i.1 + 1) / p) / (W : ℝ))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => D i = true),
        (if x i then (1 : ℝ) else 0) *
          triG (((i.1 + 1 : ℝ) - (k : ℝ) + driftR p D (i.1 + 1) / p) / (W : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by cases D i <;> simp
  rw [hrhs]
  refine Finset.sum_bij (fun (j : Fin (applyMaskOut x D).1.1) _ => filt[j.1]'(by omega))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (List.mem_filter.mp (List.getElem_mem _)).2⟩)
    (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    (fun i hi => by
      have hmem : i ∈ filt := List.mem_filter.mpr ⟨List.mem_finRange i, (Finset.mem_filter.mp hi).2⟩
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, by omega⟩, Finset.mem_univ _, heq⟩)
    (fun j _ => ?_)
  set i := filt[j.1]'(by omega)
  -- (applyMaskOut x D).2 j = x i
  have hbit : (applyMaskOut x D).2 j = x i := by
    simp [applyMaskOut, applyMask, filt, i]
  -- cumSurv D (i.1 + 1) = j.1 + 1 because filt is strictly increasing!
  have hcum : cumSurv D (i.1 + 1) = j.1 + 1 := by
    unfold cumSurv
    refine Finset.card_bij (fun (u : Fin N) hu =>
      let hm := List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_finRange u, (Finset.mem_filter.mp hu).2.2⟩)
      (⟨Classical.choose hm, by
        have hspec := Classical.choose_spec hm
        have hlt_val : (filt[Classical.choose hm]'hspec.1).1 ≤ i.1 := by
          rw [hspec.2]; exact Nat.lt_succ_iff.mp (Finset.mem_filter.mp hu).2.1
        by_contra hge; push_neg at hge
        have hlt_idx : j.1 < Classical.choose hm := by omega
        have hlt_fin : i < filt[Classical.choose hm]'hspec.1 :=
          List.pairwise_iff_getElem.mp hpw j.1 (Classical.choose hm) (by omega) hspec.1 hlt_idx
        exact absurd hlt_fin (not_lt.mpr hlt_val)⟩ : Fin (j.1 + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have h1 := (Classical.choose_spec (List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_finRange a, (Finset.mem_filter.mp ha).2.2⟩))).2
        have h2 := (Classical.choose_spec (List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_finRange b, (Finset.mem_filter.mp hb).2.2⟩))).2
        rw [← h1, ← h2]; congr 1; exact congr_arg Fin.val h)
      (fun t _ => by
        have ht_lt : t.1 < filt.length := by omega
        set u := filt[t.1]'ht_lt
        have huD : D u = true := (List.mem_filter.mp (List.getElem_mem _)).2
        have hu_le : u.1 < i.1 + 1 := by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp t.2) with hEq | hLt
          · have : u = i := by simp [u, i, hEq]
            rw [this]; omega
          · have hlt_fin : u < i := List.pairwise_iff_getElem.mp hpw t.1 j.1 ht_lt (by omega) hLt
            exact Nat.lt_succ_of_lt hlt_fin
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_le, huD⟩, Fin.ext ?_⟩
        exact (List.Nodup.getElem_inj_iff hnd).mp (Classical.choose_spec (List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_finRange u, huD⟩))).2)
      |>.trans (by simp)
  rw [hbit]
  congr 2
  unfold driftR
  rw [hcum]
  push_cast
  field_simp [hp0.ne']; ring

/-! ### Step 1c: Posterior variance reduction `I(B; Z) ≥ (r / (2 (1 - p) ln 2)) ∑ e_i` -/

/-- Exact marginal law of `Z = applyMaskOut x (B && E)` under `cascadeMaskDist u q` equals `delOutProb (u * q) x`. -/
lemma cascadeBZ_snd_pmf {u q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {N : ℕ} (x : Word N) (z : DelOut N) :
    (cascadeBZ hu0 hu1 hq0 hq1 x).snd.pmf z = delOutProb (u * q) x z := by
  classical
  simp only [ProbDist.snd, cascadeBZ, ProbDist.map, cascadeMaskDist, delOutProb]
  rw [Finset.sum_comm]
  have h1 : ∀ be : (Fin N → Bool) × (Fin N → Bool),
      ∑ B : Fin N → Bool, (if (be.1, applyMaskOut x (fun i => be.1 i && be.2 i)) = (B, z) then
        maskWeight u be.1 * maskWeight q be.2 else 0) =
      if applyMaskOut x (fun i => be.1 i && be.2 i) = z then maskWeight u be.1 * maskWeight q be.2 else 0 := fun be => by
    rw [Finset.sum_eq_single be.1]
    · simp
    · intro B _ hB; simp [Prod.mk.injEq, Ne.symm hB]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine Eq.trans (Finset.sum_congr rfl fun be _ => by convert h1 be) ?_
  -- Group (B, E) by D = fun i => B i && E i
  have hgroup : ∀ D : Fin N → Bool,
      ∑ be : (Fin N → Bool) × (Fin N → Bool),
        (if (fun i => be.1 i && be.2 i) = D then maskWeight u be.1 * maskWeight q be.2 else 0) =
      maskWeight (u * q) D := fun D => by
    let ePair : ((Fin N → Bool) × (Fin N → Bool)) ≃ (Fin N → Bool × Bool) :=
      { toFun := fun ⟨B, E⟩ i => (B i, E i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp ePair.symm]
    have hterm : ∀ f : Fin N → Bool × Bool,
        (if (fun i => (f i).1 && (f i).2) = D then maskWeight u (fun i => (f i).1) * maskWeight q (fun i => (f i).2) else 0) =
        ∏ i : Fin N, if ((f i).1 && (f i).2) = D i then
          (if (f i).1 then u else 1 - u) * (if (f i).2 then q else 1 - q) else 0 := fun f => by
      by_cases hf : (fun i => (f i).1 && (f i).2) = D
      · rw [if_pos hf]; unfold maskWeight; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [if_pos (congr_fun hf i)]
      · rw [if_neg hf]
        have hex : ∃ i : Fin N, ((f i).1 && (f i).2) ≠ D i := by
          by_contra hall; push_neg at hall; exact hf (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
    simp_rw [ePair, Equiv.coe_fn_symm_mk]
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun i (p : Bool × Bool) =>
      if (p.1 && p.2) = D i then (if p.1 then u else 1 - u) * (if p.2 then q else 1 - q) else 0)).symm]
    unfold maskWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    cases D i <;> simp <;> ring
  calc ∑ be : (Fin N → Bool) × (Fin N → Bool),
        (if applyMaskOut x (fun i => be.1 i && be.2 i) = z then maskWeight u be.1 * maskWeight q be.2 else 0)
      = ∑ be : (Fin N → Bool) × (Fin N → Bool), ∑ D : Fin N → Bool,
          if (fun i => be.1 i && be.2 i) = D ∧ applyMaskOut x D = z then maskWeight u be.1 * maskWeight q be.2 else 0 := by
        refine Finset.sum_congr rfl fun be _ => ?_
        rw [Finset.sum_eq_single (fun i => be.1 i && be.2 i)]
        · by_cases h : applyMaskOut x (fun i => be.1 i && be.2 i) = z <;> simp [h]
        · intro D _ hD; simp [Ne.symm hD]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ D : Fin N → Bool, ∑ be : (Fin N → Bool) × (Fin N → Bool),
          if (fun i => be.1 i && be.2 i) = D ∧ applyMaskOut x D = z then maskWeight u be.1 * maskWeight q be.2 else 0 :=
        Finset.sum_comm
    _ = ∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight (u * q) D else 0 := by
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hD : applyMaskOut x D = z
        · simp only [hD, and_true, ↓reduceIte]; exact hgroup D
        · simp [hD]

/-- Exact marginal probability `P(B_i = false, Z = z) = ((1 - u) / (1 - p)) * P(D_i = false, Z = z)`. -/
lemma cascadeBZ_coord_false_pmf {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1)
    {N : ℕ} (x : Word N) (i : Fin N) (z : DelOut N) :
    let u := p / q
    let hu0 : 0 ≤ u := (div_pos hp0 (lt_trans hp0 hpq)).le
    let hu1 : u ≤ 1 := ((div_lt_one (lt_trans hp0 hpq)).mpr hpq).le
    ((cascadeBZ hu0 hu1 (lt_trans hp0 hpq).le hq1 x).map (fun bz => (bz.1 i, bz.2))).pmf (false, z) =
      ((1 - u) / (1 - p)) * ∑ D : Fin N → Bool,
        if D i = false ∧ applyMaskOut x D = z then maskWeight p D else 0 := by
  classical
  intro u hu0 hu1
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hp1 : p < 1 := lt_of_lt_of_le hpq hq1
  have h1mp : 1 - p ≠ 0 := by linarith
  have huq : u * q = p := div_mul_cancel₀ p hq0.ne'
  simp only [ProbDist.map, cascadeBZ, cascadeMaskDist]
  -- Simplify double sum over bz and be into single sum over be
  have hcollapse :
      (∑ bz : (Fin N → Bool) × DelOut N,
        if (bz.1 i, bz.2) = (false, z) then
          ∑ be : (Fin N → Bool) × (Fin N → Bool),
            if (be.1, applyMaskOut x (fun j => be.1 j && be.2 j)) = bz then
              maskWeight u be.1 * maskWeight q be.2 else 0
        else 0) =
      ∑ be : (Fin N → Bool) × (Fin N → Bool),
        if be.1 i = false ∧ applyMaskOut x (fun j => be.1 j && be.2 j) = z then
          maskWeight u be.1 * maskWeight q be.2 else 0 := by
    calc _ = ∑ bz : (Fin N → Bool) × DelOut N, ∑ be : (Fin N → Bool) × (Fin N → Bool),
              if (bz.1 i, bz.2) = (false, z) ∧ (be.1, applyMaskOut x (fun j => be.1 j && be.2 j)) = bz
              then maskWeight u be.1 * maskWeight q be.2 else 0 := by
            refine Finset.sum_congr rfl fun bz _ => by by_cases h : (bz.1 i, bz.2) = (false, z) <;> simp [h]
      _ = ∑ be : (Fin N → Bool) × (Fin N → Bool), ∑ bz : (Fin N → Bool) × DelOut N,
              if (bz.1 i, bz.2) = (false, z) ∧ (be.1, applyMaskOut x (fun j => be.1 j && be.2 j)) = bz
              then maskWeight u be.1 * maskWeight q be.2 else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun be _ => ?_
            rw [Finset.sum_eq_single (be.1, applyMaskOut x (fun j => be.1 j && be.2 j))]
            · simp [Prod.mk.injEq]
            · intro bz _ hbz; simp [Ne.symm hbz]
            · intro h; exact absurd (Finset.mem_univ _) h
  refine Eq.trans (by convert hcollapse) ?_
  rw [Finset.mul_sum]
  -- Group by D = fun j => be.1 j && be.2 j
  have hgroup_f : ∀ D : Fin N → Bool, D i = false →
      ∑ be : (Fin N → Bool) × (Fin N → Bool),
        (if be.1 i = false ∧ (fun j => be.1 j && be.2 j) = D then maskWeight u be.1 * maskWeight q be.2 else 0) =
      ((1 - u) / (1 - p)) * maskWeight p D := fun D hDi => by
    let ePair : ((Fin N → Bool) × (Fin N → Bool)) ≃ (Fin N → Bool × Bool) :=
      { toFun := fun ⟨B, E⟩ j => (B j, E j)
        invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp ePair.symm]
    have hterm : ∀ f : Fin N → Bool × Bool,
        (if (f i).1 = false ∧ (fun j => (f j).1 && (f j).2) = D then
          maskWeight u (fun j => (f j).1) * maskWeight q (fun j => (f j).2) else 0) =
        ∏ j : Fin N, if (j = i → (f j).1 = false) ∧ ((f j).1 && (f j).2) = D j then
          (if (f j).1 then u else 1 - u) * (if (f j).2 then q else 1 - q) else 0 := fun f => by
      by_cases hf : (f i).1 = false ∧ (fun j => (f j).1 && (f j).2) = D
      · rw [if_pos hf]; unfold maskWeight; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by
          rw [if_pos (show (j = i → (f j).1 = false) ∧ ((f j).1 && (f j).2) = D j from ⟨fun hji => hji ▸ hf.1, congr_fun hf.2 j⟩)]
      · rw [if_neg hf]
        have hex : ∃ j : Fin N, ¬((j = i → (f j).1 = false) ∧ ((f j).1 && (f j).2) = D j) := by
          by_contra hall; push_neg at hall
          exact hf ⟨(hall i).1 rfl, funext fun j => (hall j).2⟩
        obtain ⟨j₀, hj₀⟩ := hex
        symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
    simp_rw [ePair, Equiv.coe_fn_symm_mk]
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun j (pr : Bool × Bool) =>
      if (j = i → pr.1 = false) ∧ (pr.1 && pr.2) = D j then
        (if pr.1 then u else 1 - u) * (if pr.2 then q else 1 - q) else 0)).symm]
    have hcoord : ∀ j : Fin N,
        (∑ pr : Bool × Bool,
          if (j = i → pr.1 = false) ∧ (pr.1 && pr.2) = D j then
            (if pr.1 then u else 1 - u) * (if pr.2 then q else 1 - q) else 0) =
        if j = i then (1 - u) else (if D j then p else 1 - p) := fun j => by
      rw [Fintype.sum_prod_type]
      by_cases hji : j = i
      · subst hji; simp [hDi]; ring
      · cases hDj : D j <;> simp [hji, hDj, ← huq] <;> ring
    simp_rw [hcoord]
    unfold maskWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if D j then p else 1 - p) (Finset.mem_univ i)]
    simp only [↓reduceIte, hDi, Bool.false_eq_true]
    have herase : ∏ j ∈ Finset.univ.erase i, (if j = i then 1 - u else if D j then p else 1 - p) =
        ∏ j ∈ Finset.univ.erase i, (if D j then p else 1 - p) :=
      Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [herase]
    field_simp [h1mp]
  have hmain : (∑ be : (Fin N → Bool) × (Fin N → Bool),
        if be.1 i = false ∧ applyMaskOut x (fun j => be.1 j && be.2 j) = z then
          maskWeight u be.1 * maskWeight q be.2 else 0) =
      ∑ D : Fin N → Bool, ((1 - u) / (1 - p)) *
        if D i = false ∧ applyMaskOut x D = z then maskWeight p D else 0 := by
    calc (∑ be : (Fin N → Bool) × (Fin N → Bool),
          if be.1 i = false ∧ applyMaskOut x (fun j => be.1 j && be.2 j) = z then
            maskWeight u be.1 * maskWeight q be.2 else 0)
        = ∑ be : (Fin N → Bool) × (Fin N → Bool), ∑ D : Fin N → Bool,
            if be.1 i = false ∧ (fun j => be.1 j && be.2 j) = D ∧ applyMaskOut x D = z then
              maskWeight u be.1 * maskWeight q be.2 else 0 := by
          refine Finset.sum_congr rfl fun be _ => ?_
          rw [Finset.sum_eq_single (fun j => be.1 j && be.2 j)]
          · by_cases h1 : be.1 i = false <;> by_cases h2 : applyMaskOut x (fun j => be.1 j && be.2 j) = z <;> simp [h1, h2]
          · intro D _ hD; simp [Ne.symm hD]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ D : Fin N → Bool, ∑ be : (Fin N → Bool) × (Fin N → Bool),
            if be.1 i = false ∧ (fun j => be.1 j && be.2 j) = D ∧ applyMaskOut x D = z then
              maskWeight u be.1 * maskWeight q be.2 else 0 := Finset.sum_comm
      _ = ∑ D : Fin N → Bool, ((1 - u) / (1 - p)) *
            if D i = false ∧ applyMaskOut x D = z then maskWeight p D else 0 := by
          refine Finset.sum_congr rfl fun D _ => ?_
          by_cases hD : D i = false ∧ applyMaskOut x D = z
          · rw [if_pos hD]
            have heq : (∑ be : (Fin N → Bool) × (Fin N → Bool),
                if be.1 i = false ∧ (fun j => be.1 j && be.2 j) = D ∧ applyMaskOut x D = z then
                  maskWeight u be.1 * maskWeight q be.2 else 0) =
                ∑ be : (Fin N → Bool) × (Fin N → Bool), if be.1 i = false ∧ (fun j => be.1 j && be.2 j) = D then
                  maskWeight u be.1 * maskWeight q be.2 else 0 :=
              Finset.sum_congr rfl fun be _ => by simp [hD.2]
            rw [heq]; exact hgroup_f D hD.1
          · rw [if_neg hD, mul_zero]
            apply Finset.sum_eq_zero; intro be _
            by_cases hc : be.1 i = false ∧ (fun j => be.1 j && be.2 j) = D ∧ applyMaskOut x D = z
            · exfalso; apply hD; refine ⟨?_, hc.2.2⟩
              have := congr_fun hc.2.1 i; simp [hc.1] at this; exact this
            · rw [if_neg hc]
  convert hmain using 1

/-- **Step 1 Reduction (eq. (225)):**
`I(B; Z) ≥ (r / (2 (1 - p) ln 2)) * ∑ i, postVar p x i`. -/
theorem cascade_IBZ_ge_sum_postVar {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1)
    {N : ℕ} (x : Word N) :
    let u := p / q
    let r := 1 - u
    let hu0 : 0 ≤ u := (div_pos hp0 (lt_trans hp0 hpq)).le
    let hu1 : u ≤ 1 := ((div_lt_one (lt_trans hp0 hpq)).mpr hpq).le
    (r / (2 * (1 - p) * Real.log 2)) * (∑ i : Fin N, postVar p x i) ≤
      mutualInfo (cascadeBZ hu0 hu1 (lt_trans hp0 hpq).le hq1 x) := by
  classical
  intro u r hu0 hu1
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hp1 : p < 1 := lt_of_lt_of_le hpq hq1
  have huq : u * q = p := div_mul_cancel₀ p hq0.ne'
  have hr0 : 0 < r := by dsimp [r, u]; rw [sub_pos, div_lt_one hq0]; exact hpq
  have hr1 : r < 1 := by dsimp [r, u]; linarith [div_pos hp0 hq0]
  have h1mp : 0 < 1 - p := by linarith
  let P_BZ := cascadeBZ hu0 hu1 hq0.le hq1 x
  -- Subadditivity: I(B; Z) = H(B) - H(B | Z) ≥ ∑ i, (H(B_i) - H(B_i | Z)) = ∑ i, I(B_i; Z)!
  -- Prove H(B) = N * h_2(u) and H(B | Z) ≤ ∑ i, H(B_i | Z) directly!
  have hfst_B : P_BZ.fst = maskDist u hu0 hu1 N := by
    apply probDist_ext; intro B
    simp only [ProbDist.fst, P_BZ, cascadeBZ, ProbDist.map, cascadeMaskDist, maskDist]
    rw [Finset.sum_comm]
    have h1 : ∀ be : (Fin N → Bool) × (Fin N → Bool),
        ∑ z : DelOut N, (if (be.1, applyMaskOut x (fun i => be.1 i && be.2 i)) = (B, z) then
          maskWeight u be.1 * maskWeight q be.2 else 0) =
        if be.1 = B then maskWeight u be.1 * maskWeight q be.2 else 0 := fun be => by
      rw [Finset.sum_eq_single (applyMaskOut x (fun i => be.1 i && be.2 i))]
      · simp
      · intro z _ hz; simp [Prod.mk.injEq, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine Eq.trans (Finset.sum_congr rfl fun be _ => by convert h1 be) ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single B]
    · simp only [↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
    · intro B' _ hB'; apply Finset.sum_eq_zero; intro E _; simp [hB']
    · intro h; exact absurd (Finset.mem_univ B) h
  have hHB : shannonEntropy P_BZ.fst = ∑ i : Fin N, shannonEntropy (P_BZ.map (fun bz => (bz.1 i, bz.2))).fst := by
    -- Both sides equal N * binaryEntropy u (since B ~ Bern(u)^N)
    have hcoord_fst : ∀ i : Fin N,
        (P_BZ.map (fun bz => (bz.1 i, bz.2))).fst = (maskDist u hu0 hu1 N).map (fun B => B i) := fun i => by
      apply probDist_ext; intro b
      simp only [ProbDist.fst, ProbDist.map]
      rw [← hfst_B]
      simp only [ProbDist.fst]
      rw [Finset.sum_comm]
      have h1 : ∀ bz : (Fin N → Bool) × DelOut N,
          ∑ z : DelOut N, (if (bz.1 i, bz.2) = (b, z) then P_BZ.pmf bz else 0) =
          if bz.1 i = b then P_BZ.pmf bz else 0 := fun bz => by
        rw [Finset.sum_eq_single bz.2]
        · simp
        · intro z _ hz; simp [Prod.mk.injEq, Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine Eq.trans (Finset.sum_congr rfl fun bz _ => by convert h1 bz) ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun B _ => by
        by_cases hBi : B i = b <;> simp [hBi]
    have hmask_H : shannonEntropy (maskDist u hu0 hu1 N) =
        ∑ i : Fin N, shannonEntropy ((maskDist u hu0 hu1 N).map (fun B => B i)) := by
      -- Standard product entropy: H(Bern(u)^N) = ∑_i H(Bern(u))!
      have h1 : ∀ i : Fin N, ((maskDist u hu0 hu1 N).map (fun B => B i)).pmf = fun b => if b then u else 1 - u := fun i => by
        funext b; simp only [ProbDist.map, maskDist]
        have hf : ∀ B : Fin N → Bool, (if B i = b then maskWeight u B else 0) =
            ∏ j : Fin N, if j = i then (if B j = b then (if B j then u else 1 - u) else 0) else (if B j then u else 1 - u) := fun B => by
          by_cases hBi : B i = b
          · rw [if_pos hBi]; unfold maskWeight
            refine Finset.prod_congr rfl fun j _ => by by_cases hji : j = i; subst hji; simp [hBi]; simp [hji]
          · rw [if_neg hBi]; symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hBi])
        refine Eq.trans (Finset.sum_congr rfl fun B _ => by convert hf B) ?_
        rw [(Fintype.prod_sum (fun j (c : Bool) => if j = i then (if c = b then (if c then u else 1 - u) else 0) else (if c then u else 1 - u))).symm]
        rw [Finset.prod_eq_single i]
        · rw [Fintype.sum_bool]; cases b <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_add, add_zero]
        · intro j _ hji; rw [Fintype.sum_bool]; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hH_coord : ∀ i : Fin N, shannonEntropy ((maskDist u hu0 hu1 N).map (fun B => B i)) =
          negPLogP u + negPLogP (1 - u) := fun i => by
        unfold shannonEntropy; rw [Fintype.sum_bool, h1 i]; simp
      simp_rw [hH_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      -- Now prove shannonEntropy (maskDist hu0 hu1 N) = N * (negPLogP u + negPLogP (1 - u)) by induction on N!
      clear P_BZ hfst_B hcoord_fst h1 hH_coord x
      induction N with
      | zero =>
        unfold shannonEntropy maskDist maskWeight
        have : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim f Fin.elim0
        rw [this, Finset.sum_singleton]; simp [negPLogP, log2]
      | succ m ih =>
        let heq : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
          { toFun := fun f => (f 0, fun j => f j.succ)
            invFun := fun ⟨b, g⟩ => Fin.cons b g
            left_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp
            right_inv := fun ⟨b, g⟩ => by ext <;> simp }
        unfold shannonEntropy maskDist at ih ⊢
        rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
        have hmw : ∀ (b : Bool) (g : Fin m → Bool),
            maskWeight u (heq.symm (b, g)) = (if b then u else 1 - u) * maskWeight u g := fun b g => by
          unfold maskWeight; simp only [heq, Equiv.coe_fn_symm_mk]
          rw [Fin.prod_univ_succ]; simp
        simp_rw [hmw]
        have hstep : ∀ b : Bool,
            ∑ g : Fin m → Bool, negPLogP ((if b then u else 1 - u) * maskWeight u g) =
            negPLogP (if b then u else 1 - u) + (if b then u else 1 - u) * ∑ g : Fin m → Bool, negPLogP (maskWeight u g) := fun b => by
          have hb_nn : 0 ≤ (if b then u else 1 - u) := by cases b <;> simp [hu0, sub_nonneg.mpr hu1]
          have ht : ∀ g : Fin m → Bool, negPLogP ((if b then u else 1 - u) * maskWeight u g) =
              maskWeight u g * negPLogP (if b then u else 1 - u) +
              (if b then u else 1 - u) * negPLogP (maskWeight u g) := fun g =>
            negPLogP_mul_eq hb_nn (maskWeight_nonneg hu0 hu1 g)
          calc ∑ g : Fin m → Bool, negPLogP ((if b then u else 1 - u) * maskWeight u g)
              = ∑ g : Fin m → Bool, (maskWeight u g * negPLogP (if b then u else 1 - u) +
                  (if b then u else 1 - u) * negPLogP (maskWeight u g)) :=
                Finset.sum_congr rfl fun g _ => ht g
            _ = (∑ g : Fin m → Bool, maskWeight u g) * negPLogP (if b then u else 1 - u) +
                  (if b then u else 1 - u) * ∑ g : Fin m → Bool, negPLogP (maskWeight u g) := by
                rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            _ = _ := by rw [sum_maskWeight, one_mul]
        simp_rw [hstep, Fintype.sum_bool, ih]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_succ]; ring
    rw [hfst_B, hmask_H]
    refine Finset.sum_congr rfl fun i _ => by rw [hcoord_fst i]
  -- Subadditivity of conditional entropy: condEntropy P_BZ ≤ ∑ i, condEntropy (P_BZ.map (fun bz => (bz.1 i, bz.2)))
  have hcond_sub : condEntropy P_BZ ≤ ∑ i : Fin N, condEntropy (P_BZ.map (fun bz => (bz.1 i, bz.2))) := by
    -- By induction on Finset.univ or directly via KL divergence of P(B | Z) against ∏_i P(B_i | Z) ≥ 0!
    -- Even simpler: prove for ANY joint ProbDist Q on (Fin k → Bool) × β, condEntropy Q ≤ ∑ i, condEntropy (Q.map (fun q => (q.1 i, q.2)))!
    have hgen : ∀ {k : ℕ} {β : Type} [Fintype β] (Q : ProbDist ((Fin k → Bool) × β)),
        condEntropy Q ≤ ∑ i : Fin k, condEntropy (Q.map (fun q => (q.1 i, q.2))) := by
      intro k β _ Q
      induction k with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        unfold condEntropy
        have h1 : shannonEntropy Q = shannonEntropy Q.snd := by
          unfold shannonEntropy ProbDist.snd
          rw [Fintype.sum_prod_type]
          have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
            ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim f Fin.elim0
          simp only [huniv, Finset.sum_singleton]
        linarith
      | succ m ih =>
        have hdrop := condEntropy_map_right_ge (Q.map (fun q => (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)))) Prod.fst
        have hmap1 : (Q.map (fun q => (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)))).map (fun p' => (p'.1, p'.2.1)) =
            Q.map (fun q => (q.1 0, q.2)) := by
          apply probDist_ext; intro ⟨b, y⟩
          simp only [ProbDist.map]
          calc _ = ∑ p', ∑ q, if (p'.1, p'.2.1) = (b, y) ∧ (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)) = p' then Q.pmf q else 0 := by
                  refine Finset.sum_congr rfl fun p' _ => by
                    by_cases h : (p'.1, p'.2.1) = (b, y)
                    · rw [if_pos h]; refine Finset.sum_congr rfl fun q _ => by by_cases h2 : (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)) = p' <;> simp [h, h2]
                    · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun q _ => if_neg (fun hc => h hc.1)
            _ = ∑ q, ∑ p', if (p'.1, p'.2.1) = (b, y) ∧ (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)) = p' then Q.pmf q else 0 := Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.sum_eq_single (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ))]
                  · simp
                  · intro p' _ hp'; simp [Ne.symm hp']
                  · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmap1] at hdrop
        have hmap_full : condEntropy Q =
            condEntropy (Q.map (fun q => (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)))) +
            condEntropy (Q.map (fun q => (fun (j : Fin m) => q.1 j.succ, q.2))) := by
          -- Directly from shannonEntropy Q = shannonEntropy (Q.map ...) (bijection!)
          unfold condEntropy
          have heq1 : shannonEntropy Q = shannonEntropy (Q.map (fun q => (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)))) := by
            refine (shannonEntropy_map_injective Q _ ?_).symm
            intro ⟨f1, y1⟩ ⟨f2, y2⟩ h
            simp only [Prod.mk.injEq] at h
            refine Prod.ext (funext fun i => Fin.cases h.1 (fun j => congr_fun h.2.2 j) i) h.2.1
          have heq2 : shannonEntropy (Q.map (fun q => (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)))).snd =
              shannonEntropy (Q.map (fun q => (fun (j : Fin m) => q.1 j.succ, q.2))) := by
            have hswap : (Q.map (fun q => (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)))).snd =
                (Q.map (fun q => (fun (j : Fin m) => q.1 j.succ, q.2))).map Prod.swap := by
              apply probDist_ext; intro ⟨y, g⟩
              simp only [ProbDist.snd, ProbDist.map]
              rw [Finset.sum_comm]
              have h1 : ∀ q : (Fin (m + 1) → Bool) × β,
                  ∑ b : Bool, (if (q.1 0, (q.2, fun (j : Fin m) => q.1 j.succ)) = (b, (y, g)) then Q.pmf q else 0) =
                  if (q.2, fun (j : Fin m) => q.1 j.succ) = (y, g) then Q.pmf q else 0 := fun q => by
                rw [Finset.sum_eq_single (q.1 0)]
                · simp
                · intro b _ hb; simp [Prod.mk.injEq, Ne.symm hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              refine Eq.trans (Finset.sum_congr rfl fun q _ => by convert h1 q) ?_
              symm
              calc _ = ∑ p', ∑ q, if p'.swap = (y, g) ∧ (fun (j : Fin m) => q.1 j.succ, q.2) = p' then Q.pmf q else 0 := by
                      refine Finset.sum_congr rfl fun p' _ => by
                        by_cases h : p'.swap = (y, g)
                        · rw [if_pos h]; refine Finset.sum_congr rfl fun q _ => by by_cases h2 : (fun (j : Fin m) => q.1 j.succ, q.2) = p' <;> simp [h, h2]
                        · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun q _ => if_neg (fun hc => h hc.1)
                _ = ∑ q, ∑ p', if p'.swap = (y, g) ∧ (fun (j : Fin m) => q.1 j.succ, q.2) = p' then Q.pmf q else 0 := Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun q _ => ?_
                      rw [Finset.sum_eq_single (fun (j : Fin m) => q.1 j.succ, q.2)]
                      · simp [Prod.swap]
                      · intro p' _ hp'; simp [Ne.symm hp']
                      · intro h; exact absurd (Finset.mem_univ _) h
            rw [hswap]
            exact shannonEntropy_map_injective _ Prod.swap Prod.swap_injective
          have heq3 : (Q.map (fun q => (fun (j : Fin m) => q.1 j.succ, q.2))).snd = Q.snd := by
            apply probDist_ext; intro y
            simp only [ProbDist.snd, ProbDist.map]
            rw [Finset.sum_comm]
            have h1 : ∀ q : (Fin (m + 1) → Bool) × β,
                ∑ g : Fin m → Bool, (if (fun (j : Fin m) => q.1 j.succ, q.2) = (g, y) then Q.pmf q else 0) =
                if q.2 = y then Q.pmf q else 0 := fun q => by
              rw [Finset.sum_eq_single (fun (j : Fin m) => q.1 j.succ)]
              · simp
              · intro g _ hg; simp [Prod.mk.injEq, Ne.symm hg]
              · intro h; exact absurd (Finset.mem_univ _) h
            refine Eq.trans (Finset.sum_congr rfl fun q _ => by convert h1 q) ?_
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
            · simp
            · intro y' _ hy'; apply Finset.sum_eq_zero; intro f _; simp [hy']
            · intro h; exact absurd (Finset.mem_univ y) h
          rw [heq1, heq2, heq3]; ring
        have hih := ih (Q.map (fun q => (fun (j : Fin m) => q.1 j.succ, q.2)))
        have htail : ∀ j : Fin m,
            (Q.map (fun q => (fun (i : Fin m) => q.1 i.succ, q.2))).map (fun p' => (p'.1 j, p'.2)) =
            Q.map (fun q => (q.1 j.succ, q.2)) := fun j => by
          apply probDist_ext; intro ⟨b, y⟩
          simp only [ProbDist.map]
          calc _ = ∑ p', ∑ q, if (p'.1 j, p'.2) = (b, y) ∧ (fun (i : Fin m) => q.1 i.succ, q.2) = p' then Q.pmf q else 0 := by
                  refine Finset.sum_congr rfl fun p' _ => by
                    by_cases h : (p'.1 j, p'.2) = (b, y)
                    · rw [if_pos h]; refine Finset.sum_congr rfl fun q _ => by by_cases h2 : (fun (i : Fin m) => q.1 i.succ, q.2) = p' <;> simp [h, h2]
                    · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun q _ => if_neg (fun hc => h hc.1)
            _ = ∑ q, ∑ p', if (p'.1 j, p'.2) = (b, y) ∧ (fun (i : Fin m) => q.1 i.succ, q.2) = p' then Q.pmf q else 0 := Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.sum_eq_single (fun (i : Fin m) => q.1 i.succ, q.2)]
                  · simp
                  · intro p' _ hp'; simp [Ne.symm hp']
                  · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [htail] at hih
        rw [Fin.sum_univ_succ]
        linarith
    exact hgen P_BZ
  -- Now bound each coordinate mutual information I(B_i; Z) ≥ (r / (2 (1 - p) ln 2)) * postVar p x i!
  have hIB_ge : ∑ i : Fin N, mutualInfo (P_BZ.map (fun bz => (bz.1 i, bz.2))) ≤ mutualInfo P_BZ := by
    have hmi_eq : ∀ {α β : Type} [Fintype α] [Fintype β] (Q : ProbDist (α × β)),
        mutualInfo Q = shannonEntropy Q.fst - condEntropy Q := fun Q => by
      unfold mutualInfo condEntropy; ring
    have hL : ∑ i : Fin N, mutualInfo (P_BZ.map (fun bz => (bz.1 i, bz.2))) =
        (∑ i : Fin N, shannonEntropy (P_BZ.map (fun bz => (bz.1 i, bz.2))).fst) -
        ∑ i : Fin N, condEntropy (P_BZ.map (fun bz => (bz.1 i, bz.2))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hmi_eq _
    rw [hL, hmi_eq P_BZ, hHB]
    linarith
  refine le_trans ?_ hIB_ge
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  -- Express I(B_i; Z) = ∑ z, P_Z(z) * binaryKL r (α_i(z))
  let Q_i := P_BZ.map (fun bz => (bz.1 i, bz.2))
  have hsnd_i : ∀ z : DelOut N, Q_i.snd.pmf z = delOutProb p x z := fun z => by
    have h1 : Q_i.snd = P_BZ.snd := by
      apply probDist_ext; intro z'
      simp only [ProbDist.snd, Q_i, ProbDist.map]
      rw [Finset.sum_comm]
      have h2 : ∀ bz : (Fin N → Bool) × DelOut N,
          ∑ b : Bool, (if (bz.1 i, bz.2) = (b, z') then P_BZ.pmf bz else 0) =
          if bz.2 = z' then P_BZ.pmf bz else 0 := fun bz => by
        rw [Finset.sum_eq_single (bz.1 i)]
        · simp
        · intro b _ hb; simp [Prod.mk.injEq, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine Eq.trans (Finset.sum_congr rfl fun bz _ => by convert h2 bz) ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single z']
      · simp
      · intro z'' _ hz''; apply Finset.sum_eq_zero; intro B _; simp [hz'']
      · intro h; exact absurd (Finset.mem_univ z') h
    rw [h1]; simpa [huq] using cascadeBZ_snd_pmf hu0 hu1 hq0.le hq1 x z
  have hfst_i : Q_i.fst.pmf false = r ∧ Q_i.fst.pmf true = u := by
    have h1 : Q_i.fst = (maskDist u hu0 hu1 N).map (fun B => B i) := by
      apply probDist_ext; intro b
      simp only [ProbDist.fst, Q_i, ProbDist.map]
      rw [← hfst_B]
      simp only [ProbDist.fst]
      rw [Finset.sum_comm]
      have h2 : ∀ bz : (Fin N → Bool) × DelOut N,
          ∑ z : DelOut N, (if (bz.1 i, bz.2) = (b, z) then P_BZ.pmf bz else 0) =
          if bz.1 i = b then P_BZ.pmf bz else 0 := fun bz => by
        rw [Finset.sum_eq_single bz.2]
        · simp
        · intro z _ hz; simp [Prod.mk.injEq, Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine Eq.trans (Finset.sum_congr rfl fun bz _ => by convert h2 bz) ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun B _ => by by_cases hBi : B i = b <;> simp [hBi]
    have h2 : ∀ b : Bool, ((maskDist u hu0 hu1 N).map (fun B => B i)).pmf b = if b then u else 1 - u := fun b => by
      simp only [ProbDist.map, maskDist]
      have hf : ∀ B : Fin N → Bool, (if B i = b then maskWeight u B else 0) =
          ∏ j : Fin N, if j = i then (if B j = b then (if B j then u else 1 - u) else 0) else (if B j then u else 1 - u) := fun B => by
        by_cases hBi : B i = b
        · rw [if_pos hBi]; unfold maskWeight
          refine Finset.prod_congr rfl fun j _ => by by_cases hji : j = i; subst hji; simp [hBi]; simp [hji]
        · rw [if_neg hBi]; symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hBi])
      refine Eq.trans (Finset.sum_congr rfl fun B _ => by convert hf B) ?_
      rw [(Fintype.prod_sum (fun j (c : Bool) => if j = i then (if c = b then (if c then u else 1 - u) else 0) else (if c then u else 1 - u))).symm]
      rw [Finset.prod_eq_single i]
      · rw [Fintype.sum_bool]; cases b <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_add, add_zero]
      · intro j _ hji; rw [Fintype.sum_bool]; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1]; exact ⟨by simpa [r] using h2 false, by simpa using h2 true⟩
  -- Rewrite mutualInfo Q_i = ∑ z, delOutProb p x z * binaryKL r (Q_i(false, z) / delOutProb p x z)
  have hmi_kl : mutualInfo Q_i = ∑ z : DelOut N,
      if delOutProb p x z ≤ 0 then 0
      else delOutProb p x z * binaryKL r (Q_i.pmf (false, z) / delOutProb p x z) := by
    unfold mutualInfo shannonEntropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hH1 : ∑ b : Bool, negPLogP (Q_i.fst.pmf b) = -(r * log2 r + (1 - r) * log2 (1 - r)) := by
      rw [Fintype.sum_bool, hfst_i.1, hfst_i.2]
      have hu_eq : u = 1 - r := by dsimp [r]; ring
      rw [hu_eq]
      unfold negPLogP
      rw [if_neg (not_le.mpr hr0), if_neg (not_le.mpr (by linarith : 0 < 1 - r))]
      ring
    rw [hH1]
    have hsplit_r : -(r * log2 r + (1 - r) * log2 (1 - r)) =
        ∑ z : DelOut N, -(Q_i.pmf (false, z) * log2 r + Q_i.pmf (true, z) * log2 (1 - r)) := by
      simp_rw [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hsf : ∑ z : DelOut N, Q_i.pmf (false, z) = r := hfst_i.1
      have hst : ∑ z : DelOut N, Q_i.pmf (true, z) = 1 - r := by
        have := hfst_i.2; simp only [ProbDist.fst] at this; dsimp [r] at *; linarith
      rw [hsf, hst]
    rw [hsplit_r, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz_sum : Q_i.pmf (false, z) + Q_i.pmf (true, z) = delOutProb p x z := by
      rw [← hsnd_i z]; simp only [ProbDist.snd]; rw [Fintype.sum_bool]; ring
    by_cases hpz : delOutProb p x z ≤ 0
    · have hpz0 : delOutProb p x z = 0 := le_antisymm hpz (hsnd_i z ▸ Q_i.snd.nonneg z)
      have hf0 : Q_i.pmf (false, z) = 0 := le_antisymm (by linarith [Q_i.nonneg (true, z)]) (Q_i.nonneg (false, z))
      have ht0 : Q_i.pmf (true, z) = 0 := le_antisymm (by linarith [Q_i.nonneg (false, z)]) (Q_i.nonneg (true, z))
      rw [if_pos hpz, hsnd_i z, hpz0, Fintype.sum_bool, hf0, ht0]
      simp [negPLogP]
    · have hpzp : 0 < delOutProb p x z := not_le.mp hpz
      rw [if_neg hpz, hsnd_i z, Fintype.sum_bool]
      set a := Q_i.pmf (false, z)
      set b := Q_i.pmf (true, z)
      set Pz := delOutProb p x z
      have h1mt : 1 - a / Pz = b / Pz := by field_simp [hpzp.ne']; linarith
      unfold binaryKL
      rw [h1mt]
      have ha_nn : 0 ≤ a := Q_i.nonneg (false, z)
      have hb_nn : 0 ≤ b := Q_i.nonneg (true, z)
      have ht1 : Pz * (if a / Pz ≤ 0 then 0 else (a / Pz) * log2 ((a / Pz) / r)) =
          -negPLogP a - a * log2 Pz - a * log2 r := by
        rcases eq_or_lt_of_le ha_nn with ha0 | hap
        · rw [← ha0]; simp [negPLogP]
        · have hdiv : 0 < a / Pz := div_pos hap hpzp
          rw [if_neg (not_le.mpr hdiv)]
          unfold negPLogP; rw [if_neg (not_le.mpr hap)]
          unfold log2
          rw [Real.log_div hdiv.ne' hr0.ne', Real.log_div hap.ne' hpzp.ne']
          field_simp [hpzp.ne', (Real.log_pos one_lt_two).ne']
      have ht2 : Pz * (if b / Pz ≤ 0 then 0 else (b / Pz) * log2 ((b / Pz) / (1 - r))) =
          -negPLogP b - b * log2 Pz - b * log2 (1 - r) := by
        rcases eq_or_lt_of_le hb_nn with hb0 | hbp
        · rw [← hb0]; simp [negPLogP]
        · have hdiv : 0 < b / Pz := div_pos hbp hpzp
          rw [if_neg (not_le.mpr hdiv)]
          unfold negPLogP; rw [if_neg (not_le.mpr hbp)]
          unfold log2
          rw [Real.log_div hdiv.ne' (by linarith : 1 - r ≠ 0), Real.log_div hbp.ne' hpzp.ne']
          field_simp [hpzp.ne', (Real.log_pos one_lt_two).ne']
      have hPz_neg : negPLogP Pz = -(Pz * log2 Pz) := by unfold negPLogP; rw [if_neg (not_le.mpr hpzp)]; ring
      rw [mul_add, ht1, ht2, hPz_neg]
      have hsum_log : (a + b) * log2 Pz = Pz * log2 Pz := by rw [hz_sum]
      linarith
  rw [hmi_kl]
  unfold postVar
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hpz : delOutProb p x z ≤ 0
  · have hpz0 : delOutProb p x z = 0 := le_antisymm hpz (hsnd_i z ▸ Q_i.snd.nonneg z)
    change (r / (2 * (1 - p) * Real.log 2)) * (delOutProb p x z * (postMeanD p x i z) ^ 2) ≤ _
    rw [if_pos hpz, hpz0]; simp
  · have hpzp : 0 < delOutProb p x z := not_le.mp hpz
    rw [if_neg hpz]
    change (r / (2 * (1 - p) * Real.log 2)) * (delOutProb p x z * (postMeanD p x i z) ^ 2) ≤ _
    set α := Q_i.pmf (false, z) / delOutProb p x z
    have hα0 : 0 ≤ α := div_nonneg (Q_i.nonneg (false, z)) hpzp.le
    have hα_eq : α = (r / (1 - p)) * ((∑ D : Fin N → Bool,
        if D i = false ∧ applyMaskOut x D = z then maskWeight p D else 0) / delOutProb p x z) := by
      dsimp only [α, Q_i]
      rw [cascadeBZ_coord_false_pmf hp0 hpq hq1 x i z]; ring
    have hDf_le : (∑ D : Fin N → Bool, if D i = false ∧ applyMaskOut x D = z then maskWeight p D else 0) ≤
        delOutProb p x z := by
      unfold delOutProb
      refine Finset.sum_le_sum fun D _ => ?_
      by_cases h1 : D i = false ∧ applyMaskOut x D = z
      · rw [if_pos h1, if_pos h1.2]
      · rw [if_neg h1]; split_ifs; exact maskWeight_nonneg hp0.le hp1.le D; exact le_rfl
    have hα1 : α ≤ r / (1 - p) := by
      rw [hα_eq]
      have hdiv : (∑ D : Fin N → Bool, if D i = false ∧ applyMaskOut x D = z then maskWeight p D else 0) / delOutProb p x z ≤ 1 :=
        (div_le_one hpzp).mpr hDf_le
      nlinarith [div_pos hr0 h1mp]
    -- Relate α - r = -(r / (1 - p)) * postMeanD p x i z!
    have hdiff_eq : α - r = -(r / (1 - p)) * postMeanD p x i z := by
      rw [hα_eq]
      unfold postMeanD
      have hpz' : ¬(∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D else 0) ≤ 0 := hpz
      rw [if_neg hpz']
      have hsum_rel :
          (∑ D : Fin N → Bool, if applyMaskOut x D = z then maskWeight p D * ((if D i then (1 : ℝ) else 0) - p) else 0) =
          (1 - p) * delOutProb p x z -
          ∑ D : Fin N → Bool, if D i = false ∧ applyMaskOut x D = z then maskWeight p D else 0 := by
        unfold delOutProb
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hDz : applyMaskOut x D = z
        · cases hDi : D i <;> simp [hDz, hDi] <;> ring
        · simp [hDz]
      change (r / (1 - p)) * (_ / delOutProb p x z) - r = -(r / (1 - p)) * (_ / delOutProb p x z)
      rw [hsum_rel]
      field_simp [hpzp.ne', h1mp.ne']; ring
    have hquad := binaryKL_ge_quad hp0 hpq hq1 hα0 hα1
    have hquad' : (r / (2 * (1 - p) * Real.log 2)) * (postMeanD p x i z) ^ 2 ≤ binaryKL r α := by
      have hstep : ((1 - p) / (2 * r * Real.log 2)) * (α - r) ^ 2 =
          (r / (2 * (1 - p) * Real.log 2)) * (postMeanD p x i z) ^ 2 := by
        rw [hdiff_eq]; field_simp [hr0.ne', h1mp.ne', (Real.log_pos one_lt_two).ne']
      rw [← hstep]; exact hquad
    calc (r / (2 * (1 - p) * Real.log 2)) * (delOutProb p x z * (postMeanD p x i z) ^ 2)
        = delOutProb p x z * ((r / (2 * (1 - p) * Real.log 2)) * (postMeanD p x i z) ^ 2) := by ring
      _ ≤ delOutProb p x z * binaryKL r α := mul_le_mul_of_nonneg_left hquad' hpzp.le

/-! ### Appendix A: `L²` Linearization of the Triangular Window Statistic -/

/-- `L²` norm under the i.i.d. `Bern(p)^N` mask distribution. -/
noncomputable def maskL2 (p : ℝ) {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  Real.sqrt (∑ D : Fin N → Bool, maskWeight p D * (f D) ^ 2)

lemma maskL2_nonneg (p : ℝ) {N : ℕ} (f : (Fin N → Bool) → ℝ) : 0 ≤ maskL2 p f :=
  Real.sqrt_nonneg _

lemma maskL2_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    (maskL2 p f) ^ 2 = ∑ D : Fin N → Bool, maskWeight p D * (f D) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun D _ => mul_nonneg (maskWeight_nonneg hp0 hp1 D) (sq_nonneg _))

lemma maskL2_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ}
    {f g : (Fin N → Bool) → ℝ} (h : ∀ D, |f D| ≤ g D) :
    maskL2 p f ≤ maskL2 p g := by
  unfold maskL2
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun D _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (maskWeight_nonneg hp0 hp1 D)
  have h1 : (f D) ^ 2 = |f D| ^ 2 := (sq_abs (f D)).symm
  rw [h1]
  exact pow_le_pow_left₀ (abs_nonneg _) (h D) 2

lemma maskL2_const_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ} (c : ℝ)
    (f : (Fin N → Bool) → ℝ) :
    maskL2 p (fun D => c * f D) = |c| * maskL2 p f := by
  unfold maskL2
  have h : (∑ D : Fin N → Bool, maskWeight p D * (c * f D) ^ 2) =
      c ^ 2 * ∑ D : Fin N → Bool, maskWeight p D * (f D) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma maskL2_add_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ}
    (f g : (Fin N → Bool) → ℝ) :
    maskL2 p (fun D => f D + g D) ≤ maskL2 p f + maskL2 p g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun D : Fin N → Bool => Real.sqrt (maskWeight p D) * f D)
    (g := fun D : Fin N → Bool => Real.sqrt (maskWeight p D) * g D)
  have hL : ∑ D : Fin N → Bool, (Real.sqrt (maskWeight p D) * f D) * (Real.sqrt (maskWeight p D) * g D) =
      ∑ D : Fin N → Bool, maskWeight p D * (f D * g D) := by
    refine Finset.sum_congr rfl fun D _ => ?_
    have hsq := Real.mul_self_sqrt (maskWeight_nonneg hp0 hp1 D)
    calc (Real.sqrt (maskWeight p D) * f D) * (Real.sqrt (maskWeight p D) * g D)
        = (Real.sqrt (maskWeight p D) * Real.sqrt (maskWeight p D)) * (f D * g D) := by ring
      _ = _ := by rw [hsq]
  have hR1 : ∑ D : Fin N → Bool, (Real.sqrt (maskWeight p D) * f D) ^ 2 = (maskL2 p f) ^ 2 := by
    rw [maskL2_sq hp0 hp1]
    refine Finset.sum_congr rfl fun D _ => by rw [mul_pow, Real.sq_sqrt (maskWeight_nonneg hp0 hp1 D)]
  have hR2 : ∑ D : Fin N → Bool, (Real.sqrt (maskWeight p D) * g D) ^ 2 = (maskL2 p g) ^ 2 := by
    rw [maskL2_sq hp0 hp1]
    refine Finset.sum_congr rfl fun D _ => by rw [mul_pow, Real.sq_sqrt (maskWeight_nonneg hp0 hp1 D)]
  rw [hL, hR1, hR2] at hcs
  have hcross : ∑ D : Fin N → Bool, maskWeight p D * (f D * g D) ≤ maskL2 p f * maskL2 p g := by
    have hsq : (∑ D : Fin N → Bool, maskWeight p D * (f D * g D)) ^ 2 ≤ (maskL2 p f * maskL2 p g) ^ 2 := by
      rw [mul_pow]; exact hcs
    exact le_of_sq_le_sq hsq (mul_nonneg (maskL2_nonneg p f) (maskL2_nonneg p g))
  have hexp : (maskL2 p (fun D => f D + g D)) ^ 2 ≤ (maskL2 p f + maskL2 p g) ^ 2 := by
    rw [maskL2_sq hp0 hp1]
    have hsum : ∑ D : Fin N → Bool, maskWeight p D * (f D + g D) ^ 2 =
        (maskL2 p f) ^ 2 + 2 * (∑ D : Fin N → Bool, maskWeight p D * (f D * g D)) + (maskL2 p g) ^ 2 := by
      rw [maskL2_sq hp0 hp1, maskL2_sq hp0 hp1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hsum]; nlinarith
  exact le_of_sq_le_sq hexp (add_nonneg (maskL2_nonneg p f) (maskL2_nonneg p g))

lemma maskL2_sum_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin N → Bool) → ℝ) :
    maskL2 p (fun D => ∑ i ∈ s, f i D) ≤ ∑ i ∈ s, maskL2 p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, maskL2, sq, mul_zero, Finset.sum_const_zero, Real.sqrt_zero, le_refl]
  | insert a s ha ih =>
    have heq : (fun D => ∑ i ∈ insert a s, f i D) = fun D => f a D + ∑ i ∈ s, f i D :=
      funext fun D => Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (maskL2_add_le hp0 hp1 (f a) (fun D => ∑ i ∈ s, f i D)).trans (add_le_add (le_refl _) ih)

/-- Exact variance of a linear combination of centered i.i.d. `Bern(p)` flags:
`𝔼[(∑ i, c_i (D_i - p))²] = p (1 - p) ∑ i, c_i²`. -/
lemma mask_expect_lin_sq (p : ℝ) {N : ℕ} (c : Fin N → ℝ) :
    ∑ D : Fin N → Bool, maskWeight p D * (∑ i : Fin N, c i * ((if D i then (1 : ℝ) else 0) - p)) ^ 2 =
      p * (1 - p) * ∑ i : Fin N, (c i) ^ 2 := by
  -- Expand square into diagonal + off-diagonal terms
  have hexp : ∀ D : Fin N → Bool,
      maskWeight p D * (∑ i : Fin N, c i * ((if D i then (1 : ℝ) else 0) - p)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j *
        (maskWeight p D * (((if D i then (1 : ℝ) else 0) - p) * ((if D j then (1 : ℝ) else 0) - p))) := fun D => by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin N,
      ∑ D : Fin N → Bool, ∑ j : Fin N, c i * c j *
        (maskWeight p D * (((if D i then (1 : ℝ) else 0) - p) * ((if D j then (1 : ℝ) else 0) - p))) =
      ∑ j : Fin N, c i * c j *
        ∑ D : Fin N → Bool, maskWeight p D * (((if D i then (1 : ℝ) else 0) - p) * ((if D j then (1 : ℝ) else 0) - p)) := fun i => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  simp_rw [hswap]
  -- Compute E[(D_i - p)(D_j - p)] = if i = j then p(1-p) else 0
  have hcov : ∀ i j : Fin N,
      ∑ D : Fin N → Bool, maskWeight p D * (((if D i then (1 : ℝ) else 0) - p) * ((if D j then (1 : ℝ) else 0) - p)) =
      if i = j then p * (1 - p) else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hprod : ∀ D : Fin N → Bool,
          maskWeight p D * (((if D i then (1 : ℝ) else 0) - p) * ((if D i then (1 : ℝ) else 0) - p)) =
          ∏ k : Fin N, if k = i then (if D k then p else 1 - p) * (((if D k then (1 : ℝ) else 0) - p) ^ 2)
            else (if D k then p else 1 - p) := fun D => by
        unfold maskWeight
        rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin N => if D k = true then p else 1 - p) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun k : Fin N => if k = i then (if D k = true then p else 1 - p) * (((if D k = true then (1 : ℝ) else 0) - p) ^ 2) else if D k = true then p else 1 - p) (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have he : ∏ k ∈ Finset.univ.erase i, (if k = i then (if D k then p else 1 - p) * (((if D k then (1 : ℝ) else 0) - p) ^ 2) else if D k then p else 1 - p) =
            ∏ k ∈ Finset.univ.erase i, (if D k then p else 1 - p) :=
          Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
        rw [he]; ring
      simp_rw [hprod]
      rw [(Fintype.prod_sum (fun k (b : Bool) => if k = i then (if b then p else 1 - p) * (((if b then (1 : ℝ) else 0) - p) ^ 2) else (if b then p else 1 - p))).symm]
      rw [Finset.prod_eq_single i]
      · rw [Fintype.sum_bool]; simp; ring
      · intro k _ hki; rw [Fintype.sum_bool]; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg hij]
      have hprod : ∀ D : Fin N → Bool,
          maskWeight p D * (((if D i then (1 : ℝ) else 0) - p) * ((if D j then (1 : ℝ) else 0) - p)) =
          ∏ k : Fin N, if k = i ∨ k = j then (if D k then p else 1 - p) * ((if D k then (1 : ℝ) else 0) - p)
            else (if D k then p else 1 - p) := fun D => by
        unfold maskWeight
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin N => if D k = true then p else 1 - p) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k : Fin N => if D k = true then p else 1 - p) hj_mem,
            ← Finset.mul_prod_erase Finset.univ (fun k : Fin N => if k = i ∨ k = j then (if D k = true then p else 1 - p) * ((if D k = true then (1 : ℝ) else 0) - p) else if D k = true then p else 1 - p) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k : Fin N => if k = i ∨ k = j then (if D k = true then p else 1 - p) * ((if D k = true then (1 : ℝ) else 0) - p) else if D k = true then p else 1 - p) hj_mem]
        simp only [true_or, or_true, ↓reduceIte]
        have he : ∏ k ∈ (Finset.univ.erase i).erase j,
              (if k = i ∨ k = j then (if D k then p else 1 - p) * ((if D k then (1 : ℝ) else 0) - p) else if D k then p else 1 - p) =
            ∏ k ∈ (Finset.univ.erase i).erase j, (if D k then p else 1 - p) :=
          Finset.prod_congr rfl fun k hk => by
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [hki, hkj]
        rw [he]; ring
      simp_rw [hprod]
      rw [(Fintype.prod_sum (fun k (b : Bool) => if k = i ∨ k = j then (if b then p else 1 - p) * ((if b then (1 : ℝ) else 0) - p) else (if b then p else 1 - p))).symm]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Fintype.sum_bool]; simp; ring
  simp_rw [hcov]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Product expectation of two functions depending on disjoint coordinate sets (`< k` vs `≥ k`). -/
lemma mask_expect_indep_split (p : ℝ) {N : ℕ} (k : ℕ)
    (f g : (Fin N → Bool) → ℝ)
    (hf : ∀ D₁ D₂, (∀ j : Fin N, j.1 < k → D₁ j = D₂ j) → f D₁ = f D₂)
    (hg : ∀ D₁ D₂, (∀ j : Fin N, k ≤ j.1 → D₁ j = D₂ j) → g D₁ = g D₂) :
    ∑ D : Fin N → Bool, maskWeight p D * (f D * g D) =
      (∑ D : Fin N → Bool, maskWeight p D * f D) * (∑ D : Fin N → Bool, maskWeight p D * g D) := by
  classical
  -- Split Fin N into {j | j.1 < k} and {j | k ≤ j.1}
  let S1 := Finset.univ.filter (fun j : Fin N => j.1 < k)
  let S2 := Finset.univ.filter (fun j : Fin N => k ≤ j.1)
  let e : (Fin N → Bool) ≃ (({j : Fin N // j.1 < k} → Bool) × ({j : Fin N // k ≤ j.1} → Bool)) :=
    { toFun := fun D => (fun j => D j.1, fun j => D j.1)
      invFun := fun ⟨Da, Db⟩ j => if h : j.1 < k then Da ⟨j, h⟩ else Db ⟨j, by omega⟩
      left_inv := fun D => by funext j; by_cases h : j.1 < k <;> simp [h]
      right_inv := fun ⟨Da, Db⟩ => by
        ext ⟨j, hj⟩
        · simp [hj]
        · simp [show ¬(j.1 < k) by omega] }
  let wA : ({j : Fin N // j.1 < k} → Bool) → ℝ := fun Da => ∏ j, if Da j then p else 1 - p
  let wB : ({j : Fin N // k ≤ j.1} → Bool) → ℝ := fun Db => ∏ j, if Db j then p else 1 - p
  have hw_split : ∀ Da Db, maskWeight p (e.symm (Da, Db)) = wA Da * wB Db := fun Da Db => by
    unfold maskWeight wA wB
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => j.1 < k)]
    congr 1
    · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun j hj => by simp [e, (Finset.mem_filter.mp hj).2])
    · refine Finset.prod_bij (fun j hj => ⟨j, Nat.le_of_not_lt (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr j.2⟩, rfl⟩)
        (fun j hj => by simp [e, (Finset.mem_filter.mp hj).2])
  have hwA_sum : ∑ Da, wA Da = 1 := by
    unfold wA; rw [(Fintype.prod_sum (fun _ (b : Bool) => if b then p else 1 - p)).symm]
    simp [Fintype.sum_bool]
  have hwB_sum : ∑ Db, wB Db = 1 := by
    unfold wB; rw [(Fintype.prod_sum (fun _ (b : Bool) => if b then p else 1 - p)).symm]
    simp [Fintype.sum_bool]
  let fA : ({j : Fin N // j.1 < k} → Bool) → ℝ := fun Da => f (e.symm (Da, fun _ => false))
  let gB : ({j : Fin N // k ≤ j.1} → Bool) → ℝ := fun Db => g (e.symm (fun _ => false, Db))
  have hf_eq : ∀ Da Db, f (e.symm (Da, Db)) = fA Da := fun Da Db =>
    hf _ _ fun j hj => by simp [e, hj]
  have hg_eq : ∀ Da Db, g (e.symm (Da, Db)) = gB Db := fun Da Db =>
    hg _ _ fun j hj => by simp [e, show ¬(j.1 < k) by omega]
  have hL : ∑ D : Fin N → Bool, maskWeight p D * (f D * g D) =
      (∑ Da, wA Da * fA Da) * (∑ Db, wB Db * gB Db) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hw_split, hf_eq, hg_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Da _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Db _ => by ring
  have hR1 : ∑ D : Fin N → Bool, maskWeight p D * f D = ∑ Da, wA Da * fA Da := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hw_split, hf_eq]
    refine Finset.sum_congr rfl fun Da _ => ?_
    have : ∑ Db, wA Da * wB Db * fA Da = (wA Da * fA Da) * ∑ Db, wB Db := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Db _ => by ring
    rw [this, hwB_sum, mul_one]
  have hR2 : ∑ D : Fin N → Bool, maskWeight p D * g D = ∑ Db, wB Db * gB Db := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hw_split, hg_eq]
    refine Finset.sum_congr rfl fun Db _ => ?_
    have : ∑ Da, wA Da * wB Db * gB Db = (∑ Da, wA Da) * (wB Db * gB Db) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Da _ => by ring
    rw [this, hwA_sum, one_mul]
  rw [hL, hR1, hR2]

set_option maxHeartbeats 800000 in
/-- **Appendix A (`app:lin`, eq. (246)): `L²` Linearization Bound.**
For `0 < a < b < 1`, even `m ≥ 2`, `W = m^4`, `N = m^6`, cell start `k` with `k + W ≤ N`,
word `x : Word N`, and `p ∈ [a, b]`, the linearization residual
`E_I(D) = T_I(applyMaskOut x D) - cellCenter p x k W - cellImbalance x k W * driftR p D k`
satisfies `maskL2 p E_I ≤ C₀ * √W` where `C₀ = 16 / a² + 13 / (2 a) + 5 / 4`. -/
theorem linError_L2_le (hDoob : DoobMaximalBernoulli)
    {a b p : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hp_lo : a ≤ p) (hp_hi : p ≤ b)
    {m k : ℕ} (hm2 : 2 ≤ m) (hmeven : Even m) (hkW : k + m ^ 4 ≤ m ^ 6)
    (x : Word (m ^ 6)) :
    let W := m ^ 4
    let N := m ^ 6
    let C₀ : ℝ := 16 / a ^ 2 + 13 / (2 * a) + 5 / 4
    maskL2 p (fun D : Fin N → Bool =>
      cellStat p k W (applyMaskOut x D) - cellCenter p x k W - cellImbalance x k W * driftR p D k) ≤
      C₀ * Real.sqrt (W : ℝ) := by
  intro W N C₀
  have hkW' : k + W ≤ N := hkW
  have hp0 : 0 < p := lt_of_lt_of_le ha0 hp_lo
  have hp1 : p < 1 := lt_of_le_of_lt hp_hi hb1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < W := by dsimp [W]; positivity
  have hN_pos : (0 : ℝ) < N := by dsimp [N]; positivity
  have hsqrtW : Real.sqrt (W : ℝ) = (m : ℝ) ^ 2 := by
    dsimp [W]; rw [Nat.cast_pow, show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsqrtN : Real.sqrt (N : ℝ) = (m : ℝ) ^ 3 := by
    dsimp [N]; rw [Nat.cast_pow, show (m : ℝ) ^ 6 = ((m : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hW_even : 2 * (W / 2) = W := by
    obtain ⟨r, rfl⟩ := hmeven
    dsimp [W]; have : (r + r) ^ 4 = 2 * (8 * r ^ 4) := by ring
    omega
  -- Decompose E_I = E1 + E2 + E3 + E4
  let t_i : Fin N → ℝ := fun i => ((i.1 + 1 : ℝ) - (k : ℝ)) / (W : ℝ)
  let E1 : (Fin N → Bool) → ℝ := fun D =>
    ∑ i : Fin N, (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) *
      (triG (t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - triG (t_i i) -
        cellSlope k W (i.1 + 1) * (driftR p D (i.1 + 1) / (p * (W : ℝ))))
  let E2 : (Fin N → Bool) → ℝ := fun D =>
    ∑ i : Fin N, (((if D i then (1 : ℝ) else 0) - p) * (if x i then (1 : ℝ) else 0) * triG (t_i i))
  let E3 : (Fin N → Bool) → ℝ := fun D =>
    (1 / (p * (W : ℝ))) * ∑ i : Fin N,
      (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1) *
        (driftR p D (i.1 + 1) - driftR p D k)
  let E4 : (Fin N → Bool) → ℝ := fun D =>
    (driftR p D k / (p * (W : ℝ))) * ∑ i : Fin N,
      (((if D i then (1 : ℝ) else 0) - p) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1))
  have hdecomp : ∀ D : Fin N → Bool,
      cellStat p k W (applyMaskOut x D) - cellCenter p x k W - cellImbalance x k W * driftR p D k =
      (E1 D + E2 D) + (E3 D + E4 D) := fun D => by
    rw [cellStat_applyMaskOut hp0 k W x D]
    unfold cellCenter cellImbalance
    dsimp only [E1, E2, E3, E4, t_i]
    have harg : ∀ i : Fin N,
        ((i.1 + 1 : ℝ) - (k : ℝ) + driftR p D (i.1 + 1) / p) / (W : ℝ) =
        ((i.1 + 1 : ℝ) - (k : ℝ)) / (W : ℝ) + driftR p D (i.1 + 1) / (p * (W : ℝ)) := fun i => by
      field_simp [hp0.ne', hW_pos.ne']
    simp_rw [harg]
    have hmul_imbal : ((1 / (W : ℝ)) * ∑ i : Fin N, (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * driftR p D k =
        ∑ i : Fin N, (1 / (W : ℝ)) * ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * driftR p D k := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hmul_imbal, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hp0.ne', hW_pos.ne']
    ring
  -- Bound each of E1, E2, E3, E4 in maskL2!
  -- Bound 2: ‖E2‖₂ ≤ (1 / 4) * √W
  have hE2 : maskL2 p E2 ≤ (1 / 4 : ℝ) * Real.sqrt (W : ℝ) := by
    have hsq : (maskL2 p E2) ^ 2 ≤ ((1 / 4 : ℝ) * Real.sqrt (W : ℝ)) ^ 2 := by
      rw [maskL2_sq hp0.le hp1.le]
      have hvar := mask_expect_lin_sq p (fun i : Fin N => (if x i then (1 : ℝ) else 0) * triG (t_i i))
      have heq_E2 : ∀ D, E2 D = ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * triG (t_i i)) * ((if D i then (1 : ℝ) else 0) - p) := fun D => by
        dsimp [E2]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [heq_E2]; rw [hvar]
      have hsum_le : ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * triG (t_i i)) ^ 2 ≤ (W : ℝ) * (1 / 4 : ℝ) := by
        have hterm : ∀ i : Fin N, ((if x i then (1 : ℝ) else 0) * triG (t_i i)) ^ 2 ≤
            if k < i.1 + 1 ∧ i.1 + 1 ≤ k + W then (1 / 4 : ℝ) else 0 := fun i => by
          by_cases hi : k < i.1 + 1 ∧ i.1 + 1 ≤ k + W
          · rw [if_pos hi]
            have hg1 : 0 ≤ triG (t_i i) := triG_nonneg _
            have hg2 : triG (t_i i) ≤ 1 / 2 := triG_le_half _
            cases x i <;> simp <;> nlinarith
          · rw [if_neg hi]
            have h0 : triG (t_i i) = 0 := by
              dsimp [t_i]
              rcases lt_or_ge (i.1 + 1) (k + 1) with hlt | hge
              · apply triG_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg _ hW_pos.le)
                have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
                push_cast at hle; linarith
              · have hgt : k + W < i.1 + 1 := by omega
                apply triG_zero_of_ge_one ((one_le_div hW_pos).mpr _)
                have hle : ((k + W : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                push_cast at hle; linarith
            simp [h0]
        refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun i : Fin N => k < i.1 + 1 ∧ i.1 + 1 ≤ k + W)).card ≤ W := by
          have hinj : (Finset.univ.filter (fun i : Fin N => k < i.1 + 1 ∧ i.1 + 1 ≤ k + W)).card = W := by
            refine Finset.card_bij (fun (i : Fin N) hi => (⟨i.1 - k, by
              have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin W))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨k + j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.2; omega⟩, Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
          exact hinj.le
        have hcardR : ((Finset.univ.filter (fun i : Fin N => k < i.1 + 1 ∧ i.1 + 1 ≤ k + W)).card : ℝ) ≤ W := by exact_mod_cast hcard
        linarith
      have hpv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have hrhs : ((1 / 4 : ℝ) * Real.sqrt (W : ℝ)) ^ 2 = (1 / 16 : ℝ) * (W : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hW_pos.le]; ring
      rw [hrhs]
      nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
    exact le_of_sq_le_sq hsq (by positivity)
  -- Bound 3: ‖E3‖₂ ≤ (1 / (2 a)) * √W
  have hE3 : maskL2 p E3 ≤ (1 / (2 * a)) * Real.sqrt (W : ℝ) := by
    have hconst : maskL2 p E3 = (1 / (p * (W : ℝ))) * maskL2 p (fun D =>
        ∑ i : Fin N, (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1) *
          (driftR p D (i.1 + 1) - driftR p D k)) := by
      dsimp only [E3]
      rw [maskL2_const_mul hp0.le hp1.le, abs_of_pos (by positivity)]
    rw [hconst]
    have hsum := maskL2_sum_le hp0.le hp1.le (Finset.univ : Finset (Fin N))
      (fun i D => (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1) *
        (driftR p D (i.1 + 1) - driftR p D k))
    have hterm : ∀ i : Fin N,
        maskL2 p (fun D => (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1) *
          (driftR p D (i.1 + 1) - driftR p D k)) ≤
        if k < i.1 + 1 ∧ i.1 + 1 ≤ k + W then (1 / 2 : ℝ) * Real.sqrt (W : ℝ) else 0 := fun i => by
      by_cases hi : k < i.1 + 1 ∧ i.1 + 1 ≤ k + W
      · rw [if_pos hi]
        have hsq : (maskL2 p (fun D => (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1) *
            (driftR p D (i.1 + 1) - driftR p D k))) ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt (W : ℝ)) ^ 2 := by
          rw [maskL2_sq hp0.le hp1.le]
          have hle1 : ∑ D : Fin N → Bool, maskWeight p D *
              ((if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1) *
                (driftR p D (i.1 + 1) - driftR p D k)) ^ 2 ≤
              ∑ D : Fin N → Bool, maskWeight p D * (driftR p D (i.1 + 1) - driftR p D k) ^ 2 := by
            refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (maskWeight_nonneg hp0.le hp1.le D)
            have h1 : ((if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) ^ 2 ≤ 1 := by
              have ha := abs_cellSlope_le_one k W (i.1 + 1)
              have hsqc : (cellSlope k W (i.1 + 1)) ^ 2 ≤ 1 := by
                nlinarith [sq_abs (cellSlope k W (i.1 + 1)), abs_nonneg (cellSlope k W (i.1 + 1))]
              cases D i <;> cases x i <;> simp <;> nlinarith
            nlinarith [sq_nonneg (driftR p D (i.1 + 1) - driftR p D k)]
          refine hle1.trans ?_
          have hdiff_eq : ∀ D : Fin N → Bool, driftR p D (i.1 + 1) - driftR p D k =
              ∑ j : Fin N, (if k ≤ j.1 ∧ j.1 < i.1 + 1 then (1 : ℝ) else 0) * ((if D j then (1 : ℝ) else 0) - p) := fun D => by
            rw [driftR_eq_sum p D (by omega), driftR_eq_sum p D (by omega), ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              by_cases h1 : j.1 < i.1 + 1 <;> by_cases h2 : j.1 < k
              · simp [h1, h2, show ¬(k ≤ j.1) by omega]
              · simp [h1, h2, show k ≤ j.1 by omega]
              · exfalso; omega
              · simp [h1, h2]
          simp_rw [hdiff_eq]
          rw [mask_expect_lin_sq]
          have hsum_c : ∑ j : Fin N, (if k ≤ j.1 ∧ j.1 < i.1 + 1 then (1 : ℝ) else 0) ^ 2 ≤ (W : ℝ) := by
            have h1 : ∀ j : Fin N, (if k ≤ j.1 ∧ j.1 < i.1 + 1 then (1 : ℝ) else 0) ^ 2 =
                if k ≤ j.1 ∧ j.1 < i.1 + 1 then 1 else 0 := fun j => by split_ifs <;> norm_num
            simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hsub : Finset.univ.filter (fun j : Fin N => k ≤ j.1 ∧ j.1 < i.1 + 1) ⊆
                Finset.univ.filter (fun j : Fin N => k ≤ j.1 ∧ j.1 < k + W) := fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact ⟨hj.1, by omega⟩
            have hcardW : (Finset.univ.filter (fun j : Fin N => k ≤ j.1 ∧ j.1 < k + W)).card = W := by
              refine Finset.card_bij (fun (j : Fin N) hj => (⟨j.1 - k, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin W))
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb h => by
                  have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                  have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                (fun j _ => ⟨⟨k + j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.2; omega⟩, Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
            exact_mod_cast (Finset.card_le_card hsub).trans_eq hcardW
          have hpv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
          have hrhs : ((1 / 2 : ℝ) * Real.sqrt (W : ℝ)) ^ 2 = (1 / 4 : ℝ) * (W : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hW_pos.le]; ring
          rw [hrhs]
          have hnn : 0 ≤ ∑ j : Fin N, (if k ≤ j.1 ∧ j.1 < i.1 + 1 then (1 : ℝ) else 0) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
        exact le_of_sq_le_sq hsq (by positivity)
      · rw [if_neg hi]
        have h0 : cellSlope k W (i.1 + 1) = 0 := by unfold cellSlope; split_ifs <;> [omega; omega; rfl]
        simp [h0, maskL2]
    have hsum_le : ∑ i : Fin N, (if k < i.1 + 1 ∧ i.1 + 1 ≤ k + W then (1 / 2 : ℝ) * Real.sqrt (W : ℝ) else 0) =
        (W : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (W : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin N => k < i.1 + 1 ∧ i.1 + 1 ≤ k + W)).card = W := by
        refine Finset.card_bij (fun (i : Fin N) hi => (⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin W))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
            have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨k + j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.2; omega⟩, Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
      rw [hcard]
    have hbound := hsum.trans ((Finset.sum_le_sum fun i _ => hterm i).trans_eq hsum_le)
    calc (1 / (p * (W : ℝ))) * maskL2 p _
        ≤ (1 / (p * (W : ℝ))) * ((W : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (W : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (1 / (2 * p)) * Real.sqrt (W : ℝ) := by field_simp [hp0.ne', hW_pos.ne']
      _ ≤ (1 / (2 * a)) * Real.sqrt (W : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- Bound 4: ‖E4‖₂ ≤ √W
  have hE4 : maskL2 p E4 ≤ Real.sqrt (W : ℝ) := by
    have hsq : (maskL2 p E4) ^ 2 ≤ (Real.sqrt (W : ℝ)) ^ 2 := by
      rw [maskL2_sq hp0.le hp1.le, Real.sq_sqrt hW_pos.le]
      have hindep := mask_expect_indep_split p k
        (fun D : Fin N → Bool => (driftR p D k) ^ 2)
        (fun D : Fin N → Bool => (∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * ((if D i then (1 : ℝ) else 0) - p)) ^ 2)
        (fun D₁ D₂ h => by
          congr 1; rw [driftR_eq_sum p D₁ (by omega), driftR_eq_sum p D₂ (by omega)]
          refine Finset.sum_congr rfl fun j _ => by by_cases hj : j.1 < k; simp [hj, h j hj]; simp [hj])
        (fun D₁ D₂ h => by
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : k ≤ i.1
          · rw [h i hi]
          · have h0 : cellSlope k W (i.1 + 1) = 0 := by unfold cellSlope; split_ifs <;> [omega; omega; rfl]
            simp [h0])
      have heq_E4 : ∑ D : Fin N → Bool, maskWeight p D * (E4 D) ^ 2 =
          (1 / (p * (W : ℝ)) ^ 2) * ∑ D : Fin N → Bool, maskWeight p D *
            ((driftR p D k) ^ 2 * (∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * ((if D i then (1 : ℝ) else 0) - p)) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D _ => ?_
        dsimp only [E4]
        have hs : (∑ i : Fin N, ((if D i then (1 : ℝ) else 0) - p) * (if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) =
            ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * ((if D i then (1 : ℝ) else 0) - p) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hs]; ring
      rw [heq_E4, hindep]
      have hRk : ∑ D : Fin N → Bool, maskWeight p D * (driftR p D k) ^ 2 ≤ (N : ℝ) * p * (1 - p) := by
        have h1 : ∀ D, driftR p D k = ∑ j : Fin N, (if j.1 < k then (1 : ℝ) else 0) * ((if D j then (1 : ℝ) else 0) - p) := fun D => by
          rw [driftR_eq_sum p D (by omega)]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        simp_rw [h1]; rw [mask_expect_lin_sq]
        have hc : ∑ j : Fin N, (if j.1 < k then (1 : ℝ) else 0) ^ 2 ≤ (N : ℝ) := by
          calc ∑ j : Fin N, (if j.1 < k then (1 : ℝ) else 0) ^ 2
              ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
            _ = (N : ℝ) := by simp
        nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
      have hcell : ∑ D : Fin N → Bool, maskWeight p D *
          (∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * ((if D i then (1 : ℝ) else 0) - p)) ^ 2 ≤
          (W : ℝ) * p * (1 - p) := by
        rw [mask_expect_lin_sq]
        have hc : ∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) ^ 2 ≤ (W : ℝ) := by
          have ht : ∀ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) ^ 2 ≤
              if k < i.1 + 1 ∧ i.1 + 1 ≤ k + W then (1 : ℝ) else 0 := fun i => by
            by_cases hi : k < i.1 + 1 ∧ i.1 + 1 ≤ k + W
            · rw [if_pos hi]; have := abs_cellSlope_le_one k W (i.1 + 1); cases x i <;> simp <;> nlinarith [sq_abs (cellSlope k W (i.1 + 1))]
            · rw [if_neg hi]; have h0 : cellSlope k W (i.1 + 1) = 0 := by unfold cellSlope; split_ifs <;> [omega; omega; rfl]
              simp [h0]
          refine (Finset.sum_le_sum fun i _ => ht i).trans ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter (fun i : Fin N => k < i.1 + 1 ∧ i.1 + 1 ≤ k + W)).card = W := by
            refine Finset.card_bij (fun (i : Fin N) hi => (⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin W))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
                have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨k + j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.2; omega⟩, Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
          exact_mod_cast hcard.le
        nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
      have hnn1 : 0 ≤ ∑ D : Fin N → Bool, maskWeight p D * (driftR p D k) ^ 2 :=
        Finset.sum_nonneg fun D _ => mul_nonneg (maskWeight_nonneg hp0.le hp1.le D) (sq_nonneg _)
      have hnn2 : 0 ≤ ∑ D : Fin N → Bool, maskWeight p D *
          (∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * ((if D i then (1 : ℝ) else 0) - p)) ^ 2 :=
        Finset.sum_nonneg fun D _ => mul_nonneg (maskWeight_nonneg hp0.le hp1.le D) (sq_nonneg _)
      have hprod_le : (∑ D : Fin N → Bool, maskWeight p D * (driftR p D k) ^ 2) *
          (∑ D : Fin N → Bool, maskWeight p D *
            (∑ i : Fin N, ((if x i then (1 : ℝ) else 0) * cellSlope k W (i.1 + 1)) * ((if D i then (1 : ℝ) else 0) - p)) ^ 2) ≤
          ((N : ℝ) * p * (1 - p)) * ((W : ℝ) * p * (1 - p)) :=
        mul_le_mul hRk hcell hnn2 (by positivity)
      calc (1 / (p * (W : ℝ)) ^ 2) * _
          ≤ (1 / (p * (W : ℝ)) ^ 2) * (((N : ℝ) * p * (1 - p)) * ((W : ℝ) * p * (1 - p))) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (1 - p) ^ 2 * ((N : ℝ) / (W : ℝ)) := by field_simp [hp0.ne', hW_pos.ne']
        _ ≤ 1 * ((m : ℝ) ^ 2) := by
            have h1mp : (1 - p) ^ 2 ≤ 1 := by nlinarith
            have hNW : (N : ℝ) / (W : ℝ) = (m : ℝ) ^ 2 := by
              dsimp [N, W]; push_cast; field_simp [hm_pos.ne']
            rw [hNW]; nlinarith [sq_nonneg (m : ℝ)]
        _ ≤ (W : ℝ) := by
            dsimp [W]; push_cast
            have hm2R : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
            have hm2_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (m : ℝ)]
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  -- Bound 1: ‖E1‖₂ ≤ (16 / a² + 6 / a) * √W via Doob's L⁴ and L² maximal inequalities
  let M_max : (Fin N → Bool) → ℝ := fun D =>
    Finset.univ.sup' (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (N + 1))).Nonempty)
      (fun i => |∑ j : Fin N, if j.1 < i.1 then ((if D j then (1 : ℝ) else 0) - p) else 0|)
  have hM_nn : ∀ D, 0 ≤ M_max D := fun D =>
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin (N + 1) => |∑ j : Fin N, if j.1 < i.1 then ((if D j then (1 : ℝ) else 0) - p) else 0|) (Finset.mem_univ 0))
  have hR_le_M : ∀ D (i : ℕ) (hi : i ≤ N), |driftR p D i| ≤ M_max D := fun D i hi => by
    rw [driftR_eq_sum p D hi]
    exact Finset.le_sup' (fun idx : Fin (N + 1) => |∑ j : Fin N, if j.1 < idx.1 then ((if D j then (1 : ℝ) else 0) - p) else 0|)
      (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)
  -- Pointwise bound: |E1 D| ≤ (12 / (p^2 W)) M^2 + (6 / (p W)) M
  have hE1_pt : ∀ D : Fin N → Bool,
      |E1 D| ≤ (12 / (p ^ 2 * (W : ℝ))) * (M_max D) ^ 2 + (6 / (p * (W : ℝ))) * M_max D := fun D => by
    -- Each summand is 0 unless |i + 1 - c| ≤ M / p for one of the 3 corners c ∈ {k, k + W/2, k + W},
    -- and has magnitude ≤ 2 M / (p W)!
    set M := M_max D
    have hM0 : 0 ≤ M := hM_nn D
    let bad : Finset (Fin N) := Finset.univ.filter fun i : Fin N =>
      |((i.1 + 1 : ℝ) - (k : ℝ))| ≤ M / p ∨
      |((i.1 + 1 : ℝ) - ((k + W / 2 : ℕ) : ℝ))| ≤ M / p ∨
      |((i.1 + 1 : ℝ) - ((k + W : ℕ) : ℝ))| ≤ M / p
    have hzero_outside : ∀ i : Fin N, i ∉ bad →
        triG (t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - triG (t_i i) -
          cellSlope k W (i.1 + 1) * (driftR p D (i.1 + 1) / (p * (W : ℝ))) = 0 := fun i hi => by
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hi
      have hR : |driftR p D (i.1 + 1)| ≤ M := hR_le_M D (i.1 + 1) (Nat.succ_le_of_lt i.2)
      have hshift : |driftR p D (i.1 + 1) / p| ≤ M / p := by
        rw [abs_div, abs_of_pos hp0]; exact div_le_div_of_nonneg_right hR hp0.le
      have hR_le1 : -(M / p) ≤ driftR p D (i.1 + 1) / p ∧ driftR p D (i.1 + 1) / p ≤ M / p :=
        abs_le.mp hshift
      set r := driftR p D (i.1 + 1) / (p * (W : ℝ))
      have hr_eq : r = (driftR p D (i.1 + 1) / p) / (W : ℝ) := by dsimp [r]; ring
      -- 4 cases for i.1 + 1 relative to k, k + W/2, k + W
      by_cases h1 : i.1 + 1 ≤ k
      · have h1R : (i.1 : ℝ) + 1 ≤ (k : ℝ) := by have := Nat.cast_le (α := ℝ).mpr h1; push_cast at this; linarith
        have hti : t_i i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hW_pos.le
        have hti' : t_i i + r ≤ 0 := by
          rw [hr_eq]; dsimp [t_i]; rw [← add_div]
          refine div_nonpos_of_nonpos_of_nonneg ?_ hW_pos.le
          have hlt : (k : ℝ) - ((i.1 : ℝ) + 1) > M / p := by
            have := hi.1; rw [abs_of_nonpos (by linarith)] at this; linarith
          linarith
        have hsl : cellSlope k W (i.1 + 1) = 0 := by unfold cellSlope; split_ifs <;> [omega; omega; rfl]
        rw [triG_zero_of_nonpos hti, triG_zero_of_nonpos hti', hsl]; ring
      · by_cases h2 : i.1 + 1 ≤ k + W / 2
        · have h1R : (k : ℝ) ≤ (i.1 : ℝ) + 1 := by have := Nat.cast_le (α := ℝ).mpr (show k ≤ i.1 + 1 by omega); push_cast at this; linarith
          have h2R : (i.1 : ℝ) + 1 ≤ (k : ℝ) + ((W / 2 : ℕ) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr h2; push_cast at this; linarith
          have hW2 : 2 * ((W / 2 : ℕ) : ℝ) = (W : ℝ) := by exact_mod_cast hW_even
          have hti0 : 0 ≤ t_i i := div_nonneg (by linarith) hW_pos.le
          have hti1 : t_i i ≤ 1 / 2 := by
            dsimp [t_i]; rw [div_le_div_iff₀ hW_pos (by norm_num)]; linarith
          have hti0' : 0 ≤ t_i i + r := by
            rw [hr_eq]; dsimp [t_i]; rw [← add_div]
            refine div_nonneg ?_ hW_pos.le
            have hgt : ((i.1 : ℝ) + 1) - (k : ℝ) > M / p := by
              have := hi.1; rw [abs_of_nonneg (by linarith)] at this; linarith
            linarith
          have hti1' : t_i i + r ≤ 1 / 2 := by
            rw [hr_eq]; dsimp [t_i]; rw [← add_div, div_le_div_iff₀ hW_pos (by norm_num)]
            have hgt : ((k + W / 2 : ℕ) : ℝ) - ((i.1 : ℝ) + 1) > M / p := by
              have := hi.2.1; push_cast at this ⊢; rw [abs_of_nonpos (by linarith)] at this; linarith
            push_cast at hgt; linarith
          have hsl : cellSlope k W (i.1 + 1) = 1 := by unfold cellSlope; rw [if_pos ⟨by omega, h2⟩]
          have hg_a : triG (t_i i) = t_i i := by unfold triG; rw [min_eq_left (by linarith), max_eq_right hti0]
          have hg_b : triG (t_i i + r) = t_i i + r := by unfold triG; rw [min_eq_left (by linarith), max_eq_right hti0']
          rw [hg_a, hg_b, hsl]; ring
        · by_cases h3 : i.1 + 1 ≤ k + W
          · have h2R : (k : ℝ) + ((W / 2 : ℕ) : ℝ) ≤ (i.1 : ℝ) + 1 := by have := Nat.cast_le (α := ℝ).mpr (show k + W / 2 ≤ i.1 + 1 by omega); push_cast at this; linarith
            have h3R : (i.1 : ℝ) + 1 ≤ (k : ℝ) + (W : ℝ) := by have := Nat.cast_le (α := ℝ).mpr h3; push_cast at this; linarith
            have hW2 : 2 * ((W / 2 : ℕ) : ℝ) = (W : ℝ) := by exact_mod_cast hW_even
            have hti0 : 1 / 2 ≤ t_i i := by
              dsimp [t_i]; rw [div_le_div_iff₀ (by norm_num) hW_pos]; linarith
            have hti1 : t_i i ≤ 1 := by
              dsimp [t_i]; rw [div_le_one hW_pos]; linarith
            have hti0' : 1 / 2 ≤ t_i i + r := by
              rw [hr_eq]; dsimp [t_i]; rw [← add_div, div_le_div_iff₀ (by norm_num) hW_pos]
              have hgt : ((i.1 : ℝ) + 1) - ((k + W / 2 : ℕ) : ℝ) > M / p := by
                have := hi.2.1; push_cast at this ⊢; rw [abs_of_nonneg (by linarith)] at this; linarith
              push_cast at hgt; linarith
            have hti1' : t_i i + r ≤ 1 := by
              rw [hr_eq]; dsimp [t_i]; rw [← add_div, div_le_one hW_pos]
              have hgt : ((k + W : ℕ) : ℝ) - ((i.1 : ℝ) + 1) > M / p := by
                have := hi.2.2; push_cast at this ⊢; rw [abs_of_nonpos (by linarith)] at this; linarith
              push_cast at hgt; linarith
            have hsl : cellSlope k W (i.1 + 1) = -1 := by
              unfold cellSlope; rw [if_neg (by omega), if_pos ⟨by omega, h3⟩]
            have hg_a : triG (t_i i) = 1 - t_i i := by unfold triG; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            have hg_b : triG (t_i i + r) = 1 - (t_i i + r) := by unfold triG; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [hg_a, hg_b, hsl]; ring
          · have h3R : (k : ℝ) + (W : ℝ) ≤ (i.1 : ℝ) + 1 := by have := Nat.cast_le (α := ℝ).mpr (show k + W ≤ i.1 + 1 by omega); push_cast at this; linarith
            have hti : 1 ≤ t_i i := by
              dsimp [t_i]; rw [one_le_div hW_pos]; linarith
            have hti' : 1 ≤ t_i i + r := by
              rw [hr_eq]; dsimp [t_i]; rw [← add_div, one_le_div hW_pos]
              have hgt : ((i.1 : ℝ) + 1) - ((k + W : ℕ) : ℝ) > M / p := by
                have := hi.2.2; push_cast at this ⊢; rw [abs_of_nonneg (by linarith)] at this; linarith
              push_cast at hgt; linarith
            have hsl : cellSlope k W (i.1 + 1) = 0 := by unfold cellSlope; split_ifs <;> [omega; omega; rfl]
            rw [triG_zero_of_ge_one hti, triG_zero_of_ge_one hti', hsl]; ring
    -- Count bad indices ≤ 6 M / p + 3
    have hbad_card : (bad.card : ℝ) ≤ 6 * M / p + 3 := by
      have hcorner : ∀ c : ℕ, ((Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - (c : ℝ))| ≤ M / p)).card : ℝ) ≤
          2 * M / p + 1 := fun c => by
        set r := Nat.floor (M / p)
        have hr_le : (r : ℝ) ≤ M / p := Nat.floor_le (div_nonneg hM0 hp0.le)
        have hlt_r : M / p < (r : ℝ) + 1 := Nat.lt_floor_add_one (M / p)
        have hcard_le : (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - (c : ℝ))| ≤ M / p)).card ≤ 2 * r + 1 := by
          have hinj2 : (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - (c : ℝ))| ≤ M / p)).card ≤
              (Finset.range (2 * r + 1)).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin N => i.1 + 1 + r - c) ?_ ?_
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [Finset.mem_coe, Finset.mem_range]
              have h1 := (abs_le.mp hi).1
              have h2 := (abs_le.mp hi).2
              have hlt1 : (c : ℝ) - ((r : ℝ) + 1) < (i.1 + 1 : ℝ) := by linarith
              have hlt2 : (i.1 + 1 : ℝ) < (c : ℝ) + ((r : ℝ) + 1) := by linarith
              have hnat1 : c ≤ i.1 + 1 + r := by
                by_contra hlt; push_neg at hlt
                have hle : ((i.1 + 1 + r + 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hlt
                push_cast at hle; linarith
              have hnat2 : i.1 + 1 ≤ c + r := by
                by_contra hlt; push_neg at hlt
                have hle : ((c + r + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hlt
                push_cast at hle; linarith
              dsimp only; omega
            · intro a ha b hb heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              have hnat_a : c ≤ a.1 + 1 + r := by
                have := (abs_le.mp ha).1
                by_contra hlt; push_neg at hlt
                have hle : ((a.1 + 1 + r + 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hlt
                push_cast at hle; linarith
              have hnat_b : c ≤ b.1 + 1 + r := by
                have := (abs_le.mp hb).1
                by_contra hlt; push_neg at hlt
                have hle : ((b.1 + 1 + r + 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hlt
                push_cast at hle; linarith
              dsimp only at heq
              exact Fin.ext (by omega)
          simpa using hinj2
        have hcardR : ((Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - (c : ℝ))| ≤ M / p)).card : ℝ) ≤ 2 * (r : ℝ) + 1 := by
          have := Nat.cast_le (α := ℝ).mpr hcard_le; push_cast at this; linarith
        have h2Mp : 2 * M / p = 2 * (M / p) := by ring
        linarith
      have hbad_sub : bad ⊆
          (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - (k : ℝ))| ≤ M / p)) ∪
          ((Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W / 2 : ℕ) : ℝ))| ≤ M / p)) ∪
           (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W : ℕ) : ℝ))| ≤ M / p))) := by
        intro i hi
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        exact hi
      have hcard_u : bad.card ≤
          (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - (k : ℝ))| ≤ M / p)).card +
          (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W / 2 : ℕ) : ℝ))| ≤ M / p)).card +
          (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W : ℕ) : ℝ))| ≤ M / p)).card := by
        have h1 := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le
          (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W / 2 : ℕ) : ℝ))| ≤ M / p))
          (Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W : ℕ) : ℝ))| ≤ M / p))
        omega
      have hcard_uR : (bad.card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - (k : ℝ))| ≤ M / p)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W / 2 : ℕ) : ℝ))| ≤ M / p)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin N => |((i.1 + 1 : ℝ) - ((k + W : ℕ) : ℝ))| ≤ M / p)).card : ℝ) := by
        exact_mod_cast hcard_u
      have h6Mp : 6 * M / p = 3 * (2 * M / p) := by ring
      linarith [hcorner k, hcorner (k + W / 2), hcorner (k + W)]
    -- Each bad summand has magnitude ≤ 2 M / (p W)
    have hE1_sum : E1 D = ∑ i ∈ bad, (if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) *
        (triG (t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - triG (t_i i) -
          cellSlope k W (i.1 + 1) * (driftR p D (i.1 + 1) / (p * (W : ℝ)))) := by
      dsimp only [E1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hzero_outside i hi, mul_zero]
    rw [hE1_sum]
    have hterm_bd : ∀ i ∈ bad,
        |(if D i then (1 : ℝ) else 0) * (if x i then (1 : ℝ) else 0) *
          (triG (t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - triG (t_i i) -
            cellSlope k W (i.1 + 1) * (driftR p D (i.1 + 1) / (p * (W : ℝ))))| ≤
        2 * M / (p * (W : ℝ)) := fun i _ => by
      have hR : |driftR p D (i.1 + 1)| ≤ M := hR_le_M D (i.1 + 1) (Nat.succ_le_of_lt i.2)
      have hpW_pos : 0 < p * (W : ℝ) := mul_pos hp0 hW_pos
      have h1 : |triG (t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - triG (t_i i)| ≤ M / (p * (W : ℝ)) := by
        calc _ ≤ |(t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - t_i i| := triG_lipschitz _ _
          _ = |driftR p D (i.1 + 1) / (p * (W : ℝ))| := by ring_nf
          _ = |driftR p D (i.1 + 1)| / (p * (W : ℝ)) := by rw [abs_div, abs_of_pos hpW_pos]
          _ ≤ M / (p * (W : ℝ)) := div_le_div_of_nonneg_right hR hpW_pos.le
      have h2 : |cellSlope k W (i.1 + 1) * (driftR p D (i.1 + 1) / (p * (W : ℝ)))| ≤ M / (p * (W : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos hpW_pos]
        have hs := abs_cellSlope_le_one k W (i.1 + 1)
        have hdiv : |driftR p D (i.1 + 1)| / (p * (W : ℝ)) ≤ M / (p * (W : ℝ)) :=
          div_le_div_of_nonneg_right hR hpW_pos.le
        calc |cellSlope k W (i.1 + 1)| * (|driftR p D (i.1 + 1)| / (p * (W : ℝ)))
            ≤ 1 * (M / (p * (W : ℝ))) := mul_le_mul hs hdiv (div_nonneg (abs_nonneg _) hpW_pos.le) zero_le_one
          _ = M / (p * (W : ℝ)) := one_mul _
      have hsub : |triG (t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - triG (t_i i) -
          cellSlope k W (i.1 + 1) * (driftR p D (i.1 + 1) / (p * (W : ℝ)))| ≤ 2 * M / (p * (W : ℝ)) := by
        have htri := abs_sub (triG (t_i i + driftR p D (i.1 + 1) / (p * (W : ℝ))) - triG (t_i i))
          (cellSlope k W (i.1 + 1) * (driftR p D (i.1 + 1) / (p * (W : ℝ))))
        have h2M : 2 * M / (p * (W : ℝ)) = M / (p * (W : ℝ)) + M / (p * (W : ℝ)) := by ring
        linarith
      rw [abs_mul, abs_mul]
      have hDx : |(if D i then (1 : ℝ) else 0)| * |(if x i then (1 : ℝ) else 0)| ≤ 1 := by
        cases D i <;> cases x i <;> norm_num
      calc |(if D i then (1 : ℝ) else 0)| * |(if x i then (1 : ℝ) else 0)| * _
          ≤ 1 * (2 * M / (p * (W : ℝ))) := mul_le_mul hDx hsub (abs_nonneg _) zero_le_one
        _ = 2 * M / (p * (W : ℝ)) := one_mul _
    calc |∑ i ∈ bad, _|
        ≤ ∑ i ∈ bad, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ bad, (2 * M / (p * (W : ℝ))) := Finset.sum_le_sum hterm_bd
      _ = (bad.card : ℝ) * (2 * M / (p * (W : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * M / p + 3) * (2 * M / (p * (W : ℝ))) := mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = (12 / (p ^ 2 * (W : ℝ))) * M ^ 2 + (6 / (p * (W : ℝ))) * M := by field_simp [hp0.ne', hW_pos.ne']; ring
  -- Apply Doob's L⁴ and L² maximal inequalities to bound ‖E1‖₂!
  have hM2_L2 : maskL2 p (fun D => (M_max D) ^ 2) ≤ (4 / 3 : ℝ) * (N : ℝ) := by
    have hsq : (maskL2 p (fun D => (M_max D) ^ 2)) ^ 2 ≤ ((4 / 3 : ℝ) * (N : ℝ)) ^ 2 := by
      rw [maskL2_sq hp0.le hp1.le]
      have h4 := hDoob.l4_maximal N p hp0.le hp1.le
      have hpow : ∀ D, ((M_max D) ^ 2) ^ 2 = (M_max D) ^ 4 := fun D => by ring
      simp_rw [hpow]
      have hpv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by have : 1 ≤ m ^ 6 := Nat.one_le_pow 6 m (by omega); exact this)
      have hinner : 3 * ((N : ℝ) * p * (1 - p)) ^ 2 + (N : ℝ) * p * (1 - p) ≤ (7 / 16 : ℝ) * (N : ℝ) ^ 2 := by
        have h1 : (N : ℝ) * p * (1 - p) ≤ (1 / 4 : ℝ) * (N : ℝ) := by nlinarith
        have h2 : ((N : ℝ) * p * (1 - p)) ^ 2 ≤ ((1 / 4 : ℝ) * (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        nlinarith
      calc ∑ D : Fin N → Bool, maskWeight p D * (M_max D) ^ 4
          ≤ (4 / 3 : ℝ) ^ 4 * (3 * ((N : ℝ) * p * (1 - p)) ^ 2 + (N : ℝ) * p * (1 - p)) := h4
        _ ≤ (4 / 3 : ℝ) ^ 4 * ((7 / 16 : ℝ) * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ ≤ ((4 / 3 : ℝ) * (N : ℝ)) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hM_L2 : maskL2 p M_max ≤ Real.sqrt (N : ℝ) := by
    have hsq : (maskL2 p M_max) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 := by
      rw [maskL2_sq hp0.le hp1.le, Real.sq_sqrt hN_pos.le]
      have h2 := hDoob.l2_maximal N p hp0.le hp1.le
      have hpv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      nlinarith
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hE1 : maskL2 p E1 ≤ (16 / a ^ 2 + 6 / a) * Real.sqrt (W : ℝ) := by
    have hdom := maskL2_mono hp0.le hp1.le hE1_pt
    have htri := maskL2_add_le hp0.le hp1.le
      (fun D => (12 / (p ^ 2 * (W : ℝ))) * (M_max D) ^ 2)
      (fun D => (6 / (p * (W : ℝ))) * M_max D)
    rw [maskL2_const_mul hp0.le hp1.le, maskL2_const_mul hp0.le hp1.le,
      abs_of_pos (by positivity), abs_of_pos (by positivity)] at htri
    have h1 : (12 / (p ^ 2 * (W : ℝ))) * maskL2 p (fun D => (M_max D) ^ 2) ≤ (16 / a ^ 2) * Real.sqrt (W : ℝ) := by
      have hNW : (N : ℝ) / (W : ℝ) = Real.sqrt (W : ℝ) := by
        rw [hsqrtW]; dsimp [N, W]; push_cast; field_simp [hm_pos.ne']
      have ha_le_p2 : a ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ ha0.le hp_lo 2
      have hdiv : 16 / p ^ 2 ≤ 16 / a ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha0) ha_le_p2
      calc (12 / (p ^ 2 * (W : ℝ))) * maskL2 p (fun D => (M_max D) ^ 2)
          ≤ (12 / (p ^ 2 * (W : ℝ))) * ((4 / 3 : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_left hM2_L2 (by positivity)
        _ = (16 / p ^ 2) * ((N : ℝ) / (W : ℝ)) := by field_simp [hp0.ne', hW_pos.ne']; ring
        _ = (16 / p ^ 2) * Real.sqrt (W : ℝ) := by rw [hNW]
        _ ≤ (16 / a ^ 2) * Real.sqrt (W : ℝ) := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    have h2 : (6 / (p * (W : ℝ))) * maskL2 p M_max ≤ (6 / a) * Real.sqrt (W : ℝ) := by
      have hsNW : Real.sqrt (N : ℝ) / (W : ℝ) ≤ Real.sqrt (W : ℝ) := by
        rw [hsqrtN, hsqrtW]; dsimp [W]; push_cast
        rw [div_le_iff₀ (by positivity)]
        have hm2R : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
        have hm3_ge : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by
          have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hmul : (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by ring
        nlinarith [pow_nonneg hm_pos.le 3]
      have hdiv : 6 / p ≤ 6 / a := div_le_div_of_nonneg_left (by norm_num) ha0 hp_lo
      calc (6 / (p * (W : ℝ))) * maskL2 p M_max
          ≤ (6 / (p * (W : ℝ))) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_left hM_L2 (by positivity)
        _ = (6 / p) * (Real.sqrt (N : ℝ) / (W : ℝ)) := by ring
        _ ≤ (6 / a) * Real.sqrt (W : ℝ) := mul_le_mul hdiv hsNW (by positivity) (by positivity)
    linarith [hdom.trans htri]
  -- Combine all four L² bounds!
  have hfun : (fun D : Fin N → Bool =>
      cellStat p k W (applyMaskOut x D) - cellCenter p x k W - cellImbalance x k W * driftR p D k) =
      fun D => (E1 D + E2 D) + (E3 D + E4 D) := funext hdecomp
  rw [hfun]
  have h1 := maskL2_add_le hp0.le hp1.le (fun D => E1 D + E2 D) (fun D => E3 D + E4 D)
  have h2 := maskL2_add_le hp0.le hp1.le E1 E2
  have h3 := maskL2_add_le hp0.le hp1.le E3 E4
  have hcoef : (16 / a ^ 2 + 6 / a) * Real.sqrt (W : ℝ) + (1 / 4 : ℝ) * Real.sqrt (W : ℝ) +
      (1 / (2 * a)) * Real.sqrt (W : ℝ) + Real.sqrt (W : ℝ) = C₀ * Real.sqrt (W : ℝ) := by
    dsimp only [C₀]; field_simp [ha0.ne']; ring
  linarith

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
