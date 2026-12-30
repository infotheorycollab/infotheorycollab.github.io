import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Lemma 1: Clipped Fano Remainder

Formalizes Lemma 1 (`lem:clipped-fano`) of *Rate Regions of Concurrent Collective Communication
on Torus Networks*: for any integer `M ≥ 2`, the clipped Fano remainder
`δ̄_M(p) := δ_M(min(p, 1 - 1/M))` where `δ_M(p) := h₂(p) + p log₂(M - 1)` is:
- continuous, globally concave, and non-decreasing on `[0, 1]`;
- `C¹` on `(0, 1]`;
- satisfies `δ̄_M(0) = 0`, `δ̄_M(p) = δ_M(p)` on `[0, 1 - 1/M]`, and `δ_M(p) ≤ δ̄_M(p) ≤ log₂ M`
  for all `p ∈ [0, 1]`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-- Standard Fano remainder `δ_M(p) = h₂(p) + p log₂(M - 1)`. -/
noncomputable def fanoDelta (M : ℕ) (p : ℝ) : ℝ :=
  binaryEntropy p + p * log2 ((M : ℝ) - 1)

/-- Clipped Fano remainder `δ̄_M(p) = δ_M(min(p, 1 - 1/M))`. -/
noncomputable def clippedFano (M : ℕ) (p : ℝ) : ℝ :=
  fanoDelta M (min p (1 - 1 / (M : ℝ)))

/-- Derivative of `δ_M` on `(0, 1)`: `log₂((1 - p)(M - 1) / p)`. -/
noncomputable def fanoDeltaDeriv (M : ℕ) (p : ℝ) : ℝ :=
  log2 ((1 - p) * ((M : ℝ) - 1) / p)

/-- Derivative of `δ̄_M` on `(0, 1]`: `max(δ'_M(p), 0)` on `(0, 1)` and `0` at `1`. -/
noncomputable def clippedFanoDeriv (M : ℕ) (p : ℝ) : ℝ :=
  if p < 1 - 1 / (M : ℝ) then fanoDeltaDeriv M p else 0

private lemma M_pos {M : ℕ} (hM : 2 ≤ M) : (0 : ℝ) < (M : ℝ) := by
  have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

private lemma M_sub_one_pos {M : ℕ} (hM : 2 ≤ M) : (0 : ℝ) < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

private lemma pstar_pos {M : ℕ} (hM : 2 ≤ M) : (0 : ℝ) < 1 - 1 / (M : ℝ) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have : 1 / (M : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

private lemma pstar_lt_one {M : ℕ} (hM : 2 ≤ M) : (1 : ℝ) - 1 / (M : ℝ) < 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := M_pos hM
  have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  linarith

lemma fanoDelta_zero (M : ℕ) : fanoDelta M 0 = 0 := by
  unfold fanoDelta binaryEntropy negPLogP log2
  simp

lemma clippedFano_zero {M : ℕ} (hM : 2 ≤ M) : clippedFano M 0 = 0 := by
  unfold clippedFano
  rw [min_eq_left (le_of_lt (pstar_pos hM))]
  exact fanoDelta_zero M

lemma clippedFano_eq_fanoDelta {M : ℕ} {p : ℝ} (hp : p ≤ 1 - 1 / (M : ℝ)) :
    clippedFano M p = fanoDelta M p := by
  unfold clippedFano
  rw [min_eq_left hp]

lemma fanoDelta_pstar {M : ℕ} (hM : 2 ≤ M) :
    fanoDelta M (1 - 1 / (M : ℝ)) = log2 (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := M_pos hM
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := M_sub_one_pos hM
  have hp : (0 : ℝ) < 1 - 1 / (M : ℝ) := pstar_pos hM
  have h1p : (1 : ℝ) - (1 - 1 / (M : ℝ)) = 1 / (M : ℝ) := by ring
  have hp_eq : (1 : ℝ) - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by field_simp
  unfold fanoDelta binaryEntropy negPLogP
  rw [if_neg (not_le.mpr hp), h1p, if_neg (not_le.mpr (by positivity : (0 : ℝ) < 1 / (M : ℝ)))]
  rw [hp_eq]
  rw [log2_div_pos hM1 hMpos, log2_div_pos (by norm_num : (0 : ℝ) < 1) hMpos]
  have hlog1 : log2 1 = 0 := by unfold log2; simp
  rw [hlog1]
  field_simp
  ring

lemma clippedFano_eq_log2 {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : 1 - 1 / (M : ℝ) ≤ p) :
    clippedFano M p = log2 (M : ℝ) := by
  unfold clippedFano
  rw [min_eq_right hp]
  exact fanoDelta_pstar hM

private lemma negPLogP_eq_neg_mul_log_div {p : ℝ} (hp : 0 < p) :
    negPLogP p = -p * Real.log p / Real.log 2 := by
  unfold negPLogP log2
  rw [if_neg (not_le.mpr hp)]
  ring

/-- `negPLogP` is continuous on `[0, ∞)`. -/
lemma continuousOn_negPLogP : ContinuousOn negPLogP (Set.Ici 0) := by
  have h1 : ContinuousOn (fun p : ℝ => Real.negMulLog p / Real.log 2) (Set.Ici 0) :=
    (Real.continuous_negMulLog.div_const (Real.log 2)).continuousOn
  refine h1.congr fun p hp => ?_
  unfold negPLogP log2 Real.negMulLog
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hp) with rfl | hpos
  · simp
  · rw [if_neg (not_le.mpr hpos)]; ring

lemma fanoDelta_continuousOn (M : ℕ) : ContinuousOn (fanoDelta M) (Set.Icc 0 1) := by
  unfold fanoDelta binaryEntropy
  have h1 : ContinuousOn negPLogP (Set.Icc 0 1) :=
    continuousOn_negPLogP.mono (fun _ hx => hx.1)
  have h2 : ContinuousOn (fun p : ℝ => negPLogP (1 - p)) (Set.Icc 0 1) :=
    continuousOn_negPLogP.comp (continuousOn_const.sub continuousOn_id)
      (fun p hp => by simp [Set.mem_Ici]; linarith [hp.2])
  have h3 : ContinuousOn (fun p : ℝ => p * log2 ((M : ℝ) - 1)) (Set.Icc 0 1) :=
    continuousOn_id.mul continuousOn_const
  exact (h1.add h2).add h3

lemma clippedFano_continuousOn {M : ℕ} (hM : 2 ≤ M) :
    ContinuousOn (clippedFano M) (Set.Icc 0 1) := by
  unfold clippedFano
  refine (fanoDelta_continuousOn M).comp
    (fun x _ => continuousWithinAt_id.min continuousWithinAt_const) ?_
  intro p hp
  refine ⟨le_min hp.1 (le_of_lt (pstar_pos hM)),
    le_trans (min_le_left _ _) hp.2⟩

lemma hasDerivAt_negPLogP {p : ℝ} (hp : 0 < p) :
    HasDerivAt negPLogP (-(Real.log p + 1) / Real.log 2) p := by
  have h1 : HasDerivAt (fun x : ℝ => -(x * Real.log x) / Real.log 2)
      (-(1 * Real.log p + p * p⁻¹) / Real.log 2) p := by
    have hmul : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
      (hasDerivAt_id p).mul (Real.hasDerivAt_log hp.ne')
    exact (hmul.neg).div_const (Real.log 2)
  have hsimp : -(1 * Real.log p + p * p⁻¹) / Real.log 2 = -(Real.log p + 1) / Real.log 2 := by
    rw [one_mul, mul_inv_cancel₀ hp.ne']
  rw [hsimp] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hp] with x hx
  rw [negPLogP_eq_neg_mul_log_div hx]; ring

lemma hasDerivAt_fanoDelta {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fanoDelta M) (fanoDeltaDeriv M p) p := by
  have h1p : 0 < 1 - p := by linarith
  have hM1 : 0 < (M : ℝ) - 1 := M_sub_one_pos hM
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have d1 : HasDerivAt negPLogP (-(Real.log p + 1) / Real.log 2) p :=
    hasDerivAt_negPLogP hp0
  have d2 : HasDerivAt (fun x : ℝ => negPLogP (1 - x))
      ((-(Real.log (1 - p) + 1) / Real.log 2) * (-1)) p := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    exact (hasDerivAt_negPLogP h1p).comp p hsub
  have d3 : HasDerivAt (fun x : ℝ => x * log2 ((M : ℝ) - 1)) (1 * log2 ((M : ℝ) - 1)) p :=
    (hasDerivAt_id p).mul_const _
  have dsum : HasDerivAt (fanoDelta M)
      ((-(Real.log p + 1) / Real.log 2) +
        ((-(Real.log (1 - p) + 1) / Real.log 2) * (-1)) +
        1 * log2 ((M : ℝ) - 1)) p :=
    (d1.add d2).add d3
  have heq : (-(Real.log p + 1) / Real.log 2) +
      ((-(Real.log (1 - p) + 1) / Real.log 2) * (-1)) +
      1 * log2 ((M : ℝ) - 1) = fanoDeltaDeriv M p := by
    unfold fanoDeltaDeriv log2
    rw [Real.log_div (ne_of_gt (mul_pos h1p hM1)) hp0.ne', Real.log_mul h1p.ne' hM1.ne']
    field_simp
    ring
  rwa [heq] at dsum

lemma fanoDeltaDeriv_antitoneOn {M : ℕ} (hM : 2 ≤ M) :
    AntitoneOn (fanoDeltaDeriv M) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  unfold fanoDeltaDeriv log2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hlog2.le
  have hM1 : 0 < (M : ℝ) - 1 := M_sub_one_pos hM
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h1y : 0 < 1 - y := by linarith [hy.2]
  apply Real.log_le_log (div_pos (mul_pos h1y hM1) hy.1)
  rw [div_le_div_iff₀ hy.1 hx.1]
  have : (1 - y) * x ≤ (1 - x) * y := by nlinarith
  nlinarith

lemma fanoDeltaDeriv_pstar {M : ℕ} (hM : 2 ≤ M) :
    fanoDeltaDeriv M (1 - 1 / (M : ℝ)) = 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := M_pos hM
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := M_sub_one_pos hM
  unfold fanoDeltaDeriv log2
  have harg : (1 - (1 - 1 / (M : ℝ))) * ((M : ℝ) - 1) / (1 - 1 / (M : ℝ)) = 1 := by
    have hne : (1 : ℝ) - 1 / (M : ℝ) ≠ 0 := ne_of_gt (pstar_pos hM)
    field_simp; ring
  rw [harg, Real.log_one, zero_div]

lemma fanoDeltaDeriv_nonneg_of_le {M : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 - 1 / (M : ℝ)) : 0 ≤ fanoDeltaDeriv M p := by
  rw [← fanoDeltaDeriv_pstar hM]
  exact fanoDeltaDeriv_antitoneOn hM ⟨hp0, lt_of_le_of_lt hp (pstar_lt_one hM)⟩
    ⟨pstar_pos hM, pstar_lt_one hM⟩ hp

lemma fanoDeltaDeriv_nonpos_of_ge {M : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (hp : 1 - 1 / (M : ℝ) ≤ p) (hp1 : p < 1) : fanoDeltaDeriv M p ≤ 0 := by
  rw [← fanoDeltaDeriv_pstar hM]
  exact fanoDeltaDeriv_antitoneOn hM ⟨pstar_pos hM, pstar_lt_one hM⟩
    ⟨lt_of_lt_of_le (pstar_pos hM) hp, hp1⟩ hp

lemma fanoDelta_monotoneOn_left {M : ℕ} (hM : 2 ≤ M) :
    MonotoneOn (fanoDelta M) (Set.Icc 0 (1 - 1 / (M : ℝ))) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact (fanoDelta_continuousOn M).mono (Set.Icc_subset_Icc_right (le_of_lt (pstar_lt_one hM)))
  · intro p hp
    rw [interior_Icc] at hp
    exact (hasDerivAt_fanoDelta hM hp.1 (lt_trans hp.2 (pstar_lt_one hM))).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    rw [(hasDerivAt_fanoDelta hM hp.1 (lt_trans hp.2 (pstar_lt_one hM))).deriv]
    exact fanoDeltaDeriv_nonneg_of_le hM hp.1 hp.2.le

lemma fanoDelta_antitoneOn_right {M : ℕ} (hM : 2 ≤ M) :
    AntitoneOn (fanoDelta M) (Set.Icc (1 - 1 / (M : ℝ)) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact (fanoDelta_continuousOn M).mono (Set.Icc_subset_Icc_left (le_of_lt (pstar_pos hM)))
  · intro p hp
    rw [interior_Icc] at hp
    exact (hasDerivAt_fanoDelta hM (lt_trans (pstar_pos hM) hp.1) hp.2).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    rw [(hasDerivAt_fanoDelta hM (lt_trans (pstar_pos hM) hp.1) hp.2).deriv]
    exact fanoDeltaDeriv_nonpos_of_ge hM hp.1.le hp.2

lemma clippedFano_monotoneOn {M : ℕ} (hM : 2 ≤ M) :
    MonotoneOn (clippedFano M) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold clippedFano
  refine fanoDelta_monotoneOn_left hM ?_ ?_ (min_le_min_right _ hxy)
  · exact ⟨le_min hx.1 (le_of_lt (pstar_pos hM)), min_le_right _ _⟩
  · exact ⟨le_min hy.1 (le_of_lt (pstar_pos hM)), min_le_right _ _⟩

lemma fanoDelta_le_clippedFano {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    fanoDelta M p ≤ clippedFano M p := by
  by_cases h : p ≤ 1 - 1 / (M : ℝ)
  · rw [clippedFano_eq_fanoDelta h]
  · push_neg at h
    rw [clippedFano_eq_log2 hM h.le, ← fanoDelta_pstar hM]
    exact fanoDelta_antitoneOn_right hM ⟨le_rfl, le_of_lt (pstar_lt_one hM)⟩ ⟨h.le, hp.2⟩ h.le

lemma clippedFano_le_log2 {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    clippedFano M p ≤ log2 (M : ℝ) := by
  rw [← clippedFano_eq_log2 hM (le_of_lt (pstar_lt_one hM))]
  exact clippedFano_monotoneOn hM hp ⟨by norm_num, le_rfl⟩ hp.2

lemma hasDerivAt_clippedFano {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p) :
    HasDerivAt (clippedFano M) (clippedFanoDeriv M p) p := by
  set pstar := (1 : ℝ) - 1 / (M : ℝ) with hpstar_def
  rcases lt_trichotomy p pstar with hlt | rfl | hgt
  · have hderiv := hasDerivAt_fanoDelta hM hp0 (lt_trans hlt (pstar_lt_one hM))
    have hval : clippedFanoDeriv M p = fanoDeltaDeriv M p := by
      unfold clippedFanoDeriv; exact if_pos hlt
    rw [hval]
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with x hx
    exact clippedFano_eq_fanoDelta hx.le
  · have hval : clippedFanoDeriv M pstar = 0 := by
      unfold clippedFanoDeriv; simp [hpstar_def]
    rw [hval]
    -- Left derivative is fanoDeltaDeriv M pstar = 0; right derivative is 0 (constant).
    have hleft : HasDerivWithinAt (clippedFano M) 0 (Set.Iic pstar) pstar := by
      have hd := (hasDerivAt_fanoDelta hM (pstar_pos hM) (pstar_lt_one hM)).hasDerivWithinAt
        (s := Set.Iic pstar)
      rw [fanoDeltaDeriv_pstar hM] at hd
      refine hd.congr (fun x hx => clippedFano_eq_fanoDelta hx) (clippedFano_eq_fanoDelta le_rfl)
    have hright : HasDerivWithinAt (clippedFano M) 0 (Set.Ici pstar) pstar := by
      have hd : HasDerivWithinAt (fun _ : ℝ => log2 (M : ℝ)) 0 (Set.Ici pstar) pstar :=
        hasDerivWithinAt_const pstar (Set.Ici pstar) (log2 (M : ℝ))
      refine hd.congr (fun x hx => clippedFano_eq_log2 hM hx) (clippedFano_eq_log2 hM le_rfl)
    rw [hasDerivAt_iff_tendsto_slope]
    have hL := hasDerivWithinAt_iff_tendsto_slope.mp hleft
    have hR := hasDerivWithinAt_iff_tendsto_slope.mp hright
    have hunion : (Set.Iic pstar \ {pstar}) ∪ (Set.Ici pstar \ {pstar}) = {pstar}ᶜ := by
      ext x; simp only [Set.mem_union, Set.mem_diff, Set.mem_Iic, Set.mem_Ici,
        Set.mem_singleton_iff, Set.mem_compl_iff]
      constructor
      · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
      · intro hne; rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨h.le, hne⟩
        · exact Or.inr ⟨h.le, hne⟩
    rw [← hunion, nhdsWithin_union]
    exact hL.sup hR
  · have hval : clippedFanoDeriv M p = 0 := by
      unfold clippedFanoDeriv; exact if_neg (not_lt.mpr hgt.le)
    rw [hval]
    refine (hasDerivAt_const p (log2 (M : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    exact clippedFano_eq_log2 hM hx.le

lemma clippedFanoDeriv_antitoneOn {M : ℕ} (hM : 2 ≤ M) :
    AntitoneOn (clippedFanoDeriv M) (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold clippedFanoDeriv
  by_cases hx1 : x < 1 - 1 / (M : ℝ) <;> by_cases hy1 : y < 1 - 1 / (M : ℝ)
  · simp only [hx1, hy1, ↓reduceIte]
    exact fanoDeltaDeriv_antitoneOn hM
      ⟨hx, lt_trans hx1 (pstar_lt_one hM)⟩
      ⟨hy, lt_trans hy1 (pstar_lt_one hM)⟩ hxy
  · simp only [hx1, hy1, ↓reduceIte]
    exact fanoDeltaDeriv_nonneg_of_le hM hx hx1.le
  · exfalso; exact hx1 (lt_of_le_of_lt hxy hy1)
  · simp only [hx1, hy1, ↓reduceIte, le_refl]

lemma clippedFanoDeriv_continuousOn {M : ℕ} (hM : 2 ≤ M) :
    ContinuousOn (clippedFanoDeriv M) (Set.Ioi 0) := by
  set pstar := (1 : ℝ) - 1 / (M : ℝ) with hpstar_def
  have hcont_left : ContinuousOn (fanoDeltaDeriv M) (Set.Ioo 0 1) := by
    unfold fanoDeltaDeriv log2
    have hM1 : 0 < (M : ℝ) - 1 := M_sub_one_pos hM
    refine (ContinuousOn.div_const ?_ _)
    refine ContinuousOn.log ?_ (fun p hp => ne_of_gt (by
      have h1p : 0 < 1 - p := by linarith [hp.2]
      exact div_pos (mul_pos h1p hM1) hp.1))
    exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).div
      continuousOn_id (fun p hp => ne_of_gt hp.1)
  have hmax_cont : ContinuousOn (fun y => max (fanoDeltaDeriv M y) 0) (Set.Ioo 0 1) :=
    fun x hx => (hcont_left x hx).max continuousWithinAt_const
  have heq_Ioo : Set.EqOn (clippedFanoDeriv M) (fun y => max (fanoDeltaDeriv M y) 0) (Set.Ioo 0 1) := by
    intro y hy
    unfold clippedFanoDeriv
    by_cases hlt : y < 1 - 1 / (M : ℝ)
    · simp only [hlt, ↓reduceIte]
      exact (max_eq_left (fanoDeltaDeriv_nonneg_of_le hM hy.1 hlt.le)).symm
    · simp only [hlt, ↓reduceIte]
      have hge : 1 - 1 / (M : ℝ) ≤ y := not_lt.mp hlt
      exact (max_eq_right (fanoDeltaDeriv_nonpos_of_ge hM hge hy.2)).symm
  intro x hx
  rcases lt_or_ge x 1 with hx1 | hx1
  · exact ((hmax_cont.congr heq_Ioo).continuousAt (Ioo_mem_nhds hx hx1)).continuousWithinAt
  · have hgt : pstar < x := lt_of_lt_of_le (pstar_lt_one hM) hx1
    have hca : ContinuousAt (clippedFanoDeriv M) x := by
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [eventually_gt_nhds hgt] with y hy
      unfold clippedFanoDeriv
      rw [← hpstar_def]
      have hnot : ¬ (y < pstar) := not_lt.mpr hy.le
      simp only [hnot, ↓reduceIte]
    exact hca.continuousWithinAt

lemma clippedFano_contDiffOn {M : ℕ} (hM : 2 ≤ M) :
    ContDiffOn ℝ 1 (clippedFano M) (Set.Ioc 0 1) := by
  have hIoi : ContDiffOn ℝ 1 (clippedFano M) (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hasDerivAt_clippedFano hM hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact (clippedFanoDeriv_continuousOn hM).congr fun x hx =>
      (hasDerivAt_clippedFano hM hx).deriv
  exact hIoi.mono (fun _ hx => hx.1)

lemma clippedFano_concaveOn {M : ℕ} (hM : 2 ≤ M) :
    ConcaveOn ℝ (Set.Icc 0 1) (clippedFano M) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) (clippedFano_continuousOn hM) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_clippedFano hM hx.1).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hasDerivAt_clippedFano hM hx.1).deriv, (hasDerivAt_clippedFano hM hy.1).deriv]
    exact clippedFanoDeriv_antitoneOn hM hx.1 hy.1 hxy

/-- Auxiliary bound `h₂(p) ≤ 1` for `p ∈ [0, 1]`. -/
lemma binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 := by
  have h := clippedFano_le_log2 (M := 2) le_rfl ⟨hp0, hp1⟩
  have h2 : log2 ((2 : ℕ) : ℝ) = 1 := by
    unfold log2
    simp only [Nat.cast_ofNat]
    exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  have hfd : fanoDelta 2 p = binaryEntropy p := by
    unfold fanoDelta log2
    norm_num
  have hle := fanoDelta_le_clippedFano (M := 2) le_rfl ⟨hp0, hp1⟩
  linarith

/-- Linear upper bound `δ̄_M(p) ≤ 1 + p log₂ M` used in asymptotic converse limits. -/
lemma clippedFano_le_one_add {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    clippedFano M p ≤ 1 + p * log2 (M : ℝ) := by
  set q := min p (1 - 1 / (M : ℝ))
  have hq0 : 0 ≤ q := le_min hp.1 (le_of_lt (pstar_pos hM))
  have hq1 : q ≤ 1 := le_trans (min_le_left _ _) hp.2
  have hqp : q ≤ p := min_le_left _ _
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := M_sub_one_pos hM
  have hMpos : (0 : ℝ) < (M : ℝ) := M_pos hM
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlog_le : log2 ((M : ℝ) - 1) ≤ log2 (M : ℝ) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hM1 (by linarith))
      (le_of_lt (Real.log_pos (by norm_num)))
  have hlogM_nonneg : 0 ≤ log2 (M : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hMge1)
      (le_of_lt (Real.log_pos (by norm_num)))
  unfold clippedFano fanoDelta
  calc binaryEntropy q + q * log2 ((M : ℝ) - 1)
      ≤ 1 + q * log2 (M : ℝ) := by
        linarith [binaryEntropy_le_one hq0 hq1, mul_le_mul_of_nonneg_left hlog_le hq0]
    _ ≤ 1 + p * log2 (M : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hqp hlogM_nonneg]

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
