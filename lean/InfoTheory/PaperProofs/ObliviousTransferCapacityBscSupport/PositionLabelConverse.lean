import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import InfoTheory.Bridge.Coding
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AuxSecrecy

/-!
# Position-Label Converse Barrier (Theorem 3 & Proposition 1)

Formalizes:
- Truncated binary entropy `hTilde`, perspective function `g_p`, and full-quadrant
  perspective `phiPersp` with concavity and monotonicity.
- Definition 1 (`PassiveOTProtocol`, `IsAchievableOTRate`, `otCapacity`) and
  Definition 2 (`IsPositionLabelProtocol`, `IsAchievablePosLabelRate`, `posLabelCapacity`).
- Theorem 3 (`position_label_nonasymp_barrier`, `position_label_asymp_barrier`,
  `half_binaryEntropy_two_mul_le`).
- Proposition 1 (`zero_position_label_of_disjoint_key_encryption`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

/-! ### Part 1: Analytic properties of `binaryEntropy`, `hTilde`, `g_p`, and `phiPersp` -/

/-- Derivative of `binaryEntropy` on `(0, 1)`. -/
lemma hasDerivAt_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropy (log2 ((1 - x) / x)) x := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1mx : 0 < 1 - x := by linarith
  have heq : ∀ᶠ t in nhds x,
      binaryEntropy t = (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr ht.1), if_neg (not_le.mpr (by linarith [ht.2] : 0 < 1 - t))]
    ring
  have hd1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-(Real.log x + 1)) x := by
    have h := ((hasDerivAt_id x).neg).mul (Real.hasDerivAt_log (ne_of_gt hx0))
    have hfn : (-(id : ℝ → ℝ) * Real.log) = (fun t : ℝ => -t * Real.log t) := by ext t; simp
    rw [hfn] at h
    convert h using 1
    simp only [Pi.neg_apply, id_eq]; field_simp [ne_of_gt hx0]; ring
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun t : ℝ => 1 - t) := by ext t; simp
      rw [hfn] at h
      convert h using 1; ring
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have h := (Real.hasDerivAt_log (ne_of_gt h1mx)).comp x hsub
      have hfn : (Real.log ∘ fun t : ℝ => 1 - t) = (fun t : ℝ => Real.log (1 - t)) := rfl
      rw [hfn] at h
      convert h using 1
      field_simp [ne_of_gt h1mx]
    have h := hsub.mul hlog
    convert h using 1
    field_simp [ne_of_gt h1mx]
    ring
  have hd : HasDerivAt
      (fun t : ℝ => (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2)
      ((-(Real.log x + 1) - (-(Real.log (1 - x) + 1))) / Real.log 2) x :=
    (hd1.sub hd2).div_const (Real.log 2)
  have hd' : HasDerivAt binaryEntropy
      ((-(Real.log x + 1) - (-(Real.log (1 - x) + 1))) / Real.log 2) x :=
    hd.congr_of_eventuallyEq heq
  convert hd' using 1
  unfold log2
  rw [Real.log_div (ne_of_gt h1mx) (ne_of_gt hx0)]
  ring

lemma continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc 0 1) := by
  have hcont : Continuous (fun x : ℝ => (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2) :=
    (Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _
  refine hcont.continuousOn.congr fun x hx => ?_
  exact binaryEntropy_eq_negMulLog x hx.1 hx.2

lemma binaryEntropy_mono_Icc : MonotoneOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (continuousOn_binaryEntropy.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])).deriv]
    unfold log2
    refine div_nonneg (Real.log_nonneg ?_) (le_of_lt (Real.log_pos (by norm_num)))
    rw [one_le_div hx.1]
    linarith [hx.2]

lemma binaryEntropy_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : binaryEntropy x ≤ 1 := by
  have hB : shannonEntropy (ProbDist.bernoulli x hx0 hx1) = binaryEntropy x := by
    unfold shannonEntropy binaryEntropy ProbDist.bernoulli
    simp [Fintype.sum_bool]
  rw [← hB]
  have hle := shannonEntropy_le_log2_card (ProbDist.bernoulli x hx0 hx1)
  have hlog : log2 (Fintype.card Bool : ℝ) = 1 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat, log2]
    exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  linarith

/-- Truncated binary entropy `h̃(u) := h(min(u, 1/2))` on `[0, ∞)`. -/
noncomputable def hTilde (u : ℝ) : ℝ :=
  binaryEntropy (min u (1 / 2))

lemma hTilde_eq_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : hTilde u = binaryEntropy u := by
  unfold hTilde; rw [min_eq_left hu]

lemma hTilde_eq_one_of_ge_half {u : ℝ} (hu : 1 / 2 ≤ u) : hTilde u = 1 := by
  unfold hTilde; rw [min_eq_right hu, binaryEntropy_half]

lemma binaryEntropy_le_hTilde {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binaryEntropy u ≤ hTilde u := by
  by_cases h : u ≤ 1 / 2
  · rw [hTilde_eq_of_le_half h]
  · rw [hTilde_eq_one_of_ge_half (le_of_not_ge h)]
    exact binaryEntropy_le_one hu0 hu1

lemma hTilde_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ hTilde u := by
  unfold hTilde
  exact binaryEntropy_nonneg _ (le_min hu (by norm_num)) (le_trans (min_le_right _ _) (by norm_num))

lemma hTilde_mono : MonotoneOn hTilde (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold hTilde
  exact binaryEntropy_mono_Icc
    ⟨le_min hx (by norm_num), min_le_right _ _⟩
    ⟨le_min hy (by norm_num), min_le_right _ _⟩
    (min_le_min_right (1 / 2) hxy)

lemma hTilde_concaveOn : ConcaveOn ℝ (Set.Ici 0) hTilde := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmx : min x (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min hx (by norm_num), le_trans (min_le_right _ _) (by norm_num)⟩
  have hmy : min y (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min hy (by norm_num), le_trans (min_le_right _ _) (by norm_num)⟩
  have hc := concaveOn_binaryEntropy.2 hmx hmy ha hb hab
  have hcomb_le : a * min x (1 / 2) + b * min y (1 / 2) ≤ min (a * x + b * y) (1 / 2) := by
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · calc a * min x (1 / 2) + b * min y (1 / 2)
          ≤ a * (1 / 2) + b * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = (a + b) * (1 / 2) := by ring
        _ = 1 / 2 := by rw [hab, one_mul]
  have hcomb_nn : 0 ≤ a * min x (1 / 2) + b * min y (1 / 2) :=
    add_nonneg (mul_nonneg ha hmx.1) (mul_nonneg hb hmy.1)
  have hcomb_half : a * min x (1 / 2) + b * min y (1 / 2) ≤ 1 / 2 :=
    le_trans hcomb_le (min_le_right _ _)
  have hmono := binaryEntropy_mono_Icc ⟨hcomb_nn, hcomb_half⟩
    ⟨le_min (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) (by norm_num), min_le_right _ _⟩
    hcomb_le
  simpa only [smul_eq_mul, hTilde] using le_trans hc hmono

/-- Perspective function `g_p(α) = α h̃(p / α)` for `α > 0`, and `0` for `α = 0`. -/
noncomputable def g_p (p α : ℝ) : ℝ :=
  if 0 < α then α * hTilde (p / α) else 0

/-- Full-quadrant perspective `Φ(s, μ) = s h̃(μ / s)` for `s > 0`, and `0` for `s = 0`. -/
noncomputable def phiPersp (s μ : ℝ) : ℝ :=
  if 0 < s then s * hTilde (μ / s) else 0

lemma phiPersp_zero_left (μ : ℝ) : phiPersp 0 μ = 0 := by
  unfold phiPersp; simp

lemma phiPersp_mono_snd {s μ₁ μ₂ : ℝ} (hs : 0 ≤ s) (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) :
    phiPersp s μ₁ ≤ phiPersp s μ₂ := by
  unfold phiPersp
  by_cases hpos : 0 < s
  · rw [if_pos hpos, if_pos hpos]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
    exact hTilde_mono (div_nonneg hμ₁ (le_of_lt hpos))
      (div_nonneg (le_trans hμ₁ hμ) (le_of_lt hpos))
      (div_le_div_of_nonneg_right hμ (le_of_lt hpos))
  · rw [if_neg hpos, if_neg hpos]

lemma phiPersp_eq_mul_gp {n s p : ℝ} (hn : 0 < n) (hs : 0 ≤ s) :
    phiPersp s (n * p) = n * g_p p (s / n) := by
  unfold phiPersp g_p
  by_cases hpos : 0 < s
  · have hdiv : 0 < s / n := div_pos hpos hn
    rw [if_pos hpos, if_pos hdiv]
    have harg : n * p / s = p / (s / n) := by field_simp [ne_of_gt hn, ne_of_gt hpos]
    rw [harg]
    field_simp [ne_of_gt hn]
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hpos) hs
    subst hs0
    simp

/-- `Φ(s, μ)` is jointly concave on the full first quadrant `ℝ≥0 × ℝ≥0`. -/
lemma phiPersp_concaveOn :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (fun x : ℝ × ℝ => phiPersp x.1 x.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨s₁, μ₁⟩ ⟨hs₁, hμ₁⟩ ⟨s₂, μ₂⟩ ⟨hs₂, hμ₂⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  set s := a * s₁ + b * s₂
  set μ := a * μ₁ + b * μ₂
  have hs_nn : 0 ≤ s := add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂)
  by_cases hs_pos : 0 < s
  · -- Case s > 0
    have h_as1_nn : 0 ≤ a * s₁ := mul_nonneg ha hs₁
    have h_bs2_nn : 0 ≤ b * s₂ := mul_nonneg hb hs₂
    by_cases h1 : 0 < a * s₁
    · by_cases h2 : 0 < b * s₂
      · -- Both a*s₁ > 0 and b*s₂ > 0
        have ha_pos : 0 < a := pos_of_mul_pos_left h1 hs₁
        have hs1_pos : 0 < s₁ := pos_of_mul_pos_right h1 ha
        have hb_pos : 0 < b := pos_of_mul_pos_left h2 hs₂
        have hs2_pos : 0 < s₂ := pos_of_mul_pos_right h2 hb
        unfold phiPersp
        rw [if_pos hs1_pos, if_pos hs2_pos, if_pos hs_pos]
        have hw1 : 0 ≤ a * s₁ / s := div_nonneg (le_of_lt h1) (le_of_lt hs_pos)
        have hw2 : 0 ≤ b * s₂ / s := div_nonneg (le_of_lt h2) (le_of_lt hs_pos)
        have hwsum : a * s₁ / s + b * s₂ / s = 1 := by
          rw [← add_div]; exact div_self (ne_of_gt hs_pos)
        have hc := hTilde_concaveOn.2
          (show (μ₁ / s₁) ∈ Set.Ici (0 : ℝ) from div_nonneg hμ₁ (le_of_lt hs1_pos))
          (show (μ₂ / s₂) ∈ Set.Ici (0 : ℝ) from div_nonneg hμ₂ (le_of_lt hs2_pos)) hw1 hw2 hwsum
        have harg : (a * s₁ / s) • (μ₁ / s₁) + (b * s₂ / s) • (μ₂ / s₂) = μ / s := by
          simp only [smul_eq_mul]
          dsimp only [s, μ]
          field_simp [ne_of_gt hs_pos, ne_of_gt hs1_pos, ne_of_gt hs2_pos]
        rw [harg] at hc
        have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt hs_pos)
        calc a * (s₁ * hTilde (μ₁ / s₁)) + b * (s₂ * hTilde (μ₂ / s₂))
            = s * ((a * s₁ / s) • hTilde (μ₁ / s₁) + (b * s₂ / s) • hTilde (μ₂ / s₂)) := by
              simp only [smul_eq_mul]; field_simp [ne_of_gt hs_pos]
          _ ≤ s * hTilde (μ / s) := hmul
      · -- a*s₁ > 0 and b*s₂ = 0
        have hbs2 : b * s₂ = 0 := le_antisymm (not_lt.mp h2) h_bs2_nn
        have hs1_pos : 0 < s₁ := pos_of_mul_pos_right h1 ha
        have hs_eq : s = a * s₁ := by dsimp only [s]; linarith
        have hterm2 : b * phiPersp s₂ μ₂ = 0 := by
          rcases mul_eq_zero.mp hbs2 with hb0 | hs20
          · rw [hb0, zero_mul]
          · rw [hs20, phiPersp_zero_left, mul_zero]
        rw [hterm2, add_zero]
        unfold phiPersp
        rw [if_pos hs1_pos, if_pos hs_pos]
        rw [hs_eq]
        have harg_le : μ₁ / s₁ ≤ μ / (a * s₁) := by
          have ha_pos : 0 < a := pos_of_mul_pos_left h1 hs₁
          have hμ_ge : a * μ₁ ≤ μ := by
            dsimp only [μ]; linarith [mul_nonneg hb hμ₂]
          calc μ₁ / s₁ = (a * μ₁) / (a * s₁) := by field_simp [ne_of_gt ha_pos, ne_of_gt hs1_pos]
            _ ≤ μ / (a * s₁) := div_le_div_of_nonneg_right hμ_ge (le_of_lt h1)
        have hmono := hTilde_mono (div_nonneg hμ₁ (le_of_lt hs1_pos))
          (div_nonneg (add_nonneg (mul_nonneg ha hμ₁) (mul_nonneg hb hμ₂)) (le_of_lt h1)) harg_le
        calc a * (s₁ * hTilde (μ₁ / s₁))
            = a * s₁ * hTilde (μ₁ / s₁) := by ring
          _ ≤ a * s₁ * hTilde (μ / (a * s₁)) := mul_le_mul_of_nonneg_left hmono (le_of_lt h1)
    · -- a*s₁ = 0, so b*s₂ > 0
      have has1 : a * s₁ = 0 := le_antisymm (not_lt.mp h1) h_as1_nn
      have h2 : 0 < b * s₂ := by dsimp only [s] at hs_pos; linarith
      have hs2_pos : 0 < s₂ := pos_of_mul_pos_right h2 hb
      have hs_eq : s = b * s₂ := by dsimp only [s]; linarith
      have hterm1 : a * phiPersp s₁ μ₁ = 0 := by
        rcases mul_eq_zero.mp has1 with ha0 | hs10
        · rw [ha0, zero_mul]
        · rw [hs10, phiPersp_zero_left, mul_zero]
      rw [hterm1, zero_add]
      unfold phiPersp
      rw [if_pos hs2_pos, if_pos hs_pos]
      rw [hs_eq]
      have harg_le : μ₂ / s₂ ≤ μ / (b * s₂) := by
        have hb_pos : 0 < b := pos_of_mul_pos_left h2 hs₂
        have hμ_ge : b * μ₂ ≤ μ := by
          dsimp only [μ]; linarith [mul_nonneg ha hμ₁]
        calc μ₂ / s₂ = (b * μ₂) / (b * s₂) := by field_simp [ne_of_gt hb_pos, ne_of_gt hs2_pos]
          _ ≤ μ / (b * s₂) := div_le_div_of_nonneg_right hμ_ge (le_of_lt h2)
      have hmono := hTilde_mono (div_nonneg hμ₂ (le_of_lt hs2_pos))
        (div_nonneg (add_nonneg (mul_nonneg ha hμ₁) (mul_nonneg hb hμ₂)) (le_of_lt h2)) harg_le
      calc b * (s₂ * hTilde (μ₂ / s₂))
          = b * s₂ * hTilde (μ₂ / s₂) := by ring
        _ ≤ b * s₂ * hTilde (μ / (b * s₂)) := mul_le_mul_of_nonneg_left hmono (le_of_lt h2)
  · -- Case s = 0: both a*s₁ = 0 and b*s₂ = 0
    have hs0 : s = 0 := le_antisymm (not_lt.mp hs_pos) hs_nn
    have has1 : a * s₁ = 0 := by
      have h1 := mul_nonneg ha hs₁
      have h2 := mul_nonneg hb hs₂
      dsimp only [s] at hs0; linarith
    have hbs2 : b * s₂ = 0 := by
      dsimp only [s] at hs0; linarith
    have hterm1 : a * phiPersp s₁ μ₁ = 0 := by
      rcases mul_eq_zero.mp has1 with ha0 | hs10
      · rw [ha0, zero_mul]
      · rw [hs10, phiPersp_zero_left, mul_zero]
    have hterm2 : b * phiPersp s₂ μ₂ = 0 := by
      rcases mul_eq_zero.mp hbs2 with hb0 | hs20
      · rw [hb0, zero_mul]
      · rw [hs20, phiPersp_zero_left, mul_zero]
    rw [hterm1, hterm2, hs0, phiPersp_zero_left]; norm_num

/-- `g_p(α)` is nondecreasing on `[0, ∞)` for `p > 0`. -/
lemma g_p_mono {p : ℝ} (hp : 0 < p) : MonotoneOn (g_p p) (Set.Ici 0) := by
  have hgp_eq : ∀ α, 0 ≤ α → α ≤ 2 * p → g_p p α = α := by
    intro α hα0 hα2p
    unfold g_p
    by_cases hpos : 0 < α
    · rw [if_pos hpos, hTilde_eq_one_of_ge_half, mul_one]
      rw [le_div_iff₀ hpos]; linarith
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) hα0
      rw [if_neg hpos, h0]
  have hgp_gt : ∀ α, 2 * p < α → g_p p α = α * binaryEntropy (p / α) := by
    intro α hα
    unfold g_p
    have hpos : 0 < α := by linarith
    rw [if_pos hpos, hTilde_eq_of_le_half]
    rw [div_le_iff₀ hpos]; linarith
  have hmono_right : MonotoneOn (fun α => α * binaryEntropy (p / α)) (Set.Ici (2 * p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (2 * p)) ?_ ?_ ?_
    · refine continuousOn_id.mul (continuousOn_binaryEntropy.comp ?_ ?_)
      · exact continuousOn_const.div continuousOn_id (fun α hα => ne_of_gt (by linarith [hα.out]))
      · intro α hα
        have hpos : 0 < α := by linarith [hα.out]
        exact ⟨div_nonneg (le_of_lt hp) (le_of_lt hpos),
          (div_le_one hpos).mpr (by linarith [hα.out])⟩
    · intro α hα
      rw [interior_Ici] at hα
      have hα' : 2 * p < α := hα
      have hpos : 0 < α := by linarith
      have hd_div : HasDerivAt (fun t : ℝ => p / t) (-p / α ^ 2) α := by
        have := (hasDerivAt_inv (ne_of_gt hpos)).const_mul p
        convert this using 1
        · ext t; simp [div_eq_mul_inv]
        · ring
      have hd_h : HasDerivAt (fun t : ℝ => binaryEntropy (p / t))
          (log2 ((1 - p / α) / (p / α)) * (-p / α ^ 2)) α :=
        (hasDerivAt_binaryEntropy (div_pos hp hpos) ((div_lt_one hpos).mpr (by linarith))).comp α hd_div
      exact ((hasDerivAt_id α).mul hd_h).differentiableAt.differentiableWithinAt
    · intro α hα
      rw [interior_Ici] at hα
      have hα' : 2 * p < α := hα
      have hpos : 0 < α := by linarith
      have hd_div : HasDerivAt (fun t : ℝ => p / t) (-p / α ^ 2) α := by
        have := (hasDerivAt_inv (ne_of_gt hpos)).const_mul p
        convert this using 1
        · ext t; simp [div_eq_mul_inv]
        · ring
      have hd_h : HasDerivAt (fun t : ℝ => binaryEntropy (p / t))
          (log2 ((1 - p / α) / (p / α)) * (-p / α ^ 2)) α :=
        (hasDerivAt_binaryEntropy (div_pos hp hpos) ((div_lt_one hpos).mpr (by linarith))).comp α hd_div
      have hd := (hasDerivAt_id α).mul hd_h
      have hderiv_at : deriv (fun t : ℝ => t * binaryEntropy (p / t)) α =
          1 * binaryEntropy (p / α) + α * (log2 ((1 - p / α) / (p / α)) * (-p / α ^ 2)) := hd.deriv
      rw [hderiv_at]
      -- Simplify derivative to `-log₂(1 - p/α) ≥ 0`
      have hpa_pos : 0 < p / α := div_pos hp hpos
      have h1mpa_pos : 0 < 1 - p / α := by
        have : p / α < 1 := (div_lt_one hpos).mpr (by linarith)
        linarith
      have hderiv_eq :
          1 * binaryEntropy (p / α) + α * (log2 ((1 - p / α) / (p / α)) * (-p / α ^ 2)) =
            -log2 (1 - p / α) := by
        unfold binaryEntropy negPLogP log2
        rw [if_neg (not_le.mpr hpa_pos), if_neg (not_le.mpr h1mpa_pos)]
        rw [Real.log_div (ne_of_gt h1mpa_pos) (ne_of_gt hpa_pos)]
        have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        field_simp [ne_of_gt hpos, hlog2]
        ring
      rw [hderiv_eq]
      unfold log2
      rw [← neg_div]
      refine div_nonneg ?_ (le_of_lt (Real.log_pos (by norm_num)))
      rw [neg_nonneg]
      exact Real.log_nonpos (le_of_lt h1mpa_pos) (by linarith)
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2 * p
  · by_cases hy2 : y ≤ 2 * p
    · rw [hgp_eq x hx hx2, hgp_eq y hy hy2]; exact hxy
    · have hy2' : 2 * p < y := lt_of_not_ge hy2
      rw [hgp_eq x hx hx2, hgp_gt y hy2']
      have h2p_eq : 2 * p = (2 * p) * binaryEntropy (p / (2 * p)) := by
        have hdiv : p / (2 * p) = 1 / 2 := by field_simp [ne_of_gt hp]
        rw [hdiv, binaryEntropy_half, mul_one]
      calc x ≤ 2 * p := hx2
        _ = (2 * p) * binaryEntropy (p / (2 * p)) := h2p_eq
        _ ≤ y * binaryEntropy (p / y) := hmono_right (Set.self_mem_Ici) (le_of_lt hy2') (le_of_lt hy2')
  · have hx2' : 2 * p < x := lt_of_not_ge hx2
    have hy2' : 2 * p < y := lt_of_lt_of_le hx2' hxy
    rw [hgp_gt x hx2', hgp_gt y hy2']
    exact hmono_right (le_of_lt hx2') (le_of_lt hy2') hxy

/-- `g_p(α)` is continuous on `[0, ∞)` for `p > 0`. -/
lemma g_p_continuousOn {p : ℝ} (hp : 0 < p) : ContinuousOn (g_p p) (Set.Ici 0) := by
  have h1 : ContinuousOn (g_p p) (Set.Icc 0 (2 * p)) := by
    refine continuousOn_id.congr fun α hα => ?_
    unfold g_p
    by_cases hpos : 0 < α
    · rw [if_pos hpos, hTilde_eq_one_of_ge_half, mul_one]
      · rfl
      · rw [le_div_iff₀ hpos]; linarith [hα.2]
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) hα.1
      rw [if_neg hpos, h0]; rfl
  have h2 : ContinuousOn (g_p p) (Set.Ici (2 * p)) := by
    have hc : ContinuousOn (fun α : ℝ => α * binaryEntropy (p / α)) (Set.Ici (2 * p)) := by
      refine continuousOn_id.mul (continuousOn_binaryEntropy.comp ?_ ?_)
      · exact continuousOn_const.div continuousOn_id (fun α hα => ne_of_gt (by linarith [hα.out]))
      · intro α hα
        have hpos : 0 < α := by linarith [hα.out]
        exact ⟨div_nonneg (le_of_lt hp) (le_of_lt hpos),
          (div_le_one hpos).mpr (by linarith [hα.out])⟩
    refine hc.congr fun α hα => ?_
    unfold g_p
    have hpos : 0 < α := by linarith [hα.out]
    rw [if_pos hpos, hTilde_eq_of_le_half]
    rw [div_le_iff₀ hpos]; linarith [hα.out]
  have hunion : Set.Icc (0 : ℝ) (2 * p) ∪ Set.Ici (2 * p) = Set.Ici 0 := by
    ext α; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (⟨h0, _⟩ | h2p)
      · exact h0
      · linarith
    · intro h0
      by_cases h : α ≤ 2 * p
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr (le_of_not_ge h)
  rw [← hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici

lemma g_p_half (p : ℝ) : g_p p (1 / 2) = (1 / 2) * hTilde (2 * p) := by
  unfold g_p
  rw [if_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 2; ring

/-- For `p ∈ (0, 1/4]`, `(1/2) * h(2p) ≤ h(p) - p`. -/
theorem half_binaryEntropy_two_mul_le {p : ℝ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    (1 / 2 : ℝ) * binaryEntropy (2 * p) ≤ binaryEntropy p - p := by
  let ξ : ℝ → ℝ := fun t => binaryEntropy t - (1 / 2 : ℝ) * binaryEntropy (2 * t) - t
  have hξ0 : ξ 0 = 0 := by
    dsimp only [ξ]
    simp [binaryEntropy_zero]
  have hmono : MonotoneOn ξ (Set.Icc 0 (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) ?_ ?_ ?_
    · refine (continuousOn_binaryEntropy.mono (Set.Icc_subset_Icc_right (by norm_num))).sub ?_ |>.sub continuousOn_id
      refine continuousOn_const.mul (continuousOn_binaryEntropy.comp (continuousOn_const.mul continuousOn_id) ?_)
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ht.1
      have ht4 : t < 1 / 4 := ht.2
      have hd1 := hasDerivAt_binaryEntropy ht0 (by linarith)
      have hd2 := (hasDerivAt_binaryEntropy (by linarith) (by linarith)).comp t
        (show HasDerivAt (fun s : ℝ => 2 * s) 2 t by
          have h := (hasDerivAt_id t).const_mul (2 : ℝ)
          convert h using 1
          · ext s; simp
          · ring)
      exact ((hd1.sub (hd2.const_mul (1 / 2 : ℝ))).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ht.1
      have ht4 : t < 1 / 4 := ht.2
      have hd1 := hasDerivAt_binaryEntropy ht0 (by linarith)
      have hd2 := (hasDerivAt_binaryEntropy (by linarith) (by linarith)).comp t
        (show HasDerivAt (fun s : ℝ => 2 * s) 2 t by
          have h := (hasDerivAt_id t).const_mul (2 : ℝ)
          convert h using 1
          · ext s; simp
          · ring)
      have hd := (hd1.sub (hd2.const_mul (1 / 2 : ℝ))).sub (hasDerivAt_id t)
      have hderiv_at : deriv ξ t =
          log2 ((1 - t) / t) - 1 / 2 * (log2 ((1 - 2 * t) / (2 * t)) * 2) - 1 := hd.deriv
      rw [hderiv_at]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1m2t : 0 < 1 - 2 * t := by linarith [ht.2]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsimp :
          log2 ((1 - t) / t) - 1 / 2 * (log2 ((1 - 2 * t) / (2 * t)) * 2) - 1 =
            log2 ((1 - t) / (1 - 2 * t)) := by
        unfold log2
        rw [Real.log_div (ne_of_gt h1mt) (ne_of_gt ht.1),
            Real.log_div (ne_of_gt h1m2t) (ne_of_gt (by linarith [ht.1] : 0 < 2 * t)),
            Real.log_div (ne_of_gt h1mt) (ne_of_gt h1m2t),
            Real.log_mul (by norm_num) (ne_of_gt ht.1)]
        field_simp [ne_of_gt hlog2]
        ring
      rw [hsimp]
      unfold log2
      refine div_nonneg (Real.log_nonneg ?_) (le_of_lt hlog2)
      rw [one_le_div h1m2t]
      linarith [ht.1]
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hp0, hp4⟩ (le_of_lt hp0)
  rw [hξ0] at hle
  dsimp only [ξ] at hle
  linarith

/-! ### Part 2: Unified Interactive Passive OT Protocol & Position-Label Class (Defs 1 & 2) -/

/-- Each step in an interactive passive OT protocol over `n` channel uses is either
    a public message from Alice, a public message from Bob, or a channel use `i ∈ Fin n`. -/
inductive ProtocolStep (n : ℕ) where
  | aliceMsg : ProtocolStep n
  | bobMsg : ProtocolStep n
  | channelUse (i : Fin n) : ProtocolStep n

/-- An `n`-use interactive passive string OT protocol for `ℓ`-bit strings over `BSC(p)`
    (Definition 1). Alice has private randomness `RA`, Bob has private randomness `RB`,
    and they execute `numSteps` causal steps (adaptive channel inputs and arbitrary two-way
    public discussion), after which Bob outputs an estimate `bobEst` from his view. -/
structure PassiveOTProtocol (n ℓ : ℕ) where
  RA : Type
  RB : Type
  MsgT : Type
  [instFinRA : Fintype RA]
  [instFinRB : Fintype RB]
  [instFinMsg : Fintype MsgT]
  [instNonemptyMsg : Nonempty MsgT]
  Pa : ProbDist RA
  Pb : ProbDist RB
  numSteps : ℕ
  stepKind : Fin numSteps → ProtocolStep n
  channelUse_inj : ∀ t₁ t₂ idx,
    stepKind t₁ = .channelUse idx → stepKind t₂ = .channelUse idx → t₁ = t₂
  defaultMsg : MsgT
  aliceSend : (t : Fin numSteps) → (Fin ℓ → Bool) → (Fin ℓ → Bool) → RA →
    (Fin t.1 → MsgT) → MsgT
  bobSend : (t : Fin numSteps) → Bool → RB → (Fin n → Option Bool) →
    (Fin t.1 → MsgT) → MsgT
  aliceChan : (t : Fin numSteps) → (Fin ℓ → Bool) → (Fin ℓ → Bool) → RA →
    (Fin t.1 → MsgT) → Bool
  bobEst : Bool → RB → (Fin n → Bool) → (Fin numSteps → MsgT) → (Fin ℓ → Bool)

attribute [instance] PassiveOTProtocol.instFinRA PassiveOTProtocol.instFinRB
  PassiveOTProtocol.instFinMsg PassiveOTProtocol.instNonemptyMsg

namespace PassiveOTProtocol

/-- Execution state after `k` steps: channel inputs so far, Bob's received bits so far,
    and public transcript prefix. -/
def execPrefix {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (s0 s1 : Fin ℓ → Bool) (b : Bool) (ra : P.RA) (rb : P.RB) (e : Fin n → Bool) :
    (k : ℕ) → k ≤ P.numSteps → (Fin n → Bool) × (Fin n → Option Bool) × (Fin k → P.MsgT)
  | 0, _ => (fun _ => false, fun _ => none, fun i => Fin.elim0 i)
  | k + 1, hk =>
    let prev := execPrefix P s0 s1 b ra rb e k (Nat.le_of_succ_le hk)
    let xPrev := prev.1
    let yPrev := prev.2.1
    let piPrev := prev.2.2
    let t : Fin P.numSteps := ⟨k, hk⟩
    match P.stepKind t with
    | .aliceMsg =>
      let m := P.aliceSend t s0 s1 ra piPrev
      (xPrev, yPrev, fun i => if h : i.1 < k then piPrev ⟨i.1, h⟩ else m)
    | .bobMsg =>
      let m := P.bobSend t b rb yPrev piPrev
      (xPrev, yPrev, fun i => if h : i.1 < k then piPrev ⟨i.1, h⟩ else m)
    | .channelUse idx =>
      let xi := P.aliceChan t s0 s1 ra piPrev
      let xNext := fun j => if j = idx then xi else xPrev j
      let yNext := fun j => if j = idx then some (xor xi (e idx)) else yPrev j
      (xNext, yNext, fun i => if h : i.1 < k then piPrev ⟨i.1, h⟩ else P.defaultMsg)

/-- Alice's final channel input vector `X^n`. -/
def Xof {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (s0 s1 : Fin ℓ → Bool) (b : Bool) (ra : P.RA) (rb : P.RB) (e : Fin n → Bool) : Fin n → Bool :=
  (P.execPrefix s0 s1 b ra rb e P.numSteps le_rfl).1

/-- Bob's channel output vector `Y^n = X^n ⊕ E^n`. -/
def Yof {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (s0 s1 : Fin ℓ → Bool) (b : Bool) (ra : P.RA) (rb : P.RB) (e : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (P.Xof s0 s1 b ra rb e i) (e i)

/-- Complete public transcript `Π`. -/
def Piof {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (s0 s1 : Fin ℓ → Bool) (b : Bool) (ra : P.RA) (rb : P.RB) (e : Fin n → Bool) :
    Fin P.numSteps → P.MsgT :=
  (P.execPrefix s0 s1 b ra rb e P.numSteps le_rfl).2.2

/-- Alice's view `V_A = (S_0, S_1, R_A, X^n, Π)`. -/
def VAof {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (s0 s1 : Fin ℓ → Bool) (b : Bool) (ra : P.RA) (rb : P.RB) (e : Fin n → Bool) :=
  (s0, s1, ra, P.Xof s0 s1 b ra rb e, P.Piof s0 s1 b ra rb e)

/-- Bob's view `V_B = (B, R_B, Y^n, Π)`. -/
def VBof {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (s0 s1 : Fin ℓ → Bool) (b : Bool) (ra : P.RA) (rb : P.RB) (e : Fin n → Bool) :=
  (b, rb, P.Yof s0 s1 b ra rb e, P.Piof s0 s1 b ra rb e)

/-- Bob's final estimate `Ŝ`. -/
def Shatof {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (s0 s1 : Fin ℓ → Bool) (b : Bool) (ra : P.RA) (rb : P.RB) (e : Fin n → Bool) :
    Fin ℓ → Bool :=
  P.bobEst b rb (P.Yof s0 s1 b ra rb e) (P.Piof s0 s1 b ra rb e)

/-- `n`-fold i.i.d. `Bern(p)` noise distribution on `Fin n → Bool`. -/
def iidBernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : ProbDist (Fin n → Bool) where
  pmf := fun e => ∏ i : Fin n, (ProbDist.bernoulli p hp0 hp1).pmf (e i)
  nonneg := fun e => Finset.prod_nonneg (fun i _ => (ProbDist.bernoulli p hp0 hp1).nonneg (e i))
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun _ _ => (ProbDist.bernoulli p hp0 hp1).sum_one)

/-- World sample space `(S_0, S_1, R_A, R_B, E^n)` for a fixed choice bit `b : Bool`. -/
abbrev WorldSpace {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ) :=
  (Fin ℓ → Bool) × (Fin ℓ → Bool) × P.RA × P.RB × (Fin n → Bool)

/-- Full sample space `(B, (S_0, S_1, R_A, R_B, E^n))`. -/
abbrev FullSpace {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ) :=
  Bool × WorldSpace P

/-- Distribution on `WorldSpace P` (conditioned on `B = b`, independent of `b`). -/
noncomputable def worldDist {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist (WorldSpace P) :=
  ProbDist.uniform.prod (ProbDist.uniform.prod (P.Pa.prod (P.Pb.prod (iidBernoulli p hp0 hp1 n))))

/-- Full joint distribution on `FullSpace P` with uniform `B`. -/
noncomputable def fullDist {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist (FullSpace P) :=
  ProbDist.uniform.prod (P.worldDist p hp0 hp1)

/-- Correctness error probability `Pr[Ŝ ≠ S_B]`. -/
noncomputable def errProb {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ∑ w : FullSpace P,
    if P.Shatof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 ≠
       (if w.1 then w.2.2.1 else w.2.1)
    then (P.fullDist p hp0 hp1).pmf w else 0

/-- Bob's privacy leakage `I(V_A; B)`. -/
noncomputable def bobLeakage {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  mutualInfo ((P.fullDist p hp0 hp1).map fun w =>
    (P.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2, w.1))

/-- Conditional distribution of `(S_{1-b}, V_B)` in world `B = b`. -/
noncomputable def worldUnchosenView {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :=
  (P.worldDist p hp0 hp1).map fun w =>
    (if b then w.1 else w.2.1,
     P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2)

/-- Alice's privacy leakage `I(S_{1-B}; V_B | B) = ½ (I(S_1; V_B | B=0) + I(S_0; V_B | B=1))`. -/
noncomputable def aliceLeakage {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  (1 / 2 : ℝ) * (mutualInfo (P.worldUnchosenView p hp0 hp1 false) +
    mutualInfo (P.worldUnchosenView p hp0 hp1 true))

/-- Public transcript distribution `P_{Π | B = b}` in world `b`. -/
noncomputable def worldPiDist {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : ProbDist (Fin P.numSteps → P.MsgT) :=
  (P.worldDist p hp0 hp1).map fun w => P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- Mask a Boolean vector `x : Fin n → Bool` to a coordinate subset `A : Finset (Fin n)`. -/
def maskVec {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Option Bool :=
  fun i => if i ∈ A then some (x i) else none

/-- **Definition 2 (`def:pos-label`, γ-Position-Label Protocol)**:
    There exist deterministic, choice-independent maps `A₀, A₁ : PiT → Finset (Fin n)`
    with `A₀(π) ∩ A₁(π) = ∅` identically and
    `H(S_{1-b} | X_{A_{1-b}(Π)}, V_B, B = b) ≤ γ` for `b ∈ {false, true}`. -/
def IsPositionLabel {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (γ : ℝ) : Prop :=
  ∃ (A0 A1 : (Fin P.numSteps → P.MsgT) → Finset (Fin n)),
    (∀ π, Disjoint (A0 π) (A1 π)) ∧
    ∀ b : Bool,
      let A := if b then A0 else A1
      condEntropy ((P.worldDist p hp0 hp1).map fun w =>
        (if b then w.1 else w.2.1,
         (maskVec (A (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))
            (P.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2),
          P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))) ≤ γ

/-- Bob's total-variation privacy leakage `d_TV(P_{B, V_A}, U_B ⊗ P_{V_A})`. -/
noncomputable def bobTVLeakage {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  let Q := (P.fullDist p hp0 hp1).map fun w =>
    (w.1, P.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)
  tvDistance Q (ProbDist.uniform.prod Q.snd)

/-- Alice's total-variation privacy leakage in world `b`:
    `d_TV(P_{S_{1-b}, V_B | B=b}, U_{S_{1-b}} ⊗ P_{V_B | B=b})`. -/
noncomputable def aliceTVLeakage {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : ℝ :=
  let Pun := P.worldUnchosenView p hp0 hp1 b
  tvDistance Pun (ProbDist.uniform.prod Pun.snd)

/-- **Definition 1**: Achievable passive OT rate `R ≥ 0` over `BSC(p)`. -/
def IsAchievableOTRate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ (ℓ : ℕ) (P : PassiveOTProtocol n ℓ),
      (Nat.floor ((n : ℝ) * R) : ℕ) ≤ ℓ ∧
      P.errProb p hp0 hp1 ≤ ε ∧
      P.bobLeakage p hp0 hp1 ≤ ε ∧
      P.aliceLeakage p hp0 hp1 ≤ ε

/-- Passive OT capacity `C_OT(BSC(p))`. -/
noncomputable def otCapacity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  sSup { R : ℝ | IsAchievableOTRate p hp0 hp1 R }

/-- **Definitions 1–2**: Operational achievable position-label OT rate `R ≥ 0`
    (with correctness, full Bob-privacy, full Alice-privacy, and `γ_n = o(n)`). -/
def IsAchievablePosLabelRate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ (ℓ : ℕ) (P : PassiveOTProtocol n ℓ) (γ : ℝ),
      (Nat.floor ((n : ℝ) * R) : ℕ) ≤ ℓ ∧
      P.errProb p hp0 hp1 ≤ ε ∧
      P.bobLeakage p hp0 hp1 ≤ ε ∧
      P.aliceLeakage p hp0 hp1 ≤ ε ∧
      P.IsPositionLabel p hp0 hp1 γ ∧
      γ ≤ (n : ℝ) * ε

/-- Optimal operational position-label OT rate `R_lab(p)` (Definitions 1–2). -/
noncomputable def posLabelCapacity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  sSup { R : ℝ | IsAchievablePosLabelRate p hp0 hp1 R }

/-- Weak converse class of position-label OT rates (no correctness, TV Bob-privacy on `Π`,
    and normalized Alice-privacy `ℓ - H(S_{1-b} | V_B, B=b) ≤ n ε`, as in Theorem 3). -/
def IsAchievableWeakPosLabelRate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ (ℓ : ℕ) (P : PassiveOTProtocol n ℓ) (γ : ℝ),
      (Nat.floor ((n : ℝ) * R) : ℕ) ≤ ℓ ∧
      P.IsPositionLabel p hp0 hp1 γ ∧
      γ ≤ (n : ℝ) * ε ∧
      tvDistance (P.worldPiDist p hp0 hp1 false) (P.worldPiDist p hp0 hp1 true) ≤ ε ∧
      (∀ b : Bool, (ℓ : ℝ) - condEntropy (P.worldUnchosenView p hp0 hp1 b) ≤ (n : ℝ) * ε)

/-- Supremum rate of the weak position-label converse class (Theorem 3). -/
noncomputable def weakPosLabelCapacity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  sSup { R : ℝ | IsAchievableWeakPosLabelRate p hp0 hp1 R }

/-- **Theorem 1**: Single-protocol exponentially secure `0`-position-label achievability:
    a single protocol sequence `(ℓ_n, P_n)` with `ℓ_n ≥ ⌊n R⌋`, `0`-position-label membership,
    and exponentially vanishing error probability, Bob's TV and MI leakage, and Alice's TV
    and MI leakage. -/
def IsExpAchievablePosLabelRate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ (ℓ : ℕ) (P : PassiveOTProtocol n ℓ),
      (Nat.floor ((n : ℝ) * R) : ℕ) ≤ ℓ ∧
      P.IsPositionLabel p hp0 hp1 0 ∧
      P.errProb p hp0 hp1 ≤ Real.exp (-c * (n : ℝ)) ∧
      P.bobTVLeakage p hp0 hp1 ≤ Real.exp (-c * (n : ℝ)) ∧
      P.bobLeakage p hp0 hp1 ≤ Real.exp (-c * (n : ℝ)) ∧
      (∀ b : Bool, P.aliceTVLeakage p hp0 hp1 b ≤ Real.exp (-c * (n : ℝ))) ∧
      P.aliceLeakage p hp0 hp1 ≤ Real.exp (-c * (n : ℝ))

/-- Exponentially secure `0`-position-label achievability implies operational
    `IsAchievablePosLabelRate`. -/
lemma IsExpAchievablePosLabelRate.isAchievablePosLabelRate {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {R : ℝ} (h : IsExpAchievablePosLabelRate p hp0 hp1 R) :
    IsAchievablePosLabelRate p hp0 hp1 R := by
  rcases h with ⟨hR0, c, hc, N₀, hN₀⟩
  refine ⟨hR0, fun ε hε => ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hc)
    have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-c * x)) Filter.atTop (nhds 0) :=
      h1.congr fun x => by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
    exact h2.comp tendsto_natCast_atTop_atTop
  have hmem := htend.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hmem
  obtain ⟨N₁, hN₁⟩ := hmem
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  obtain ⟨ℓ, P, hℓ, hpl, herr, _, hbob, _, halice⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hexp : Real.exp (-c * (n : ℝ)) ≤ ε := le_of_lt (hN₁ n (le_trans (le_max_right _ _) hn))
  exact ⟨ℓ, P, 0, hℓ, le_trans herr hexp, le_trans hbob hexp, le_trans halice hexp, hpl,
    mul_nonneg (Nat.cast_nonneg n) (le_of_lt hε)⟩

/-- Operational position-label achievability implies passive OT achievability. -/
lemma IsAchievablePosLabelRate.isAchievableOTRate {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {R : ℝ} (h : IsAchievablePosLabelRate p hp0 hp1 R) :
    IsAchievableOTRate p hp0 hp1 R := by
  rcases h with ⟨hR0, hR⟩
  refine ⟨hR0, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hR ε hε
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨ℓ, P, _, hℓ, herr, hbob, halice, _, _⟩ := hN₀ n hn
  exact ⟨ℓ, P, hℓ, herr, hbob, halice⟩

/-- Data processing + Pinsker: `TV(P_{Π|B=0}, P_{Π|B=1})² ≤ 2 ln 2 · I(V_A; B)`. -/
lemma tvDistance_worldPiDist_sq_le_bobLeakage {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (tvDistance (P.worldPiDist p hp0 hp1 false) (P.worldPiDist p hp0 hp1 true)) ^ 2 ≤
      2 * Real.log 2 * P.bobLeakage p hp0 hp1 := by
  set Q_VA := (P.fullDist p hp0 hp1).map fun w =>
    (w.1, P.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)
  set Q_Pi := Q_VA.map (Prod.map id (fun va => va.2.2.2.2))
  -- 1. Symmetry of mutualInfo: I(B; V_A) = I(V_A; B) = bobLeakage
  have hmi_symm : mutualInfo Q_VA = P.bobLeakage p hp0 hp1 := by
    unfold bobLeakage
    set Q_swap := (P.fullDist p hp0 hp1).map fun w =>
      (P.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2, w.1)
    have hQswap : Q_swap = Q_VA.map Prod.swap := by
      dsimp only [Q_swap, Q_VA]
      rw [probDist_map_comp]
      exact probDist_map_congr (fun _ => rfl) _
    have hH_eq : shannonEntropy Q_swap = shannonEntropy Q_VA := by
      rw [hQswap]
      exact le_antisymm (shannonEntropy_map_le Prod.swap Q_VA) (by
        have hcomp : Q_VA = (Q_VA.map Prod.swap).map Prod.swap := by
          rw [probDist_map_comp]
          symm
          exact probDist_map_id Q_VA |>.symm.trans (probDist_map_congr (fun ⟨_, _⟩ => rfl) Q_VA) |>.symm
        conv_lhs => rw [hcomp]
        exact shannonEntropy_map_le Prod.swap _)
    have hfst_eq : Q_swap.fst = Q_VA.snd := by
      classical
      rw [hQswap]; refine probDist_ext fun va => ?_
      unfold ProbDist.fst ProbDist.snd ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (b, va)]
      · simp
      · intro a _ ha
        have hne : a.swap ≠ (va, b) := fun h => ha (by cases a; simp [Prod.swap] at h; exact Prod.ext h.2 h.1)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd_eq : Q_swap.snd = Q_VA.fst := by
      classical
      rw [hQswap]; refine probDist_ext fun b => ?_
      unfold ProbDist.fst ProbDist.snd ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun va _ => ?_
      rw [Finset.sum_eq_single (b, va)]
      · simp
      · intro a _ ha
        have hne : a.swap ≠ (va, b) := fun h => ha (by cases a; simp [Prod.swap] at h; exact Prod.ext h.2 h.1)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold mutualInfo
    rw [hH_eq, hfst_eq, hsnd_eq]; ring
  -- 2. Data processing: I(B; Π) ≤ I(B; V_A)
  have hdpi : mutualInfo Q_Pi ≤ P.bobLeakage p hp0 hp1 := by
    rw [← hmi_symm]
    exact mutualInfo_map_right_le Q_VA (fun va => va.2.2.2.2)
  -- 3. Pinsker: 2 TV(Q_Pi, Q_Pi.fst × Q_Pi.snd)^2 ≤ ln 2 * I(B; Π)
  have hpinsker : 2 * (tvDistance Q_Pi (Q_Pi.fst.prod Q_Pi.snd)) ^ 2 ≤
      Real.log 2 * mutualInfo Q_Pi := by
    rw [mutualInfo_eq_klDivergence]
    exact pinsker_inequality Q_Pi (Q_Pi.fst.prod Q_Pi.snd) (absCont_prod_marginals Q_Pi)
  -- 4. Identify Q_Pi.pmf (b, pi) = (1/2) * (worldPiDist b).pmf pi
  have hQpi_pmf : ∀ (b : Bool) (pi : Fin P.numSteps → P.MsgT),
      Q_Pi.pmf (b, pi) = (1 / 2 : ℝ) * (P.worldPiDist p hp0 hp1 b).pmf pi := by
    intro b pi
    dsimp only [Q_Pi, Q_VA]
    rw [probDist_map_comp]
    unfold worldPiDist fullDist ProbDist.map ProbDist.prod
    dsimp only [Function.comp_apply, Prod.map, id_eq, VAof]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [Prod.mk.injEq, true_and, ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2 = pi <;> simp [h]
    · intro b' _ hne; refine Finset.sum_eq_zero fun w _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQpi_fst : ∀ b : Bool, Q_Pi.fst.pmf b = 1 / 2 := by
    intro b
    change ∑ pi, Q_Pi.pmf (b, pi) = 1 / 2
    simp_rw [hQpi_pmf, ← Finset.mul_sum, (P.worldPiDist p hp0 hp1 b).sum_one, mul_one]
  have hQpi_snd : ∀ pi, Q_Pi.snd.pmf pi =
      (1 / 2 : ℝ) * ((P.worldPiDist p hp0 hp1 false).pmf pi +
        (P.worldPiDist p hp0 hp1 true).pmf pi) := by
    intro pi
    change ∑ b : Bool, Q_Pi.pmf (b, pi) = _
    rw [Fintype.sum_bool, hQpi_pmf, hQpi_pmf]; ring
  have htv_eq : tvDistance (P.worldPiDist p hp0 hp1 false)
      (P.worldPiDist p hp0 hp1 true) = 2 * tvDistance Q_Pi (Q_Pi.fst.prod Q_Pi.snd) := by
    unfold tvDistance
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ProbDist.prod, hQpi_pmf, hQpi_fst, hQpi_snd]
    have h1 : ∀ pi, |(1 / 2 : ℝ) * (P.worldPiDist p hp0 hp1 false).pmf pi -
        1 / (2 : ℝ) * ((1 / 2 : ℝ) * ((P.worldPiDist p hp0 hp1 false).pmf pi +
          (P.worldPiDist p hp0 hp1 true).pmf pi))| =
        (1 / 4 : ℝ) * |(P.worldPiDist p hp0 hp1 false).pmf pi -
          (P.worldPiDist p hp0 hp1 true).pmf pi| := by
      intro pi
      have hr : (1 / 2 : ℝ) * (P.worldPiDist p hp0 hp1 false).pmf pi -
        1 / (2 : ℝ) * ((1 / 2 : ℝ) * ((P.worldPiDist p hp0 hp1 false).pmf pi +
          (P.worldPiDist p hp0 hp1 true).pmf pi)) =
        (1 / 4 : ℝ) * ((P.worldPiDist p hp0 hp1 false).pmf pi -
          (P.worldPiDist p hp0 hp1 true).pmf pi) := by ring
      rw [hr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h2 : ∀ pi, |(1 / 2 : ℝ) * (P.worldPiDist p hp0 hp1 true).pmf pi -
        1 / (2 : ℝ) * ((1 / 2 : ℝ) * ((P.worldPiDist p hp0 hp1 false).pmf pi +
          (P.worldPiDist p hp0 hp1 true).pmf pi))| =
        (1 / 4 : ℝ) * |(P.worldPiDist p hp0 hp1 false).pmf pi -
          (P.worldPiDist p hp0 hp1 true).pmf pi| := by
      intro pi
      have hr : (1 / 2 : ℝ) * (P.worldPiDist p hp0 hp1 true).pmf pi -
        1 / (2 : ℝ) * ((1 / 2 : ℝ) * ((P.worldPiDist p hp0 hp1 false).pmf pi +
          (P.worldPiDist p hp0 hp1 true).pmf pi)) =
        (-(1 / 4 : ℝ)) * ((P.worldPiDist p hp0 hp1 false).pmf pi -
          (P.worldPiDist p hp0 hp1 true).pmf pi) := by ring
      rw [hr, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    simp_rw [h1, h2, ← Finset.mul_sum]; ring
  rw [htv_eq]
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hstep : 2 * Real.log 2 * mutualInfo Q_Pi ≤ 2 * Real.log 2 * P.bobLeakage p hp0 hp1 :=
    mul_le_mul_of_nonneg_left hdpi (by linarith)
  nlinarith

/-- Unnormalized Alice-privacy bounds `ℓ - H(S_{1-b} | V_B, B=b) ≤ 2 · aliceLeakage`. -/
lemma sub_condEntropy_worldUnchosenView_le_two_aliceLeakage {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (ℓ : ℝ) - condEntropy (P.worldUnchosenView p hp0 hp1 b) ≤ 2 * P.aliceLeakage p hp0 hp1 := by
  classical
  have hfst : (P.worldUnchosenView p hp0 hp1 b).fst = ProbDist.uniform := by
    refine probDist_ext fun s => ?_
    unfold worldUnchosenView ProbDist.fst ProbDist.map worldDist ProbDist.prod
    dsimp only
    rw [Finset.sum_comm]
    trans (∑ w : WorldSpace P, if (if b then w.1 else w.2.1) = s then
        ProbDist.uniform.pmf w.1 * (ProbDist.uniform.pmf w.2.1 *
          (P.Pa.pmf w.2.2.1 * (P.Pb.pmf w.2.2.2.1 * (iidBernoulli p hp0 hp1 n).pmf w.2.2.2.2)))
      else 0)
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2)]
      · by_cases h : (if b then w.1 else w.2.1) = s <;> simp [h]
      · intro vb _ hvb
        have hne : ¬((if b then w.1 else w.2.1, P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2) = (s, vb)) :=
          fun h => hvb (Prod.mk.inj h).2.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [Fintype.sum_prod_type]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hs1 : ∀ s0 : Fin ℓ → Bool,
          (∑ s1 : Fin ℓ → Bool, ∑ ra : P.RA, ∑ rb : P.RB, ∑ e : Fin n → Bool,
            if s1 = s then ProbDist.uniform.pmf s0 * (ProbDist.uniform.pmf s1 *
              (P.Pa.pmf ra * (P.Pb.pmf rb * (iidBernoulli p hp0 hp1 n).pmf e))) else 0) =
          ProbDist.uniform.pmf s0 * ProbDist.uniform.pmf s := by
        intro s0
        rw [Finset.sum_eq_single s]
        · simp only [↓reduceIte]
          simp_rw [← Finset.mul_sum, (iidBernoulli p hp0 hp1 n).sum_one, mul_one,
            P.Pb.sum_one, mul_one, P.Pa.sum_one, mul_one]
        · intro s1 _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hs1, ← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte]
        simp_rw [← Finset.mul_sum, (iidBernoulli p hp0 hp1 n).sum_one, mul_one,
          P.Pb.sum_one, mul_one, P.Pa.sum_one, mul_one, ProbDist.uniform.sum_one, mul_one]
      · intro s0 _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hH_unif : shannonEntropy (P.worldUnchosenView p hp0 hp1 b).fst = (ℓ : ℝ) := by
    rw [hfst]
    have hcard : (Fintype.card (Fin ℓ → Bool) : ℝ) = (2 : ℝ) ^ ℓ := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hpmf : ∀ x : Fin ℓ → Bool,
        (ProbDist.uniform : ProbDist (Fin ℓ → Bool)).pmf x = 1 / (2 : ℝ) ^ ℓ := fun _ => by
      simp [ProbDist.uniform, hcard]
    unfold shannonEntropy
    simp_rw [hpmf]
    unfold negPLogP log2
    have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ ℓ := div_pos one_pos hpos
    simp only [not_le.mpr hinv_pos, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard, one_div, Real.log_inv, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [ne_of_gt hpos, hlog2]
  have hmi_eq : (ℓ : ℝ) - condEntropy (P.worldUnchosenView p hp0 hp1 b) =
      mutualInfo (P.worldUnchosenView p hp0 hp1 b) := by
    unfold mutualInfo condEntropy
    rw [hH_unif]; ring
  rw [hmi_eq]
  unfold aliceLeakage
  have hnnF := mutualInfo_nonneg (P.worldUnchosenView p hp0 hp1 false)
  have hnnT := mutualInfo_nonneg (P.worldUnchosenView p hp0 hp1 true)
  cases b <;> linarith

/-- Operational position-label achievability implies weak position-label achievability
    (via Pinsker's inequality for Bob's privacy and unnormalized ⇒ normalized Alice-privacy). -/
lemma IsAchievablePosLabelRate.isAchievableWeakPosLabelRate {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {R : ℝ} (h : IsAchievablePosLabelRate p hp0 hp1 R) :
    IsAchievableWeakPosLabelRate p hp0 hp1 R := by
  rcases h with ⟨hR0, hR⟩
  refine ⟨hR0, fun ε hε => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε' := min (ε / 2) (ε ^ 2 / (2 * Real.log 2))
  have hε' : 0 < ε' := lt_min (by linarith) (div_pos (sq_pos_of_pos hε) (by positivity))
  obtain ⟨N₀, hN₀⟩ := hR ε' hε'
  refine ⟨max 1 N₀, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_left 1 N₀) hn)
  obtain ⟨ℓ, P, γ, hℓ, _, hbob, halice, hpl, hγ⟩ := hN₀ n (le_trans (le_max_right 1 N₀) hn)
  have hε'_le : ε' ≤ ε := le_trans (min_le_left _ _) (by linarith)
  refine ⟨ℓ, P, γ, hℓ, hpl, le_trans hγ (mul_le_mul_of_nonneg_left hε'_le (Nat.cast_nonneg n)), ?_, ?_⟩
  · have hsq := tvDistance_worldPiDist_sq_le_bobLeakage P p hp0 hp1
    have hbob_le : P.bobLeakage p hp0 hp1 ≤ ε ^ 2 / (2 * Real.log 2) :=
      le_trans hbob (min_le_right _ _)
    have hmul : 2 * Real.log 2 * P.bobLeakage p hp0 hp1 ≤ ε ^ 2 := by
      have := mul_le_mul_of_nonneg_left hbob_le (by positivity : 0 ≤ 2 * Real.log 2)
      rwa [mul_div_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * Real.log 2))] at this
    have htv_nn := tvDistance_nonneg (P.worldPiDist p hp0 hp1 false) (P.worldPiDist p hp0 hp1 true)
    nlinarith
  · intro b
    have h1 := sub_condEntropy_worldUnchosenView_le_two_aliceLeakage P p hp0 hp1 b
    have h2 : 2 * P.aliceLeakage p hp0 hp1 ≤ ε := by
      have := le_trans halice (min_le_left _ _); linarith
    have h3 : ε ≤ (n : ℝ) * ε := le_mul_of_one_le_left (le_of_lt hε) hn1
    linarith

/-- Trivial `0`-bit protocol with `0` steps (satisfies distinct channel uses vacuously). -/
noncomputable def trivialProtocol (n : ℕ) : PassiveOTProtocol n 0 where
  RA := Unit
  RB := Unit
  MsgT := Unit
  Pa := ProbDist.uniform
  Pb := ProbDist.uniform
  numSteps := 0
  stepKind := Fin.elim0
  channelUse_inj := fun t => Fin.elim0 t
  defaultMsg := ()
  aliceSend := fun t => Fin.elim0 t
  bobSend := fun t => Fin.elim0 t
  aliceChan := fun t => Fin.elim0 t
  bobEst := fun _ _ _ _ => Fin.elim0

/-- Rate `0` is operationally achievable as a `0`-position-label OT rate. -/
lemma isAchievablePosLabelRate_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsAchievablePosLabelRate p hp0 hp1 0 := by
  classical
  refine ⟨le_rfl, fun ε hε => ⟨1, fun n _ => ?_⟩⟩
  let P0 := trivialProtocol n
  refine ⟨0, P0, 0, by simp, ?_, ?_, ?_, ?_, mul_nonneg (Nat.cast_nonneg n) (le_of_lt hε)⟩
  · -- errProb = 0 since Fin 0 → Bool is a subsingleton
    have herr0 : P0.errProb p hp0 hp1 = 0 := by
      unfold errProb
      refine Finset.sum_eq_zero fun w _ => ?_
      have heq : P0.Shatof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 =
          (if w.1 then w.2.2.1 else w.2.1) := funext fun i => Fin.elim0 i
      simp [heq]
    linarith
  · -- bobLeakage = 0 since VAof does not depend on b (numSteps = 0)
    have hbob0 : P0.bobLeakage p hp0 hp1 = 0 := by
      unfold bobLeakage
      set Q := (P0.fullDist p hp0 hp1).map fun w =>
        (P0.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2, w.1)
      have hVA_indep : ∀ (s0 s1 : Fin 0 → Bool) (b : Bool) (ra : P0.RA) (rb : P0.RB) (e : Fin n → Bool),
          P0.VAof s0 s1 b ra rb e = P0.VAof s0 s1 false ra rb e := by
        intro s0 s1 b ra rb e
        unfold VAof Xof Piof execPrefix
        rfl
      have hprod : Q = Q.fst.prod Q.snd := by
        have hpmf : ∀ (va : _) (b' : Bool), Q.pmf (va, b') = (1 / 2 : ℝ) *
            ∑ w : WorldSpace P0, if P0.VAof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2 = va
              then (P0.worldDist p hp0 hp1).pmf w else 0 := by
          intro va b'
          dsimp only [Q]; unfold ProbDist.map fullDist ProbDist.prod
          dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single b']
          · simp only [Prod.mk.injEq, and_true, ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hVA_indep]
            by_cases h : P0.VAof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2 = va <;> simp [h]
          · intro b'' _ hne; refine Finset.sum_eq_zero fun w _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine probDist_ext fun ⟨va, b⟩ => ?_
        have hfst_va : Q.fst.pmf va = ∑ w : WorldSpace P0,
            if P0.VAof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2 = va
              then (P0.worldDist p hp0 hp1).pmf w else 0 := by
          change ∑ b' : Bool, Q.pmf (va, b') = _
          rw [Fintype.sum_bool, hpmf va false, hpmf va true]; ring
        have hsnd_b : Q.snd.pmf b = 1 / 2 := by
          change ∑ va', Q.pmf (va', b) = 1 / 2
          simp_rw [hpmf _ b, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have h1 : (∑ w : WorldSpace P0, ∑ va',
              if P0.VAof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2 = va'
              then (P0.worldDist p hp0 hp1).pmf w else 0) = 1 := by
            have hin : ∀ w : WorldSpace P0, (∑ va',
                if P0.VAof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2 = va'
                then (P0.worldDist p hp0 hp1).pmf w else 0) = (P0.worldDist p hp0 hp1).pmf w := by
              intro w
              rw [Finset.sum_eq_single (P0.VAof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)]
              · simp
              · intro va' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hin]; exact (P0.worldDist p hp0 hp1).sum_one
          rw [h1, mul_one]
        unfold ProbDist.prod; dsimp only
        rw [hpmf va b, hfst_va, hsnd_b]; ring
      exact (mutualInfo_eq_zero_iff_indep Q).mpr hprod
    linarith
  · -- aliceLeakage = 0 since Fin 0 → Bool has cardinality 1
    have halice0 : P0.aliceLeakage p hp0 hp1 = 0 := by
      unfold aliceLeakage
      have hmi0 : ∀ b : Bool, mutualInfo (P0.worldUnchosenView p hp0 hp1 b) = 0 := by
        intro b
        have hle : mutualInfo (P0.worldUnchosenView p hp0 hp1 b) ≤
            shannonEntropy (P0.worldUnchosenView p hp0 hp1 b).fst := by
          have hnn := condEntropy_nonneg (P0.worldUnchosenView p hp0 hp1 b)
          unfold mutualInfo condEntropy at *; linarith
        have hH0 : shannonEntropy (P0.worldUnchosenView p hp0 hp1 b).fst = 0 :=
          shannonEntropy_eq_zero_of_card_le_one _ (by simp)
        exact le_antisymm (by linarith) (mutualInfo_nonneg _)
      rw [hmi0 false, hmi0 true]; ring
    linarith
  · -- 0-position-label
    refine ⟨fun _ => ∅, fun _ => ∅, fun _ => Finset.disjoint_empty_left _, fun b => ?_⟩
    have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
    refine le_trans (condEntropy_le_log2_card _) ?_
    rw [hcard]; simp [log2]

/-! ### Part 3: Helper Lemmas for Theorem 3 -/

/-- Hamming weight of `e : Fin n → Bool`. -/
def hammingWt {n : ℕ} (e : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => e i = true)).card

/-- Expected Hamming weight of `iidBernoulli p n` is `n * p`. -/
lemma expected_hammingWt_iidBernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ e : Fin n → Bool, (iidBernoulli p hp0 hp1 n).pmf e * (hammingWt e : ℝ) = (n : ℝ) * p := by
  have hwt : ∀ e : Fin n → Bool, (hammingWt e : ℝ) =
      ∑ i : Fin n, if e i = true then (1 : ℝ) else 0 := by
    intro e
    unfold hammingWt
    simp [Finset.sum_ite]
  simp_rw [hwt, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ e : Fin n → Bool,
          (iidBernoulli p hp0 hp1 n).pmf e * (if e i = true then (1 : ℝ) else 0)) = p := by
    intro i
    have hprod : ∀ e : Fin n → Bool,
        (iidBernoulli p hp0 hp1 n).pmf e * (if e i = true then (1 : ℝ) else 0) =
          ∏ j : Fin n, if j = i then
            (if e j = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
          else (ProbDist.bernoulli p hp0 hp1).pmf (e j) := by
      intro e
      unfold iidBernoulli
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest :
          (∏ j ∈ Finset.univ.erase i,
            if j = i then (if e j = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
            else (ProbDist.bernoulli p hp0 hp1).pmf (e j)) =
          ∏ j ∈ Finset.univ.erase i, (ProbDist.bernoulli p hp0 hp1).pmf (e j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [hrest]
      by_cases hei : e i = true
      · simp [hei]
      · simp [hei]
    simp_rw [hprod]
    have hps := (Fintype.prod_sum (fun j b => if j = i then
      (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
      else (ProbDist.bernoulli p hp0 hp1).pmf b)).symm
    rw [hps]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∑ b : Bool, if i = i then
        (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
        else (ProbDist.bernoulli p hp0 hp1).pmf b) = p := by
      simp [Fintype.sum_bool, ProbDist.bernoulli]
    have h2 : (∏ j ∈ Finset.univ.erase i,
        ∑ b : Bool, if j = i then
          (if b = true then (ProbDist.bernoulli p hp0 hp1).pmf true else 0)
        else (ProbDist.bernoulli p hp0 hp1).pmf b) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [if_neg hne]
      exact (ProbDist.bernoulli p hp0 hp1).sum_one
    rw [h1, h2, mul_one]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Subadditivity of Shannon entropy for masked Boolean vectors:
    `H(maskVec A E) ≤ ∑_{i ∈ A} h(Pr[E_i = true])`. -/
lemma shannonEntropy_maskVec_le {n : ℕ} (A : Finset (Fin n)) (Q : ProbDist (Fin n → Bool)) :
    shannonEntropy (Q.map (maskVec A)) ≤
      ∑ i ∈ A, binaryEntropy (∑ e : Fin n → Bool, if e i = true then Q.pmf e else 0) := by
  classical
  -- Induction on the finset A
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hconst : ∀ e : Fin n → Bool, maskVec (∅ : Finset (Fin n)) e = fun _ => none := by
      intro e; funext i; simp [maskVec]
    have hzero : shannonEntropy (Q.map (maskVec ∅)) = 0 := by
      let P0 : ProbDist Unit := ProbDist.uniform
      have hmap : Q.map (maskVec ∅) = P0.map (fun _ => (fun _ : Fin n => (none : Option Bool))) := by
        refine probDist_ext fun f => ?_
        unfold ProbDist.map; dsimp only
        simp_rw [hconst]
        by_cases hf : (fun _ : Fin n => (none : Option Bool)) = f
        · subst hf; simp [P0, ProbDist.uniform, Q.sum_one]
        · simp [hf]
      rw [hmap]
      have hle := shannonEntropy_map_le (fun _ : Unit => (fun _ : Fin n => (none : Option Bool))) P0
      have h0 : shannonEntropy P0 = 0 := shannonEntropy_eq_zero_of_card_le_one P0 (by simp)
      exact le_antisymm (by linarith) (shannonEntropy_nonneg _)
    linarith
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    -- Factor maskVec (insert a s) through (e a, maskVec s e)
    let f : Bool × (Fin n → Option Bool) → (Fin n → Option Bool) :=
      fun p i => if i = a then some p.1 else p.2 i
    have hfactor : ∀ e : Fin n → Bool, maskVec (insert a s) e = f (e a, maskVec s e) := by
      intro e; funext i
      dsimp only [f, maskVec]
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    have hmap_eq : Q.map (maskVec (insert a s)) =
        (Q.map (fun e => (e a, maskVec s e))).map f := by
      rw [probDist_map_comp]
      exact probDist_map_congr hfactor Q
    have hsub1 : shannonEntropy (Q.map (maskVec (insert a s))) ≤
        shannonEntropy (Q.map (fun e => (e a, maskVec s e))) := by
      rw [hmap_eq]; exact shannonEntropy_map_le f _
    have hsub2 := shannonEntropy_subadd (Q.map (fun e => (e a, maskVec s e)))
    have hfst : (Q.map (fun e => (e a, maskVec s e))).fst =
        ProbDist.bernoulli (∑ e : Fin n → Bool, if e a = true then Q.pmf e else 0)
          (Finset.sum_nonneg fun e _ => by split_ifs; exact Q.nonneg e; exact le_rfl)
          (by
            calc ∑ e : Fin n → Bool, (if e a = true then Q.pmf e else 0)
                ≤ ∑ e : Fin n → Bool, Q.pmf e :=
                  Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact Q.nonneg e
              _ = 1 := Q.sum_one) := by
      rw [probDist_fst_eq_map, probDist_map_comp]
      refine probDist_ext fun b => ?_
      unfold ProbDist.map ProbDist.bernoulli; dsimp only [Function.comp_apply]
      have hcongr : ∀ b' : Bool,
          (∑ e : Fin n → Bool, @ite _ (e a = b') (Classical.propDecidable _) (Q.pmf e) 0) =
            ∑ e : Fin n → Bool, if e a = b' then Q.pmf e else 0 := fun b' =>
        Finset.sum_congr rfl fun e _ => by by_cases h : e a = b' <;> simp [h]
      rw [hcongr b]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcomp : (∑ e : Fin n → Bool, if e a = false then Q.pmf e else 0) +
            (∑ e : Fin n → Bool, if e a = true then Q.pmf e else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← Q.sum_one]
          refine Finset.sum_congr rfl fun e _ => ?_
          cases e a <;> simp
        linarith
      · simp
    have hsnd : (Q.map (fun e => (e a, maskVec s e))).snd = Q.map (maskVec s) := by
      rw [probDist_snd_eq_map, probDist_map_comp]
      rfl
    have hH_bern : shannonEntropy (Q.map (fun e => (e a, maskVec s e))).fst =
        binaryEntropy (∑ e : Fin n → Bool, if e a = true then Q.pmf e else 0) := by
      rw [hfst]
      unfold shannonEntropy binaryEntropy ProbDist.bernoulli
      simp [Fintype.sum_bool]
    rw [hH_bern, hsnd] at hsub2
    linarith

/-- Variational bound for total variation distance:
    for any `f : α → ℝ` with `0 ≤ f a ≤ 1`, `E_Q[f] - E_P[f] ≤ TV(P, Q)`. -/
lemma expect_sub_le_tvDistance {α : Type*} [Fintype α] (P Q : ProbDist α)
    (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    (∑ a : α, Q.pmf a * f a) - (∑ a : α, P.pmf a * f a) ≤ tvDistance P Q := by
  rw [← Finset.sum_sub_distrib, tvDistance_eq_sum_neg P Q]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : Q.pmf a * f a - P.pmf a * f a = (Q.pmf a - P.pmf a) * f a := by ring
  rw [h1]
  by_cases h : 0 ≤ Q.pmf a - P.pmf a
  · rw [max_eq_left h]
    calc (Q.pmf a - P.pmf a) * f a ≤ (Q.pmf a - P.pmf a) * 1 :=
          mul_le_mul_of_nonneg_left (hf1 a) h
      _ = Q.pmf a - P.pmf a := mul_one _
  · rw [max_eq_right (le_of_not_ge h)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hf0 a)

/-- Conditional entropy chain rule: `H(S | V) ≤ H(M | V) + H(S | M, V)`. -/
lemma condEntropy_le_condEntropy_add {S M V : Type*} [Fintype S] [Fintype M] [Fintype V]
    (P : ProbDist (S × M × V)) :
    condEntropy (P.map fun t => (t.1, t.2.2)) ≤
      condEntropy (P.map fun t => (t.2.1, t.2.2)) +
        condEntropy (P.map fun t => (t.1, (t.2.1, t.2.2))) := by
  have h1 : shannonEntropy (P.map fun t => (t.1, t.2.2)) ≤
      shannonEntropy (P.map fun t => (t.1, (t.2.1, t.2.2))) := by
    have hfac : P.map (fun t => (t.1, t.2.2)) =
        (P.map fun t => (t.1, (t.2.1, t.2.2))).map (fun q => (q.1, q.2.2)) := by
      rw [probDist_map_comp]; rfl
    rw [hfac]
    exact shannonEntropy_map_le _ _
  have hsnd1 : (P.map fun t => (t.1, t.2.2)).snd = (P.map fun t => (t.2.1, t.2.2)).snd := by
    rw [probDist_snd_eq_map, probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]; rfl
  have hsnd2 : (P.map fun t => (t.1, (t.2.1, t.2.2))).snd = P.map fun t => (t.2.1, t.2.2) := by
    rw [probDist_snd_eq_map, probDist_map_comp]; rfl
  unfold condEntropy
  rw [hsnd1, hsnd2]
  linarith

/-! ### Part 4: Theorem 3 (Position-Label Converse Barrier) -/

/-- **One-world bound (eq. (15))**: for a `γ`-position-label protocol with Alice-privacy
    `H(S_{1-b} | V_B, B = b) ≥ ℓ - λ`,
    `ℓ ≤ n g_p(α_{1-b}^{(b)}) + λ + γ`. -/
lemma position_label_one_world {n ℓ : ℕ} (hn : 0 < n) (P : PassiveOTProtocol n ℓ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (b : Bool)
    (A : (Fin P.numSteps → P.MsgT) → Finset (Fin n))
    {γ lam : ℝ}
    (hpos : condEntropy ((P.worldDist p (le_of_lt hp0) (by linarith)).map fun w =>
      (if b then w.1 else w.2.1,
       (maskVec (A (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))
          (P.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2),
        P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))) ≤ γ)
    (halice : (ℓ : ℝ) - lam ≤ condEntropy (P.worldUnchosenView p (le_of_lt hp0) (by linarith) b)) :
    let α := (∑ w : WorldSpace P,
        (P.worldDist p (le_of_lt hp0) (by linarith)).pmf w *
          ((A (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ)) / (n : ℝ)
    (ℓ : ℝ) ≤ (n : ℝ) * g_p p α + lam + γ := by
  classical
  dsimp only
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let W := P.worldDist p hp0' hp1'
  let S_of : WorldSpace P → (Fin ℓ → Bool) := fun w => if b then w.1 else w.2.1
  let X_of : WorldSpace P → (Fin n → Bool) := fun w => P.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let Y_of : WorldSpace P → (Fin n → Bool) := fun w => P.Yof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let Pi_of : WorldSpace P → (Fin P.numSteps → P.MsgT) := fun w => P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let VB_of : WorldSpace P → Bool × P.RB × (Fin n → Bool) × (Fin P.numSteps → P.MsgT) :=
    fun w => P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let M_of : WorldSpace P → (Fin n → Option Bool) := fun w => maskVec (A (Pi_of w)) (X_of w)
  -- Step 1: Chain rule: ℓ - λ ≤ H(M_of | V_B) + γ
  have hchain : condEntropy (P.worldUnchosenView p hp0' hp1' b) ≤
      condEntropy (W.map fun w => (M_of w, VB_of w)) + γ := by
    let T := W.map fun w => (S_of w, (M_of w, VB_of w))
    have hc := condEntropy_le_condEntropy_add T
    have hT1 : T.map (fun t => (t.1, t.2.2)) = P.worldUnchosenView p hp0' hp1' b := by
      dsimp only [T]; rw [probDist_map_comp]; rfl
    have hT2 : T.map (fun t => (t.2.1, t.2.2)) = W.map (fun w => (M_of w, VB_of w)) := by
      dsimp only [T]; rw [probDist_map_comp]; rfl
    have hT3 : T.map (fun t => (t.1, (t.2.1, t.2.2))) = T :=
      (probDist_map_congr (fun _ => rfl) T).trans (probDist_map_id T)
    rw [hT1, hT2, hT3] at hc
    linarith
  -- Step 2: Bound H(M_of | V_B) via per-v max-entropy + Jensen on phiPersp
  let P_MV := W.map fun w => (M_of w, VB_of w)
  let P_V := P_MV.snd
  -- For each realization v of V_B, define s_v = |A(v.2.2.2)| and μ_v = E[wt(E_{A(v)}) | V_B = v]
  let sv_of : Bool × P.RB × (Fin n → Bool) × (Fin P.numSteps → P.MsgT) → ℝ :=
    fun v => ((A v.2.2.2).card : ℝ)
  let μv_of : Bool × P.RB × (Fin n → Bool) × (Fin P.numSteps → P.MsgT) → ℝ :=
    fun v => if hv : 0 < P_V.pmf v then
      (∑ w : WorldSpace P, if VB_of w = v then
        W.pmf w * ((Finset.univ.filter fun i : Fin n => i ∈ A v.2.2.2 ∧ w.2.2.2.2 i = true).card : ℝ)
       else 0) / P_V.pmf v
    else 0
  have hPV_eq : ∀ v, P_V.pmf v = ∑ w : WorldSpace P, if VB_of w = v then W.pmf w else 0 := by
    intro v
    have hPV_map : P_V = W.map VB_of := by
      dsimp only [P_V, P_MV]; rw [probDist_snd_eq_map, probDist_map_comp]; rfl
    rw [hPV_map]
    unfold ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun w _ => by by_cases h : VB_of w = v <;> simp [h]
  -- Per-v entropy bound: H(M_of | V_B = v) ≤ phiPersp (sv_of v) (μv_of v)
  have hper_v : ∀ v, (hv : 0 < P_V.pmf v) →
      shannonEntropy (condDistAt P_MV v hv) ≤ phiPersp (sv_of v) (μv_of v) := by
    intro v hv
    -- Conditional distribution of E^n given V_B = v
    let Q_E : ProbDist (Fin n → Bool) :=
      { pmf := fun e => (∑ w : WorldSpace P, if VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0) / P_V.pmf v
        nonneg := fun e => div_nonneg (Finset.sum_nonneg fun w _ => by split_ifs; exact W.nonneg w; exact le_rfl) (le_of_lt hv)
        sum_one := by
          rw [← Finset.sum_div, Finset.sum_comm]
          have hsum : (∑ w : WorldSpace P, ∑ e : Fin n → Bool,
              if VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0) = P_V.pmf v := by
            rw [hPV_eq v]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_eq_single w.2.2.2.2]
            · simp
            · intro e _ he; simp [Ne.symm he]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, div_self (ne_of_gt hv)] }
    -- Bijection between M_of = maskVec (A v.2.2.2) X and maskVec (A v.2.2.2) E via XOR with v.2.2.1 (Y^n)
    let xorEquiv : (Fin n → Option Bool) ≃ (Fin n → Option Bool) :=
      { toFun := fun m i => Option.map (fun bit => xor bit (v.2.2.1 i)) (m i)
        invFun := fun m i => Option.map (fun bit => xor bit (v.2.2.1 i)) (m i)
        left_inv := fun m => by
          funext i
          cases hm : m i with
          | none => simp [hm]
          | some bit => cases bit <;> cases v.2.2.1 i <;> simp [hm]
        right_inv := fun m => by
          funext i
          cases hm : m i with
          | none => simp [hm]
          | some bit => cases bit <;> cases v.2.2.1 i <;> simp [hm] }
    have hcond_eq : condDistAt P_MV v hv = (Q_E.map (maskVec (A v.2.2.2))).map xorEquiv := by
      rw [probDist_map_comp]
      refine probDist_ext fun m => ?_
      unfold condDistAt P_MV ProbDist.map; dsimp only [Function.comp_apply, Q_E]
      have hdiv : ∀ e : Fin n → Bool,
          (@ite _ (xorEquiv (maskVec (A v.2.2.2) e) = m) (Classical.propDecidable _)
            ((∑ w : WorldSpace P, if VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0) / P_V.pmf v) 0) =
          (if xorEquiv (maskVec (A v.2.2.2) e) = m then
            (∑ w : WorldSpace P, if VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0) else 0) / P_V.pmf v := by
        intro e; by_cases h : xorEquiv (maskVec (A v.2.2.2) e) = m <;> simp [h]
      simp_rw [hdiv, ← Finset.sum_div]
      congr 1
      have hswap : (∑ e : Fin n → Bool, if xorEquiv (maskVec (A v.2.2.2) e) = m then
          ∑ w : WorldSpace P, if VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0 else 0) =
        ∑ w : WorldSpace P, ∑ e : Fin n → Bool,
          if xorEquiv (maskVec (A v.2.2.2) e) = m ∧ VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : xorEquiv (maskVec (A v.2.2.2) e) = m
        · simp only [he, true_and, ↓reduceIte]
        · simp [he]
      rw [hswap]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single w.2.2.2.2]
      · simp only [and_true]
        by_cases hvb : VB_of w = v
        · have hpi : Pi_of w = v.2.2.2 := congrArg (fun x => x.2.2.2) hvb
          have hy : Y_of w = v.2.2.1 := congrArg (fun x => x.2.2.1) hvb
          have hxe : xorEquiv (maskVec (A v.2.2.2) w.2.2.2.2) = M_of w := by
            funext i
            change Option.map (fun bit => xor bit (v.2.2.1 i))
              (if i ∈ A v.2.2.2 then some (w.2.2.2.2 i) else none) =
              if i ∈ A (Pi_of w) then some (X_of w i) else none
            rw [hpi]
            by_cases hi : i ∈ A v.2.2.2
            · simp only [hi, ↓reduceIte, Option.map_some]
              congr 1
              have hyi : v.2.2.1 i = xor (X_of w i) (w.2.2.2.2 i) := by rw [← hy]; rfl
              rw [hyi]; cases X_of w i <;> cases w.2.2.2.2 i <;> rfl
            · simp only [hi, ↓reduceIte, Option.map_none]
          rw [hxe]
          by_cases hm : M_of w = m <;> simp [hvb, hm]
        · simp [hvb]
      · intro e _ he; simp [Ne.symm he]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcond_eq, shannonEntropy_map_equiv]
    have hsub := shannonEntropy_maskVec_le (A v.2.2.2) Q_E
    by_cases hs0 : (A v.2.2.2).card = 0
    · have hAempty : A v.2.2.2 = ∅ := Finset.card_eq_zero.mp hs0
      have hphi0 : phiPersp (sv_of v) (μv_of v) = 0 := by
        dsimp only [sv_of]; rw [hs0, Nat.cast_zero, phiPersp_zero_left]
      rw [hphi0, hAempty]
      rwa [hAempty, Finset.sum_empty] at hsub
    · have hspos : (0 : ℝ) < sv_of v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
      let pi_of : Fin n → ℝ := fun i => ∑ e : Fin n → Bool, if e i = true then Q_E.pmf e else 0
      have hpi_mem : ∀ i ∈ A v.2.2.2, pi_of i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i _
        refine ⟨Finset.sum_nonneg fun e _ => by split_ifs; exact Q_E.nonneg e; exact le_rfl, ?_⟩
        calc pi_of i ≤ ∑ e : Fin n → Bool, Q_E.pmf e :=
              Finset.sum_le_sum fun e _ => by split_ifs; exact le_rfl; exact Q_E.nonneg e
          _ = 1 := Q_E.sum_one
      have hsum_pi : ∑ i ∈ A v.2.2.2, pi_of i = μv_of v := by
        dsimp only [pi_of, μv_of]
        rw [dif_pos hv]
        have h1 : ∀ i ∈ A v.2.2.2,
            (∑ e : Fin n → Bool, if e i = true then Q_E.pmf e else 0) =
              (∑ w : WorldSpace P, if VB_of w = v ∧ w.2.2.2.2 i = true then W.pmf w else 0) / P_V.pmf v := by
          intro i _
          have hite : ∀ e : Fin n → Bool,
              (if e i = true then Q_E.pmf e else 0) =
                (if e i = true then (∑ w, if VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0) else 0) / P_V.pmf v := by
            intro e; split_ifs <;> simp [Q_E]
          simp_rw [hite, ← Finset.sum_div]
          congr 1
          have hswap : (∑ e : Fin n → Bool, if e i = true then
              ∑ w : WorldSpace P, if VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0 else 0) =
            ∑ w : WorldSpace P, ∑ e : Fin n → Bool,
              if e i = true ∧ VB_of w = v ∧ w.2.2.2.2 = e then W.pmf w else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs with he
            · refine Finset.sum_congr rfl fun w _ => by simp [he]
            · simp [he]
          rw [hswap]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single w.2.2.2.2]
          · simp [and_comm]
          · intro e _ he; simp [Ne.symm he]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hvb : VB_of w = v
        · simp only [hvb, true_and, ↓reduceIte]
          have hcard : ((Finset.univ.filter fun i : Fin n => i ∈ A v.2.2.2 ∧ w.2.2.2.2 i = true).card : ℝ) =
              ∑ i ∈ A v.2.2.2, if w.2.2.2.2 i = true then (1 : ℝ) else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1
            ext i; simp
          rw [hcard, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        · simp [hvb]
      -- Jensen on binaryEntropy over i ∈ A v.2.2.2
      have hj := concaveOn_binaryEntropy.le_map_sum
        (t := A v.2.2.2) (w := fun _ => (1 : ℝ) / sv_of v) (p := pi_of)
        (fun _ _ => div_nonneg zero_le_one (le_of_lt hspos))
        (by
          rw [Finset.sum_const, nsmul_eq_mul]
          dsimp only [sv_of]
          field_simp [ne_of_gt hspos])
        hpi_mem
      simp only [smul_eq_mul] at hj
      have hj1 : (∑ i ∈ A v.2.2.2, (1 / sv_of v) * binaryEntropy (pi_of i)) =
          (∑ i ∈ A v.2.2.2, binaryEntropy (pi_of i)) / sv_of v := by
        rw [← Finset.mul_sum]; ring
      have hj2 : (∑ i ∈ A v.2.2.2, (1 / sv_of v) * pi_of i) = μv_of v / sv_of v := by
        rw [← Finset.mul_sum, hsum_pi]; ring
      rw [hj1, hj2] at hj
      have hμ_mem : μv_of v / sv_of v ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hj2]
        constructor
        · exact Finset.sum_nonneg fun i hi => mul_nonneg (div_nonneg zero_le_one (le_of_lt hspos)) (hpi_mem i hi).1
        · calc ∑ i ∈ A v.2.2.2, (1 / sv_of v) * pi_of i
              ≤ ∑ _i ∈ A v.2.2.2, (1 / sv_of v) * 1 :=
                Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpi_mem i hi).2 (div_nonneg zero_le_one (le_of_lt hspos))
            _ = 1 := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact mul_one_div_cancel (ne_of_gt hspos)
      have hle_tilde : binaryEntropy (μv_of v / sv_of v) ≤ hTilde (μv_of v / sv_of v) :=
        binaryEntropy_le_hTilde hμ_mem.1 hμ_mem.2
      have hmul := mul_le_mul_of_nonneg_left (le_trans hj hle_tilde) (le_of_lt hspos)
      rw [mul_div_cancel₀ _ (ne_of_gt hspos)] at hmul
      have hphi : phiPersp (sv_of v) (μv_of v) = sv_of v * hTilde (μv_of v / sv_of v) := by
        unfold phiPersp; rw [if_pos hspos]
      rw [hphi]
      exact le_trans hsub hmul
  -- Step 3: Average over V_B and apply Jensen to phiPersp
  have havg_le : condEntropy P_MV ≤
      phiPersp (∑ v, P_V.pmf v * sv_of v) (∑ v, P_V.pmf v * μv_of v) := by
    rw [condEntropy_eq_weighted_avg P_MV]
    have hsum1 :
        (∑ v, if hv : 0 < P_V.pmf v then P_V.pmf v * shannonEntropy (condDistAt P_MV v hv) else 0) ≤
          ∑ v, P_V.pmf v * phiPersp (sv_of v) (μv_of v) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : 0 < P_V.pmf v
      · rw [dif_pos hv]
        exact mul_le_mul_of_nonneg_left (hper_v v hv) (le_of_lt hv)
      · rw [dif_neg hv]
        have hv0 : P_V.pmf v = 0 := le_antisymm (not_lt.mp hv) (P_V.nonneg v)
        rw [hv0, zero_mul]
    have hmem : ∀ v ∈ (Finset.univ : Finset _),
        (sv_of v, μv_of v) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
      intro v _
      refine ⟨show (0 : ℝ) ≤ sv_of v from Nat.cast_nonneg _, ?_⟩
      dsimp only [μv_of]
      by_cases hv : 0 < P_V.pmf v
      · rw [dif_pos hv]
        exact div_nonneg (Finset.sum_nonneg fun w _ => by
          split_ifs; exact mul_nonneg (W.nonneg w) (Nat.cast_nonneg _); exact le_rfl) (le_of_lt hv)
      · rw [dif_neg hv]; exact Set.self_mem_Ici
    have hj := phiPersp_concaveOn.le_map_sum
      (t := Finset.univ) (w := fun v => P_V.pmf v) (p := fun v => (sv_of v, μv_of v))
      (fun v _ => P_V.nonneg v) P_V.sum_one hmem
    have hpair : (∑ v, P_V.pmf v • (sv_of v, μv_of v)) =
        (∑ v, P_V.pmf v * sv_of v, ∑ v, P_V.pmf v * μv_of v) := by
      rw [Prod.ext_iff]
      simp [Prod.fst_sum, Prod.snd_sum, smul_eq_mul]
    rw [hpair] at hj
    simp only [smul_eq_mul] at hj
    exact le_trans hsum1 hj
  -- Identify s̄ = ∑ w, W.pmf w * |A(Pi(w))| and μ̄ ≤ n * p
  have hsbar : (∑ v, P_V.pmf v * sv_of v) =
      ∑ w : WorldSpace P, W.pmf w * ((A (Pi_of w)).card : ℝ) := by
    simp_rw [hPV_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (VB_of w)]
    · simp only [↓reduceIte]; rfl
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hμbar_nn : 0 ≤ ∑ v, P_V.pmf v * μv_of v := by
    refine Finset.sum_nonneg fun v _ => mul_nonneg (P_V.nonneg v) ?_
    dsimp only [μv_of]
    by_cases hv : 0 < P_V.pmf v
    · rw [dif_pos hv]
      exact div_nonneg (Finset.sum_nonneg fun w _ => by
        split_ifs; exact mul_nonneg (W.nonneg w) (Nat.cast_nonneg _); exact le_rfl) (le_of_lt hv)
    · rw [dif_neg hv]
  have hμbar_le : (∑ v, P_V.pmf v * μv_of v) ≤ (n : ℝ) * p := by
    have hterm : ∀ v, P_V.pmf v * μv_of v =
        ∑ w : WorldSpace P, if VB_of w = v then
          W.pmf w * ((Finset.univ.filter fun i : Fin n => i ∈ A v.2.2.2 ∧ w.2.2.2.2 i = true).card : ℝ)
        else 0 := by
      intro v
      dsimp only [μv_of]
      by_cases hv : 0 < P_V.pmf v
      · rw [dif_pos hv, mul_div_cancel₀ _ (ne_of_gt hv)]
      · rw [dif_neg hv, mul_zero]
        have hv0 : P_V.pmf v = 0 := le_antisymm (not_lt.mp hv) (P_V.nonneg v)
        rw [hPV_eq v] at hv0
        symm
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hvb : VB_of w = v
        · rw [if_pos hvb]
          have hw0 : W.pmf w = 0 := by
            have hle : (if VB_of w = v then W.pmf w else 0) ≤
                ∑ w' : WorldSpace P, if VB_of w' = v then W.pmf w' else 0 :=
              Finset.single_le_sum
                (f := fun w' : WorldSpace P => if VB_of w' = v then W.pmf w' else 0)
                (fun w' _ => by
                  by_cases h : VB_of w' = v
                  · rw [if_pos h]; exact W.nonneg w'
                  · rw [if_neg h]) (Finset.mem_univ w)
            rw [if_pos hvb] at hle
            exact le_antisymm (by linarith) (W.nonneg w)
          rw [hw0, zero_mul]
        · rw [if_neg hvb]
    have hle_wt : ∀ w : WorldSpace P,
        (∑ v, if VB_of w = v then
            W.pmf w * ((Finset.univ.filter fun i : Fin n => i ∈ A v.2.2.2 ∧ w.2.2.2.2 i = true).card : ℝ)
          else 0) ≤ W.pmf w * (hammingWt w.2.2.2.2 : ℝ) := by
      intro w
      rw [Finset.sum_eq_single (VB_of w)]
      · simp only [↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (W.nonneg w)
        exact_mod_cast Finset.card_le_card (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2)
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEwt : ∑ w : WorldSpace P, W.pmf w * (hammingWt w.2.2.2.2 : ℝ) = (n : ℝ) * p := by
      dsimp only [W, worldDist]
      simp_rw [Fintype.sum_prod_type]
      simp only [ProbDist.prod]
      simp_rw [mul_assoc, ← Finset.mul_sum, expected_hammingWt_iidBernoulli p hp0' hp1' n]
      simp_rw [← Finset.sum_mul, P.Pb.sum_one, one_mul, P.Pa.sum_one, one_mul,
        ProbDist.uniform.sum_one, one_mul]
    calc ∑ v, P_V.pmf v * μv_of v
        = ∑ w : WorldSpace P, ∑ v, if VB_of w = v then
            W.pmf w * ((Finset.univ.filter fun i : Fin n => i ∈ A v.2.2.2 ∧ w.2.2.2.2 i = true).card : ℝ)
          else 0 := by simp_rw [hterm]; rw [Finset.sum_comm]
      _ ≤ ∑ w : WorldSpace P, W.pmf w * (hammingWt w.2.2.2.2 : ℝ) :=
          Finset.sum_le_sum fun w _ => hle_wt w
      _ = (n : ℝ) * p := hEwt
  have hsbar_nn : 0 ≤ ∑ v, P_V.pmf v * sv_of v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (P_V.nonneg v) (Nat.cast_nonneg _)
  have hphi_mono := phiPersp_mono_snd hsbar_nn hμbar_nn hμbar_le
  rw [phiPersp_eq_mul_gp hn_pos hsbar_nn, hsbar] at hphi_mono
  have hcmv : condEntropy P_MV ≤ (n : ℝ) * g_p p ((∑ w : WorldSpace P, W.pmf w * ((A (Pi_of w)).card : ℝ)) / (n : ℝ)) :=
    le_trans havg_le (by rw [hsbar]; exact hphi_mono)
  have hchain' : condEntropy (P.worldUnchosenView p hp0' hp1' b) ≤ condEntropy P_MV + γ := hchain
  linarith

/-- **Theorem 3 (Part 1, eq. (13), Non-Asymptotic Position-Label Converse Barrier)**:
    For any `n`-use `γ`-position-label protocol over `BSC(p)` (`p ∈ (0, 1/2)`) with
    Alice-privacy `H(S_{1-b} | V_B, B = b) ≥ ℓ - λ` and Bob-privacy
    `δ = TV(P_{Π|B=0}, P_{Π|B=1})`,
    `ℓ ≤ n min(g_p(α₁⁰), g_p(α₀⁰ + δ)) + λ + γ ≤ n g_p((1 + δ) / 2) + λ + γ`. -/
theorem position_label_nonasymp_barrier {n ℓ : ℕ} (hn : 0 < n) (P : PassiveOTProtocol n ℓ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (A0 A1 : (Fin P.numSteps → P.MsgT) → Finset (Fin n))
    (hdisj : ∀ π, Disjoint (A0 π) (A1 π))
    {γ lam : ℝ}
    (hpos : ∀ b : Bool,
      let A := if b then A0 else A1
      condEntropy ((P.worldDist p (le_of_lt hp0) (by linarith)).map fun w =>
        (if b then w.1 else w.2.1,
         (maskVec (A (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))
            (P.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2),
          P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))) ≤ γ)
    (halice : ∀ b : Bool,
      (ℓ : ℝ) - lam ≤ condEntropy (P.worldUnchosenView p (le_of_lt hp0) (by linarith) b)) :
    let hp0' : 0 ≤ p := le_of_lt hp0
    let hp1' : p ≤ 1 := by linarith
    let δ := tvDistance (P.worldPiDist p hp0' hp1' false) (P.worldPiDist p hp0' hp1' true)
    let α0_0 := (∑ w : WorldSpace P,
        (P.worldDist p hp0' hp1').pmf w *
          ((A0 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ)) / (n : ℝ)
    let α1_0 := (∑ w : WorldSpace P,
        (P.worldDist p hp0' hp1').pmf w *
          ((A1 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ)) / (n : ℝ)
    (ℓ : ℝ) ≤ (n : ℝ) * min (g_p p α1_0) (g_p p (α0_0 + δ)) + lam + γ ∧
    (n : ℝ) * min (g_p p α1_0) (g_p p (α0_0 + δ)) + lam + γ ≤
      (n : ℝ) * g_p p ((1 + δ) / 2) + lam + γ := by
  dsimp only
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let W := P.worldDist p hp0' hp1'
  let δ := tvDistance (P.worldPiDist p hp0' hp1' false) (P.worldPiDist p hp0' hp1' true)
  let α0_0 := (∑ w : WorldSpace P,
      W.pmf w * ((A0 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ)) / (n : ℝ)
  let α1_0 := (∑ w : WorldSpace P,
      W.pmf w * ((A1 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ)) / (n : ℝ)
  let α0_1 := (∑ w : WorldSpace P,
      W.pmf w * ((A0 (P.Piof w.1 w.2.1 true w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ)) / (n : ℝ)
  have hb0 := position_label_one_world hn P hp0 hp1 A1 (b := false) (hpos false) (halice false)
  have hb1 := position_label_one_world hn P hp0 hp1 A0 (b := true) (hpos true) (halice true)
  -- Show α0_1 - α0_0 ≤ δ using variational characterization of TV
  have hα_diff : α0_1 - α0_0 ≤ δ := by
    let f : (Fin P.numSteps → P.MsgT) → ℝ := fun π => ((A0 π).card : ℝ) / (n : ℝ)
    have hf0 : ∀ π, 0 ≤ f π := fun π => div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hf1 : ∀ π, f π ≤ 1 := fun π => by
      dsimp only [f]
      rw [div_le_one hn_pos]
      have hcard : (A0 π).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (A0 π)
      exact_mod_cast hcard
    have hexp : ∀ b : Bool,
        (∑ π, (P.worldPiDist p hp0' hp1' b).pmf π * f π) =
          (∑ w : WorldSpace P,
            W.pmf w * ((A0 (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ)) / (n : ℝ) := by
      intro b
      unfold worldPiDist ProbDist.map
      dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2)]
      · simp only [↓reduceIte, f]; ring
      · intro π _ hπ; simp [Ne.symm hπ]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htv := expect_sub_le_tvDistance
      (P.worldPiDist p hp0' hp1' false) (P.worldPiDist p hp0' hp1' true) f hf0 hf1
    rw [hexp true, hexp false] at htv
    exact htv
  have hα0_0_nn : 0 ≤ α0_0 := div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (W.nonneg w) (Nat.cast_nonneg _)) (le_of_lt hn_pos)
  have hα1_0_nn : 0 ≤ α1_0 := div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (W.nonneg w) (Nat.cast_nonneg _)) (le_of_lt hn_pos)
  have hα0_1_nn : 0 ≤ α0_1 := div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (W.nonneg w) (Nat.cast_nonneg _)) (le_of_lt hn_pos)
  have hδ_nn : 0 ≤ δ := tvDistance_nonneg _ _
  have hgp_le : g_p p α0_1 ≤ g_p p (α0_0 + δ) :=
    g_p_mono hp0 hα0_1_nn (add_nonneg hα0_0_nn hδ_nn) (by linarith)
  -- Disjointness: α0_0 + α1_0 ≤ 1
  have hsum_le_one : α0_0 + α1_0 ≤ 1 := by
    dsimp only [α0_0, α1_0]
    rw [← add_div, ← Finset.sum_add_distrib, div_le_one hn_pos]
    calc ∑ w : WorldSpace P,
          (W.pmf w * ((A0 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ) +
           W.pmf w * ((A1 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card : ℝ))
        ≤ ∑ w : WorldSpace P, W.pmf w * (n : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (W.nonneg w)
          have hd := hdisj (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)
          have hcard : (A0 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card +
              (A1 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2)).card ≤ n := by
            rw [← Finset.card_union_of_disjoint hd]
            simpa [Fintype.card_fin] using Finset.card_le_univ
              (A0 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2) ∪
               A1 (P.Piof w.1 w.2.1 false w.2.2.1 w.2.2.2.1 w.2.2.2.2))
          exact_mod_cast hcard
      _ = (n : ℝ) := by rw [← Finset.sum_mul, W.sum_one, one_mul]
  have hmin_le : min α1_0 (α0_0 + δ) ≤ (1 + δ) / 2 := by
    by_cases h : α1_0 ≤ α0_0 + δ
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; linarith
  have hhalf_nn : 0 ≤ (1 + δ) / 2 := by linarith
  have hmin_gp : min (g_p p α1_0) (g_p p (α0_0 + δ)) ≤ g_p p ((1 + δ) / 2) := by
    by_cases h : α1_0 ≤ α0_0 + δ
    · calc min (g_p p α1_0) (g_p p (α0_0 + δ))
          ≤ g_p p α1_0 := min_le_left _ _
        _ ≤ g_p p ((1 + δ) / 2) := g_p_mono hp0 hα1_0_nn hhalf_nn (by linarith)
    · calc min (g_p p α1_0) (g_p p (α0_0 + δ))
          ≤ g_p p (α0_0 + δ) := min_le_right _ _
        _ ≤ g_p p ((1 + δ) / 2) := g_p_mono hp0 (add_nonneg hα0_0_nn hδ_nn) hhalf_nn (by linarith)
  constructor
  · have h1 : (ℓ : ℝ) ≤ (n : ℝ) * g_p p α1_0 + lam + γ := hb0
    have h2 : (ℓ : ℝ) ≤ (n : ℝ) * g_p p (α0_0 + δ) + lam + γ := by
      have := mul_le_mul_of_nonneg_left hgp_le (le_of_lt hn_pos)
      linarith
    by_cases h : g_p p α1_0 ≤ g_p p (α0_0 + δ)
    · rw [min_eq_left h]; exact h1
    · rw [min_eq_right (le_of_not_ge h)]; exact h2
  · have := mul_le_mul_of_nonneg_left hmin_gp (le_of_lt hn_pos)
    linarith

/-- **Theorem 3 (Part 2a, Weak Converse Class)**:
    Even without correctness and under weak normalized Alice-privacy and TV Bob-privacy,
    `weakPosLabelCapacity p ≤ (1/2) h̃(2p)` for every `p ∈ (0, 1/2)`. -/
theorem position_label_weak_asymp_barrier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    weakPosLabelCapacity p (le_of_lt hp0) (by linarith) ≤ (1 / 2 : ℝ) * hTilde (2 * p) := by
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  unfold weakPosLabelCapacity
  refine csSup_le ?_ ?_
  · -- Nonempty: R = 0 is achievable (trivial 0-bit protocol)
    exact ⟨0, (isAchievablePosLabelRate_zero p hp0' hp1').isAchievableWeakPosLabelRate⟩
  · -- Upper bound on any achievable rate R
    rintro R ⟨_, hR⟩
    rw [← g_p_half p]
    refine le_of_forall_pos_le_add fun η hη => ?_
    -- Use continuity of g_p at 1/2
    have hcont : ContinuousWithinAt (g_p p) (Set.Ici 0) (1 / 2) :=
      g_p_continuousOn hp0 (1 / 2) (by norm_num)
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont (η / 2) (by linarith)
    let ε := min (δ₀ / 2) (η / 6)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨N₀, hN₀⟩ := hR ε hε_pos
    let n := max N₀ (max 1 (Nat.ceil (6 / η)))
    have hn_ge : n ≥ N₀ := le_max_left _ _
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    obtain ⟨ℓ, P, γ, hℓ, ⟨A0, A1, hdisj, hpos⟩, hγ, htv, halice⟩ := hN₀ n hn_ge
    have halice' : ∀ b : Bool, (ℓ : ℝ) - (n : ℝ) * ε ≤ condEntropy (P.worldUnchosenView p hp0' hp1' b) :=
      fun b => by linarith [halice b]
    have hbar := (position_label_nonasymp_barrier hn_pos P hp0 hp1 A0 A1 hdisj hpos halice').2
    have h1 := (position_label_nonasymp_barrier hn_pos P hp0 hp1 A0 A1 hdisj hpos halice').1
    have hℓ_bound : (ℓ : ℝ) ≤
        (n : ℝ) * g_p p ((1 + tvDistance (P.worldPiDist p hp0' hp1' false)
          (P.worldPiDist p hp0' hp1' true)) / 2) + (n : ℝ) * ε + γ := by
      linarith
    have hgp_mon : g_p p ((1 + tvDistance (P.worldPiDist p hp0' hp1' false)
          (P.worldPiDist p hp0' hp1' true)) / 2) ≤ g_p p ((1 + ε) / 2) :=
      g_p_mono hp0
        (show (0 : ℝ) ≤ (1 + tvDistance (P.worldPiDist p hp0' hp1' false)
          (P.worldPiDist p hp0' hp1' true)) / 2 by
            linarith [tvDistance_nonneg (P.worldPiDist p hp0' hp1' false) (P.worldPiDist p hp0' hp1' true)])
        (show (0 : ℝ) ≤ (1 + ε) / 2 by linarith)
        (by linarith)
    have hgp_close : g_p p ((1 + ε) / 2) ≤ g_p p (1 / 2) + η / 2 := by
      have hdist : dist ((1 + ε) / 2) (1 / 2) < δ₀ := by
        rw [Real.dist_eq]
        have : (1 + ε) / 2 - 1 / 2 = ε / 2 := by ring
        rw [this, abs_of_pos (by linarith)]
        have : ε ≤ δ₀ / 2 := min_le_left _ _
        linarith
      have hc := hδ₀ (by show (0 : ℝ) ≤ (1 + ε) / 2; linarith) hdist
      rw [Real.dist_eq] at hc
      linarith [(abs_lt.mp hc).2]
    have hfloor : (n : ℝ) * R - 1 ≤ (ℓ : ℝ) := by
      have h1' : (n : ℝ) * R - 1 < (Nat.floor ((n : ℝ) * R) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) * R)]
      have h2' : (Nat.floor ((n : ℝ) * R) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have h1_div_n : 1 / (n : ℝ) ≤ η / 6 := by
      have hceil : 6 / η ≤ (n : ℝ) := by
        have h1' : Nat.ceil (6 / η) ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1')
      rw [div_le_iff₀ hn_real]
      have : 1 ≤ (η / 6) * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ η / 6)
        have hsimp : (η / 6) * (6 / η) = 1 := by field_simp [ne_of_gt hη]
        linarith
      linarith
    have hε_le : ε ≤ η / 6 := min_le_right _ _
    have hdiv : R - 1 / (n : ℝ) ≤ g_p p ((1 + ε) / 2) + 2 * ε := by
      have hmul : (n : ℝ) * R - 1 ≤ (n : ℝ) * (g_p p ((1 + ε) / 2) + 2 * ε) := by
        have hstep := mul_le_mul_of_nonneg_left hgp_mon (le_of_lt hn_real)
        linarith
      have := (div_le_div_iff_of_pos_right hn_real).mpr hmul
      have hl : ((n : ℝ) * R - 1) / (n : ℝ) = R - 1 / (n : ℝ) := by field_simp [ne_of_gt hn_real]
      have hr : (n : ℝ) * (g_p p ((1 + ε) / 2) + 2 * ε) / (n : ℝ) = g_p p ((1 + ε) / 2) + 2 * ε := by
        field_simp [ne_of_gt hn_real]
      linarith
    linarith

/-- **Theorem 3 (Part 2, eq. (14), Asymptotic Position-Label Converse Barrier)**:
    For every `p ∈ (0, 1/2)`, the operational position-label capacity satisfies
    `R_lab(p) ≤ (1/2) h̃(2p)`. -/
theorem position_label_asymp_barrier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    posLabelCapacity p (le_of_lt hp0) (by linarith) ≤ (1 / 2 : ℝ) * hTilde (2 * p) := by
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have hweak := position_label_weak_asymp_barrier hp0 hp1
  have hbdd : BddAbove { R : ℝ | IsAchievableWeakPosLabelRate p hp0' hp1' R } := by
    refine ⟨(1 / 2 : ℝ) * hTilde (2 * p), fun R hR => ?_⟩
    -- Any weak achievable rate is bounded by weakPosLabelCapacity ≤ (1/2) h̃(2p)
    -- Actually prove directly from the csSup bound inside position_label_weak_asymp_barrier
    -- or use that every element is ≤ (1/2) h̃(2p)
    have hle : R ≤ (1 / 2 : ℝ) * hTilde (2 * p) := by
      -- We already have this via csSup if we know BddAbove, so prove BddAbove directly:
      rw [← g_p_half p]
      refine le_of_forall_pos_le_add fun η hη => ?_
      have hcont : ContinuousWithinAt (g_p p) (Set.Ici 0) (1 / 2) :=
        g_p_continuousOn hp0 (1 / 2) (by norm_num)
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont (η / 2) (by linarith)
      let ε := min (δ₀ / 2) (η / 6)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      obtain ⟨N₀, hN₀⟩ := hR.2 ε hε_pos
      let n := max N₀ (max 1 (Nat.ceil (6 / η)))
      have hn_ge : n ≥ N₀ := le_max_left _ _
      have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      obtain ⟨ℓ, P, γ, hℓ, ⟨A0, A1, hdisj, hpos⟩, hγ, htv, halice⟩ := hN₀ n hn_ge
      have halice' : ∀ b : Bool, (ℓ : ℝ) - (n : ℝ) * ε ≤ condEntropy (P.worldUnchosenView p hp0' hp1' b) :=
        fun b => by linarith [halice b]
      have hbar := (position_label_nonasymp_barrier hn_pos P hp0 hp1 A0 A1 hdisj hpos halice').2
      have h1 := (position_label_nonasymp_barrier hn_pos P hp0 hp1 A0 A1 hdisj hpos halice').1
      have hℓ_bound : (ℓ : ℝ) ≤
          (n : ℝ) * g_p p ((1 + tvDistance (P.worldPiDist p hp0' hp1' false)
            (P.worldPiDist p hp0' hp1' true)) / 2) + (n : ℝ) * ε + γ := by linarith
      have hgp_mon : g_p p ((1 + tvDistance (P.worldPiDist p hp0' hp1' false)
            (P.worldPiDist p hp0' hp1' true)) / 2) ≤ g_p p ((1 + ε) / 2) :=
        g_p_mono hp0
          (show (0 : ℝ) ≤ (1 + tvDistance (P.worldPiDist p hp0' hp1' false)
            (P.worldPiDist p hp0' hp1' true)) / 2 by
              linarith [tvDistance_nonneg (P.worldPiDist p hp0' hp1' false) (P.worldPiDist p hp0' hp1' true)])
          (show (0 : ℝ) ≤ (1 + ε) / 2 by linarith) (by linarith)
      have hgp_close : g_p p ((1 + ε) / 2) ≤ g_p p (1 / 2) + η / 2 := by
        have hdist : dist ((1 + ε) / 2) (1 / 2) < δ₀ := by
          rw [Real.dist_eq]
          have : (1 + ε) / 2 - 1 / 2 = ε / 2 := by ring
          rw [this, abs_of_pos (by linarith)]
          have : ε ≤ δ₀ / 2 := min_le_left _ _; linarith
        have hc := hδ₀ (by show (0 : ℝ) ≤ (1 + ε) / 2; linarith) hdist
        rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2]
      have hfloor : (n : ℝ) * R - 1 ≤ (ℓ : ℝ) := by
        have h1' : (n : ℝ) * R - 1 < (Nat.floor ((n : ℝ) * R) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((n : ℝ) * R)]
        have h2' : (Nat.floor ((n : ℝ) * R) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      have h1_div_n : 1 / (n : ℝ) ≤ η / 6 := by
        have hceil : 6 / η ≤ (n : ℝ) := by
          have h1' : Nat.ceil (6 / η) ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1')
        rw [div_le_iff₀ hn_real]
        have : 1 ≤ (η / 6) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ η / 6)
          have hsimp : (η / 6) * (6 / η) = 1 := by field_simp [ne_of_gt hη]
          linarith
        linarith
      have hε_le : ε ≤ η / 6 := min_le_right _ _
      have hdiv : R - 1 / (n : ℝ) ≤ g_p p ((1 + ε) / 2) + 2 * ε := by
        have hmul : (n : ℝ) * R - 1 ≤ (n : ℝ) * (g_p p ((1 + ε) / 2) + 2 * ε) := by
          have hstep := mul_le_mul_of_nonneg_left hgp_mon (le_of_lt hn_real); linarith
        have := (div_le_div_iff_of_pos_right hn_real).mpr hmul
        have hl : ((n : ℝ) * R - 1) / (n : ℝ) = R - 1 / (n : ℝ) := by field_simp [ne_of_gt hn_real]
        have hr : (n : ℝ) * (g_p p ((1 + ε) / 2) + 2 * ε) / (n : ℝ) = g_p p ((1 + ε) / 2) + 2 * ε := by
          field_simp [ne_of_gt hn_real]
        linarith
      linarith
    exact hle
  refine le_trans (csSup_le_csSup hbdd ⟨0, isAchievablePosLabelRate_zero p hp0' hp1'⟩ ?_) hweak
  intro R hR
  exact hR.isAchievableWeakPosLabelRate

/-! ### Part 5: Proposition 1 (Structural Position-Label Class Membership) -/

/-- **Proposition 1 (`prop:class-membership`, Structural Criterion)**:
    Any passive OT protocol with disjoint, choice-independent public coordinate maps
    `A₀, A₁ : PiT → Finset (Fin n)` such that in each world `b`, the unchosen key `S_{1-b}`
    is a deterministic function of `(X_{A_{1-b}(Π)}, V_B)` is a `0`-position-label protocol.
    This covers the BSEC-emulation, Oggier–Zémor, Suda–Watanabe–Yamaguchi, Suda–Watanabe,
    and alternating-reserve (Theorem 1) protocols. -/
theorem zero_position_label_of_disjoint_key_recovery {n ℓ : ℕ} (P : PassiveOTProtocol n ℓ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A0 A1 : (Fin P.numSteps → P.MsgT) → Finset (Fin n))
    (hdisj : ∀ π, Disjoint (A0 π) (A1 π))
    (hrec : ∀ b : Bool,
      ∃ f : (Fin n → Option Bool) →
            (Bool × P.RB × (Fin n → Bool) × (Fin P.numSteps → P.MsgT)) → (Fin ℓ → Bool),
        ∀ w : WorldSpace P,
          (if b then w.1 else w.2.1) =
            f (maskVec ((if b then A0 else A1) (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))
                (P.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))
              (P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2)) :
    P.IsPositionLabel p hp0 hp1 0 := by
  refine ⟨A0, A1, hdisj, fun b => ?_⟩
  obtain ⟨f, hf⟩ := hrec b
  let Q := (P.worldDist p hp0 hp1).map fun w =>
    (if b then w.1 else w.2.1,
     (maskVec ((if b then A0 else A1) (P.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))
        (P.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2),
      P.VBof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2))
  -- Since the first coordinate is a deterministic function of the second, H(Q) = H(Q.snd)
  have hQ_eq : Q = Q.snd.map (fun u => (f u.1 u.2, u)) := by
    dsimp only [Q]
    rw [probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]
    exact probDist_map_congr (fun w => by simp [Function.comp_apply, ← hf w]) _
  have hle : shannonEntropy Q ≤ shannonEntropy Q.snd := by
    conv_lhs => rw [hQ_eq]
    exact shannonEntropy_map_le _ _
  change shannonEntropy Q - shannonEntropy Q.snd ≤ 0
  linarith

end PassiveOTProtocol
end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
