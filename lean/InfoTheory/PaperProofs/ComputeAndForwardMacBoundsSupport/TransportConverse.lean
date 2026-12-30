import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.DeficitLemma
import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.Lemmas1And2
import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.TableCert

/-!
# Theorem 3 (All-SNR Transport + EPI Converse) and Proposition 2 (Wideband-Slope Reduction)

Proves genuinely from `ShannonEPI`, `GaussianT2`, `KantorovichDuality`, `Lemmas1And2`,
`DeficitLemma`, `TransportAsymp`, and `TableCert`:
- `theorem_3a_transport`: **Theorem 3(a)** — `δ ≥ γ(P, t, σ²)` and `C_comp(P) ≤ (C(P) - γ)/ln 2`.
- `theorem_3b_strict_all_snr`: **Theorem 3(b)** — `C_comp(P) < ½ log₂(1 + P)` for every `P > 0`.
- `theorem_3c_low_snr`: **Theorem 3(c)** — cubic `(1/8) P³ + O(P⁴)` separation and low-SNR
  `[1/4, 1/2]` bracket (eq. (20)) with `SeparateDecoding`.
- `theorem_3d_P1_closed`: **Theorem 3(d)** — closed-form `P = 1` bound `< 0.485607` bits.
- `proposition_2_two_input`: **Proposition 2** — two-input functional (eq. (21)) and conditional
  `P²` wideband-slope separation from eq. (22).
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics
open scoped Topology
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-! ### Helper: `Cap P = CapR P` -/

lemma Cap_eq_CapR (x : ℝ) : Cap x = CapR x := rfl

/-! ### Theorem 3(a): Finite-Blocklength and Capacity All-SNR Converse -/

/-- The capacity bound is strictly positive throughout the admissible region,
including when the numerator of the deficit bound is nonpositive. -/
lemma gamma_lt_cap {P t s2 : ℝ} (hadm : TransportAdm P t s2) :
    gammaFunc P t s2 < CapR P := by
  have hf := deficit_step1_feasibility hadm
  obtain ⟨hP, ht, _, hs, _, ha⟩ := hadm
  have hs' : 0 < s2 := by linarith
  have harg : (1 + t) ^ 2 * P / (s2 + (1 - t) ^ 2 * P) < P := by
    rw [div_lt_iff₀ (by positivity), mul_comm P]
    exact mul_lt_mul_of_pos_right ha hP
  have hcap : CapR ((1 + t) ^ 2 * P / (s2 + (1 - t) ^ 2 * P)) < CapR P := by
    unfold CapR
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity)
      (by linarith)) (by norm_num)
  have hL : LFunc P t s2 < CapR P := by
    unfold LFunc
    have hc : 0 < CapR (P / (1 + P)) := Cap_pos (by positivity)
    linarith [show 0 ≤ P * t ^ 2 / s2 by positivity]
  have hd : 1 < 1 + alphaParam P t +
      ((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t) := by
    linarith [hf.alpha_pos, hf.ratio_gt_one]
  unfold gammaFunc
  rw [div_lt_iff₀ (zero_lt_one.trans hd)]
  exact hL.trans (lt_mul_of_one_lt_right (Cap_pos hP) hd)

theorem theorem_3a_transport (hEPI : ShannonEPI) (hT2 : GaussianT2) (hK : KantorovichDuality)
    {P t s2 : ℝ} (hadm : TransportAdm P t s2) :
    (∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
      0 < n → c.PowerLE P → gammaFunc P t s2 ≤ c.deficit P) ∧
    (CcompGroup P ≤ (CapR P - gammaFunc P t s2) / Real.log 2 ∧
      Ccomp P ≤ (CapR P - gammaFunc P t s2) / Real.log 2) := by
  have hfeas := deficit_step1_feasibility hadm
  have ⟨hP, ht0, ht1, hs1, hs_ub, ha2_lt⟩ := hadm
  set a := 1 + t
  set b := 1 - t
  set B := 1 + P
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hs2_pos : 0 < s2 := by linarith
  have hdef : ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
      0 < n → c.PowerLE P → gammaFunc P t s2 ≤ c.deficit P := by
    intro n G _ _ c hn hp
    -- WLOG center c
    have hdef_eq : c.deficit P = c.center.deficit P := by
      unfold MACCode.deficit; rw [c.center_RMI]
    rw [hdef_eq]
    set c' := c.center
    have hp' : c'.PowerLE P := c.center_powerLE hp
    have hc' : c'.IsCentered := c.center_isCentered hp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    haveI := c'.isProb_X₁Law
    haveI := c'.isProb_X₂Law
    haveI := isProb_scaleM c'.X₁Law b
    haveI := isProb_scaleM c'.X₂Law b
    haveI := c'.isProb_linLaw 1 1
    -- Lemma 1: δ₁ ≤ δ, δ₂ ≤ δ
    have h1 := c'.lemma_1_cutset hn hP hp'
    set δ₁ := (gaussEnt n B - diffEnt c'.X₁Law 1) / (n : ℝ)
    set δ₂ := (gaussEnt n B - diffEnt c'.X₂Law 1) / (n : ℝ)
    have hδ₁ : δ₁ ≤ c'.deficit P := h1.2.2.1.2.2
    have hδ₂ : δ₂ ≤ c'.deficit P := h1.2.2.2.2.2
    -- Lemma 3 on (X₁, X₂) and on (X₂, X₁)
    have h3p := lemma_3_deficit hEPI hT2 hK hn hadm c'.X₁Law c'.X₂Law hp'.hm₁ hp'.hm₂ hp'.p₁ hp'.p₂ hc'.1 hc'.2
    have h3m := lemma_3_deficit hEPI hT2 hK hn hadm c'.X₂Law c'.X₁Law hp'.hm₂ hp'.hm₁ hp'.p₂ hp'.p₁ hc'.2 hc'.1
    have hcomm : convM (scaleM a c'.X₂Law) (scaleM b c'.X₁Law) = c'.linLaw b a := by
      unfold MACCode.linLaw convM
      haveI := isProb_scaleM c'.X₂Law a; haveI := isProb_scaleM c'.X₁Law b
      have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
      rw [← Measure.prod_swap (μ := scaleM b c'.X₁Law) (ν := scaleM a c'.X₂Law),
        Measure.map_map hadd measurable_swap]
      congr 1; funext p; exact add_comm p.2 p.1
    dsimp only at h3p h3m
    rw [hcomm] at h3m
    have h3p_c : (gaussEnt n (VSigma P t s2) - diffEnt (c'.linLaw a b) s2) / (n : ℝ) ≤
        alphaParam P t * δ₁ + ((a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) * δ₂ := h3p
    have h3m_c : (gaussEnt n (VSigma P t s2) - diffEnt (c'.linLaw b a) s2) / (n : ℝ) ≤
        alphaParam P t * δ₂ + ((a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) * δ₁ := h3m
    -- Gaussian maximum entropy bounds on b Xᵢ + √s2 Z and Y = X₁ + X₂ + Z
    have hmax_b2 : diffEnt (scaleM b c'.X₂Law) s2 ≤ gaussEnt n (s2 + b ^ 2 * P) := by
      apply diffEnt_le_gaussEnt _ (by positivity) hs2_pos (hasFinSecMom_scaleM _ b hp'.hm₂)
      rw [secMom_smLaw _ hs2_pos (hasFinSecMom_scaleM _ b hp'.hm₂), secMom_scaleM]
      nlinarith [hp'.p₂, sq_nonneg b]
    have hmax_b1 : diffEnt (scaleM b c'.X₁Law) s2 ≤ gaussEnt n (s2 + b ^ 2 * P) := by
      apply diffEnt_le_gaussEnt _ (by positivity) hs2_pos (hasFinSecMom_scaleM _ b hp'.hm₁)
      rw [secMom_smLaw _ hs2_pos (hasFinSecMom_scaleM _ b hp'.hm₁), secMom_scaleM]
      nlinarith [hp'.p₁, sq_nonneg b]
    have hmax_Y : diffEnt (c'.linLaw 1 1) 1 ≤ gaussEnt n (1 + 2 * P) := by
      apply diffEnt_le_gaussEnt _ (by positivity) one_pos (c'.hasFinSecMom_linLaw hp' 1 1)
      rw [secMom_smLaw _ one_pos (c'.hasFinSecMom_linLaw hp' 1 1),
        c'.secMom_linLaw_centered hp' hc' 1 1]
      linarith [hp'.p₁, hp'.p₂]
    have hexp_le : c'.expDiffSq ≤ 2 * (n : ℝ) * P := by
      rw [c'.expDiffSq_centered hp' hc']; linarith [hp'.p₁, hp'.p₂]
    -- Insert into Lemma 2
    have ⟨h7, h8, h9⟩ := c'.lemma_2_midpoint hn hp' hc' ht0.le ht1.le hs1
    -- Combine: (1/n) * (gaussEnt n Vσ - gaussEnt n (s2 + b²P)) - (α + ratio) δ ≤
    --          (1/n) * (gaussEnt n (1+2P) - gaussEnt n 1) - R_MI + P t² / s2
    set Vσ := VSigma P t s2
    have hVσ_pos : 0 < Vσ := by dsimp only [Vσ, VSigma]; positivity
    have hcap_lhs : (gaussEnt n Vσ - gaussEnt n (s2 + b ^ 2 * P)) / (n : ℝ) =
        CapR (a ^ 2 * P / (s2 + b ^ 2 * P)) := by
      rw [← sub_sub_sub_cancel_right (gaussEnt n Vσ) (gaussEnt n (s2 + b ^ 2 * P)) (gaussEnt n 1),
        gaussEnt_sub_gaussEnt_one n hVσ_pos, gaussEnt_sub_gaussEnt_one n (by positivity),
        ← mul_sub, ← Real.log_div hVσ_pos.ne' (by positivity)]
      unfold CapR
      have harg : Vσ / (s2 + b ^ 2 * P) = 1 + a ^ 2 * P / (s2 + b ^ 2 * P) := by
        dsimp only [Vσ, VSigma, a, b]; field_simp [(by positivity : s2 + (1 - t) ^ 2 * P ≠ 0)]; ring
      rw [harg]; field_simp [hn_pos.ne']
    have hcap_rhs : (gaussEnt n (1 + 2 * P) - gaussEnt n 1) / (n : ℝ) - c'.RMI =
        CapR (P / (1 + P)) + c'.deficit P := by
      rw [gaussEnt_sub_gaussEnt_one n (by positivity)]
      unfold MACCode.deficit Cap CapR
      have h1 : (n : ℝ) / 2 * Real.log (1 + 2 * P) / (n : ℝ) = (1 / 2) * Real.log (1 + 2 * P) := by
        field_simp [hn_pos.ne']
      rw [h1]
      have hlog : Real.log (1 + 2 * P) - Real.log (1 + P) = Real.log (1 + P / (1 + P)) := by
        rw [← Real.log_div (by positivity) hB_pos.ne']
        congr 1; field_simp [hB_pos.ne']; ring
      linarith
    have hpen : t ^ 2 / (2 * s2) * c'.expDiffSq / (n : ℝ) ≤ P * t ^ 2 / s2 := by
      have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ t ^ 2 / (2 * s2))
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
      have h3 : t ^ 2 / (2 * s2) * (2 * (n : ℝ) * P) / (n : ℝ) = P * t ^ 2 / s2 := by
        field_simp [hn_pos.ne', hs2_pos.ne']
      linarith
    -- Arm lower bounds averaged:
    have harm_avg : CapR (a ^ 2 * P / (s2 + b ^ 2 * P)) -
        (alphaParam P t + (a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) * c'.deficit P ≤
        ((c'.condDiffEntLin a b s2 + c'.condDiffEntLin b a s2) / 2 - gaussEnt n s2) / (n : ℝ) := by
      have hα_nn : 0 ≤ alphaParam P t := hfeas.alpha_pos.le
      have hrat_nn : 0 ≤ (a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t) := by
        linarith [hfeas.ratio_gt_one]
      have h3p' : (gaussEnt n Vσ - diffEnt (c'.linLaw a b) s2) / (n : ℝ) ≤
          (alphaParam P t + (a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) * c'.deficit P := by
        have := mul_le_mul_of_nonneg_left hδ₁ hα_nn
        have := mul_le_mul_of_nonneg_left hδ₂ hrat_nn
        linarith [h3p_c]
      have h3m' : (gaussEnt n Vσ - diffEnt (c'.linLaw b a) s2) / (n : ℝ) ≤
          (alphaParam P t + (a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) * c'.deficit P := by
        have := mul_le_mul_of_nonneg_left hδ₂ hα_nn
        have := mul_le_mul_of_nonneg_left hδ₁ hrat_nn
        linarith [h3m_c]
      rw [← hcap_lhs]
      have hd8 := div_le_div_of_nonneg_right h8 hn_pos.le
      have hd9 := div_le_div_of_nonneg_right h9 hn_pos.le
      have hmb1 := div_le_div_of_nonneg_right hmax_b1 hn_pos.le
      have hmb2 := div_le_div_of_nonneg_right hmax_b2 hn_pos.le
      rw [sub_div] at h3p' h3m' ⊢
      rw [sub_div, sub_div] at hd8 hd9
      have hdiv_lin : ((c'.condDiffEntLin a b s2 + c'.condDiffEntLin b a s2) / 2 - gaussEnt n s2) / (n : ℝ) =
          (c'.condDiffEntLin a b s2 / (n : ℝ) + c'.condDiffEntLin b a s2 / (n : ℝ)) / 2 - gaussEnt n s2 / (n : ℝ) := by ring
      dsimp only [a, b] at *
      linarith
    have hupper : ((c'.condDiffEntLin a b s2 + c'.condDiffEntLin b a s2) / 2 - gaussEnt n s2) / (n : ℝ) ≤
        CapR (P / (1 + P)) + c'.deficit P + P * t ^ 2 / s2 := by
      have hd7 := div_le_div_of_nonneg_right h7 hn_pos.le
      have hmY := div_le_div_of_nonneg_right hmax_Y hn_pos.le
      have hrew1 : (diffEnt (c'.linLaw 1 1) 1 - gaussEnt n 1 - (n : ℝ) * c'.RMI + t ^ 2 / (2 * s2) * c'.expDiffSq) / (n : ℝ) =
          diffEnt (c'.linLaw 1 1) 1 / (n : ℝ) - gaussEnt n 1 / (n : ℝ) - c'.RMI + t ^ 2 / (2 * s2) * c'.expDiffSq / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [sub_div] at hcap_rhs
      linarith
    have hdenom_pos : 0 < 1 + alphaParam P t + (a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t) := by
      linarith [hfeas.alpha_pos, hfeas.ratio_gt_one]
    unfold gammaFunc LFunc
    rw [div_le_iff₀ hdenom_pos]
    linarith
  refine ⟨hdef, ?_⟩
  exact CcompGroup_le_of_RMI_le (sub_nonneg.mpr (gamma_lt_cap hadm).le) fun n G _ _ c hn _ hp => by
    have h := hdef n G c hn hp
    unfold MACCode.deficit at h
    rw [Cap_eq_CapR] at h
    linarith

/-! ### Theorem 3(b)–(d): All-SNR Strictness, Low-SNR Cubic Separation, and `P = 1` Bound -/

/-- **Theorem 3 (`thm:transport`)**:
(a) All-SNR bound `δ ≥ γ(P, t, σ²)` and `C_comp(P) ≤ (C(P) - γ(P, t, σ²)) / ln 2`.
(b) Explicit witness `σ² = 1`, `t = min(P/(2P+4), 1/(2P+3))` proves `C_comp(P) < ½ log₂(1 + P)`
    for every `P > 0`.
(c) Witness `σ² = 1`, `t_max(P)` proves `C(P) - C_comp(P) ln 2 ≥ γ(P, t_max(P), 1) = (1/8) P³ + O(P⁴)`
    as `P → 0⁺`, and with `SeparateDecoding`, `C_comp(P) ln 2 / C(P) → 1` and the `[1/4, 1/2]`
    quadratic bracket (eq. (20)).
(d) At `P = 1`, `(t, σ²) = (1/6, 1)` gives `C_comp(1) ≤ ½ - (9/(58 ln 2))(½ ln(220/183) - 1/36) < 0.485607`. -/
theorem theorem_3_transport (hEPI : ShannonEPI) (hT2 : GaussianT2) (hK : KantorovichDuality) :
    -- (a)
    (∀ P t s2 : ℝ, TransportAdm P t s2 →
      (∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
        0 < n → c.PowerLE P → gammaFunc P t s2 ≤ c.deficit P) ∧
      (CcompGroup P ≤ (CapR P - gammaFunc P t s2) / Real.log 2 ∧
        Ccomp P ≤ (CapR P - gammaFunc P t s2) / Real.log 2)) ∧
    -- (b)
    (∀ P : ℝ, 0 < P →
      let t := min (P / (2 * P + 4)) (1 / (2 * P + 3))
      uParam P t = 0 ∧ P * t / (2 * (1 + P)) ≤ LFunc P t 1 ∧ 0 < P * t / (2 * (1 + P)) ∧
        Ccomp P < (1 / 2 : ℝ) * Real.logb 2 (1 + P)) ∧
    -- (c)
    (∀ P : ℝ, 0 < P → gammaFunc P (tMax P) 1 ≤ CapR P - Ccomp P * Real.log 2) ∧
    ((fun P : ℝ => gammaFunc P (tMax P) 1 - (1 / 8 : ℝ) * P ^ 3) =O[𝓝[>] (0 : ℝ)]
      (fun P : ℝ => P ^ 4)) ∧
    (SeparateDecoding →
      Tendsto (fun P : ℝ => Ccomp P * Real.log 2 / CapR P) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ᶠ P in 𝓝[>] (0 : ℝ),
        (1 / 4 : ℝ) - P ≤ ((1 / 2 : ℝ) * P - Ccomp P * Real.log 2) / P ^ 2 ∧
        ((1 / 2 : ℝ) * P - Ccomp P * Real.log 2) / P ^ 2 ≤ (1 / 2 : ℝ) + P)) ∧
    -- (d)
    (Ccomp 1 ≤ (1 / 2 : ℝ) - (9 / (58 * Real.log 2)) * ((1 / 2 : ℝ) * Real.log (220 / 183) - 1 / 36) ∧
      Ccomp 1 < (485607 / 1000000 : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun P t s2 hadm => theorem_3a_transport hEPI hT2 hK hadm, ?_, ?_,
    transport_low_snr_cubic, ?_, ?_⟩
  · -- (b)
    intro P hP
    have ⟨hadm, hu0, hLge, hLpos, hgam_pos⟩ := transport_strict_all_snr hP
    set t := min (P / (2 * P + 4)) (1 / (2 * P + 3))
    refine ⟨hu0, hLge, hLpos, ?_⟩
    have h3a := theorem_3a_transport hEPI hT2 hK hadm
    have hcap_eq : CapR P / Real.log 2 = (1 / 2 : ℝ) * Real.logb 2 (1 + P) := by
      unfold CapR; rw [Real.logb]; ring
    rw [← hcap_eq]
    exact lt_of_le_of_lt h3a.2.2 (div_lt_div_of_pos_right (by linarith) hlog2)
  · -- (c) lower bound on deficit
    intro P hP
    have ⟨hadm, _, _⟩ := tMax_adm hP
    have h3a := theorem_3a_transport hEPI hT2 hK hadm
    have := (le_div_iff₀ hlog2).mp h3a.2.2
    linarith
  · -- (c) low-SNR ratio → 1 and [1/4, 1/2] bracket with SeparateDecoding
    intro hSD
    have hupper_cap : ∀ P : ℝ, 0 < P → Ccomp P * Real.log 2 ≤ CapR P := fun P hP => by
      have hcut := CcompGroup_le_of_RMI_le (Cap_nonneg hP.le) fun n G _ _ c hn _ hp => by
        have h1 := c.lemma_1_cutset hn hP hp
        have hkl := h1.2.2.1.1
        have hle := h1.2.2.1.2.2
        have hd1 := h1.1.1; have hΔ1 := h1.1.2.2.1
        have hδ_nn : 0 ≤ c.deficit P := by
          have : 0 ≤ (P - secMom c.X₁Law / (n : ℝ)) / (2 * (1 + P)) := div_nonneg hΔ1 (by linarith)
          linarith
        unfold MACCode.deficit at hδ_nn; linarith
      exact (le_div_iff₀ hlog2).mp hcut.2
    have hlower_sd : ∀ P : ℝ, 0 < P → (1 / 4 : ℝ) * Real.log (1 + 2 * P) ≤ Ccomp P * Real.log 2 :=
      fun P hP => by
        have h := hSD P hP
        have hmul := mul_le_mul_of_nonneg_right h hlog2.le
        rw [mul_assoc, Real.logb, div_mul_cancel₀ _ hlog2.ne'] at hmul
        exact hmul
    constructor
    · -- Squeeze Ccomp P * ln 2 / CapR P between (1/4 ln(1+2P)) / (1/2 ln(1+P)) and 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun P : ℝ => (1 / 4 : ℝ) * Real.log (1 + 2 * P) / CapR P)
        (h := fun _ : ℝ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · -- (1/4 ln(1+2P)) / (1/2 ln(1+P)) → 1 as P → 0⁺
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (div_pos hε (by norm_num : (0 : ℝ) < 4)))] with P hP
        rcases hP with ⟨hP0, hP_lt⟩
        have hP4 : P < 1 / 4 := lt_of_lt_of_le hP_lt (min_le_left _ _)
        have hPε : P < ε / 4 := lt_of_lt_of_le hP_lt (min_le_right _ _)
        have ⟨hl1, hu1⟩ := log_one_add_cubic_bounds hP0.le
        have ⟨hl2, hu2⟩ := log_one_add_cubic_bounds (by positivity : 0 ≤ 2 * P)
        have hcap_pos : 0 < CapR P := Cap_pos hP0
        rw [Real.dist_eq, abs_lt]
        unfold CapR at hcap_pos ⊢
        have hden_ge : P / 4 ≤ (1 / 2) * Real.log (1 + P) := by nlinarith
        have hnum_le : (1 / 4) * Real.log (1 + 2 * P) ≤ (1 / 2) * Real.log (1 + P) := by
          have : 1 + 2 * P ≤ (1 + P) ^ 2 := by nlinarith [sq_nonneg P]
          have hlog := Real.log_le_log (by positivity) this
          rw [Real.log_pow] at hlog; norm_num at hlog; linarith
        constructor
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ hcap_pos]
          -- (1 - ε) * (1/2 log(1+P)) < 1/4 log(1+2P)
          have h1 : (1 / 2) * Real.log (1 + P) - (1 / 4) * Real.log (1 + 2 * P) ≤ P ^ 2 := by
            nlinarith [sq_nonneg P]
          nlinarith [sq_nonneg P]
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ hcap_pos]
          nlinarith [mul_pos hε hcap_pos]
      · filter_upwards [self_mem_nhdsWithin] with P hP
        exact div_le_div_of_nonneg_right (hlower_sd P hP) (Cap_pos hP).le
      · filter_upwards [self_mem_nhdsWithin] with P hP
        exact (div_le_one (Cap_pos hP)).mpr (hupper_cap P hP)
    · -- Bracket: 1/4 - P ≤ (P/2 - Ccomp P ln 2) / P² ≤ 1/2 + P for small P > 0
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with P hP
      rcases hP with ⟨hP0, hP4⟩
      have hP2 : 0 < P ^ 2 := sq_pos_of_pos hP0
      have ⟨hl1, hu1⟩ := log_one_add_cubic_bounds hP0.le
      have ⟨hl2, hu2⟩ := log_one_add_cubic_bounds (by positivity : 0 ≤ 2 * P)
      have hup := hupper_cap P hP0
      have hlo := hlower_sd P hP0
      unfold CapR at hup
      constructor
      · rw [le_div_iff₀ hP2]; nlinarith [sq_nonneg P]
      · rw [div_le_iff₀ hP2]; nlinarith [sq_nonneg P]
  · -- (d) P = 1 closed-form bound
    have ⟨hadm, hgam⟩ := transport_P1_closed_eq
    have h3a := theorem_3a_transport hEPI hT2 hK hadm
    have hlt := transport_P1_closed_lt_bits
    have hle := h3a.2.2
    have hrew : (CapR 1 - gammaFunc 1 (1 / 6) 1) / Real.log 2 =
        (1 / 2 : ℝ) - (9 / (58 * Real.log 2)) * ((1 / 2 : ℝ) * Real.log (220 / 183) - 1 / 36) := by
      rw [hgam, CapR, show (1 : ℝ) + 1 = 2 by norm_num]
      field_simp [hlog2.ne']
    rw [hrew] at hle
    exact ⟨hle, lt_of_le_of_lt (hrew ▸ hle) hlt⟩

/-! ### Proposition 2 (Full Statement): Two-Input Reduction & Conditional Wideband-Slope Criterion -/

/-- **Proposition 2 (`prop:two-input`)**:
1. Pure two-input functional bound (eq. (21)): for every centered length-`n` code (`n > 0`),
   `t ∈ [0, 1]`, `s2 ≥ 1`, `R_MI ≤ min((I(X₁; T₁) + I(X₂; T₂))/(2n), Φ(X₁, X₂; t, σ)/n)`.
2. Conditional wideband-slope criterion (eq. (22)): if there exist `c ∈ (0, 1/2)`, `K ≥ 0`, and
   `P₀ > 0` such that eq. (22) holds at `t = c P`, `σ = 1` for all `P ∈ (0, P₀)` and all
   independent zero-mean `(X₁, X₂)` with `(1/n) E[‖Xᵢ‖²] ≤ P`, then as `P → 0⁺`,
   `∃ C, ∀ᶠ P in 𝓝[>] 0, CapR P - Ccomp P * Real.log 2 ≥ (c / (1 + 2 * K)) * P² - C * P³`. -/
theorem proposition_2_two_input :
    -- Part 1: eq. (21)
    (∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n) (P t s2 : ℝ),
      0 < n → 0 < P → c.PowerLE P → c.IsCentered → 0 ≤ t → t ≤ 1 → 1 ≤ s2 →
      c.RMI ≤ min
        (((diffEnt c.X₁Law 1 - gaussEnt n 1) + (diffEnt c.X₂Law 1 - gaussEnt n 1)) / (2 * (n : ℝ)))
        (c.twoInputFunctional t s2 / (n : ℝ))) ∧
    -- Part 2: conditional P² separation from eq. (22)
    (∀ (c K P₀ : ℝ), 0 < c → c < 1 / 2 → 0 < P₀ →
      (∀ (n : ℕ) (P : ℝ), 0 < n → 0 < P → P < P₀ →
        ∀ (μ₁ μ₂ : Measure (V n)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
          HasFinSecMom μ₁ → HasFinSecMom μ₂ → secMom μ₁ ≤ n * P → secMom μ₂ ≤ n * P →
          meanVec μ₁ = 0 → meanVec μ₂ = 0 →
          let a := 1 + c * P
          let b := 1 - c * P
          let V := 1 + (a ^ 2 + b ^ 2) * P
          (gaussEnt n V - diffEnt (convM (scaleM a μ₁) (scaleM b μ₂)) 1) / (n : ℝ) ≤
            K * ((gaussEnt n (1 + P) - diffEnt μ₁ 1) / (n : ℝ) +
              (gaussEnt n (1 + P) - diffEnt μ₂ 1) / (n : ℝ))) →
      ∃ C : ℝ, ∀ᶠ P in 𝓝[>] (0 : ℝ),
        (c / (1 + 2 * K)) * P ^ 2 - C * P ^ 3 ≤ CapR P - Ccomp P * Real.log 2) := by
  refine ⟨fun n G _ _ code P t s2 hn hP hp hc ht0 ht1 hs2 =>
    code.proposition_2_part1 hn hP hp hc ht0 ht1 hs2, ?_⟩
  intro c K P₀ hc0 hc1 hP₀ hcond
  -- The printed criterion allows any finite K. Test it on the two zero inputs.
  have hK : 0 ≤ K := by
    let p := P₀ / 2
    have hp : 0 < p := half_pos hP₀
    let μ := Measure.dirac (0 : V 1)
    have hm : HasFinSecMom μ := hasFinSecMom_dirac _
    have hpow : secMom μ ≤ (↑(1 : ℕ) : ℝ) * p := by
      unfold μ
      rw [secMom_dirac, nsq_zero]
      positivity
    have hmean : meanVec μ = 0 := by
      funext i
      simp [meanVec, μ]
    have hscale (a : ℝ) : scaleM a μ = μ := by
      unfold scaleM μ
      rw [Measure.map_dirac' (by fun_prop : Measurable fun x : V 1 => a • x)]
      simp
    have hconv : convM μ μ = μ := by
      unfold convM μ
      rw [Measure.dirac_prod_dirac, Measure.map_dirac'
        (by fun_prop : Measurable fun x : V 1 × V 1 => x.1 + x.2)]
      simp
    have h := hcond 1 p one_pos hp (half_lt_self hP₀) μ μ hm hm hpow hpow hmean hmean
    dsimp only at h
    rw [hscale, hscale, hconv] at h
    unfold μ at h
    have hpos : 0 < ((1 + c * p) ^ 2 + (1 - c * p) ^ 2) * p := by positivity
    rw [diffEnt_dirac 0 one_pos, gaussEnt_B_sub_one 1 hpos, gaussEnt_B_sub_one 1 hp,
      Nat.cast_one, one_mul, one_mul, div_one, div_one] at h
    exact nonneg_of_mul_nonneg_left ((Cap_pos hpos).le.trans h) (add_pos (Cap_pos hp) (Cap_pos hp))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h12K : 0 < 1 + 2 * K := by linarith
  -- From prop2_low_snr_L: |LFunc P (c*P) 1 - c * P²| ≤ M * P³ near 0⁺
  obtain ⟨M, hM⟩ := (Asymptotics.isBigO_iff.mp (prop2_low_snr_L hc0 hc1))
  refine ⟨M / (1 + 2 * K), ?_⟩
  filter_upwards [hM, Ioo_mem_nhdsGT (lt_min hP₀ (by norm_num : (0 : ℝ) < 1))] with P hMP hP
  rcases hP with ⟨hP0, hP_lt⟩
  have hP_lt_P0 : P < P₀ := lt_of_lt_of_le hP_lt (min_le_left _ _)
  have hP_lt1 : P < 1 := lt_of_lt_of_le hP_lt (min_le_right _ _)
  have ht0 : 0 ≤ c * P := by positivity
  have ht1 : c * P ≤ 1 := by nlinarith
  -- For every length-n code, (1 + 2K) * δ ≥ LFunc P (c * P) 1
  have hdef : ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (code : MACCode G n),
      0 < n → code.PowerLE P → LFunc P (c * P) 1 / (1 + 2 * K) ≤ code.deficit P := by
    intro n G _ _ code hn hp
    have hdef_eq : code.deficit P = code.center.deficit P := by
      unfold MACCode.deficit; rw [code.center_RMI]
    rw [hdef_eq]
    set c' := code.center
    have hp' := code.center_powerLE hp
    have hc' := code.center_isCentered hp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    haveI := c'.isProb_X₁Law
    haveI := c'.isProb_X₂Law
    haveI := isProb_scaleM c'.X₁Law (1 - c * P)
    haveI := isProb_scaleM c'.X₂Law (1 - c * P)
    haveI := c'.isProb_linLaw 1 1
    set a := 1 + c * P
    set b := 1 - c * P
    set Vp := 1 + (a ^ 2 + b ^ 2) * P
    have hV_pos : 0 < Vp := by dsimp only [Vp]; positivity
    have h1 := c'.lemma_1_cutset hn hP0 hp'
    have hδ₁ := h1.2.2.1.2.2
    have hδ₂ := h1.2.2.2.2.2
    have hcp := hcond n P hn hP0 hP_lt_P0 c'.X₁Law c'.X₂Law hp'.hm₁ hp'.hm₂ hp'.p₁ hp'.p₂ hc'.1 hc'.2
    have hcm := hcond n P hn hP0 hP_lt_P0 c'.X₂Law c'.X₁Law hp'.hm₂ hp'.hm₁ hp'.p₂ hp'.p₁ hc'.2 hc'.1
    have hcomm : convM (scaleM a c'.X₂Law) (scaleM b c'.X₁Law) = c'.linLaw b a := by
      unfold MACCode.linLaw convM
      haveI := isProb_scaleM c'.X₂Law a; haveI := isProb_scaleM c'.X₁Law b
      have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
      rw [← Measure.prod_swap (μ := scaleM b c'.X₁Law) (ν := scaleM a c'.X₂Law),
        Measure.map_map hadd measurable_swap]
      congr 1; funext p; exact add_comm p.2 p.1
    dsimp only at hcp hcm
    rw [hcomm] at hcm
    have hcp_c : (gaussEnt n Vp - diffEnt (c'.linLaw a b) 1) / (n : ℝ) ≤
        K * ((gaussEnt n (1 + P) - diffEnt c'.X₁Law 1) / (n : ℝ) +
          (gaussEnt n (1 + P) - diffEnt c'.X₂Law 1) / (n : ℝ)) := hcp
    have hcm_c : (gaussEnt n Vp - diffEnt (c'.linLaw b a) 1) / (n : ℝ) ≤
        K * ((gaussEnt n (1 + P) - diffEnt c'.X₂Law 1) / (n : ℝ) +
          (gaussEnt n (1 + P) - diffEnt c'.X₁Law 1) / (n : ℝ)) := hcm
    have hmax_b2 : diffEnt (scaleM b c'.X₂Law) 1 ≤ gaussEnt n (1 + b ^ 2 * P) := by
      apply diffEnt_le_gaussEnt _ (by positivity) one_pos (hasFinSecMom_scaleM _ b hp'.hm₂)
      rw [secMom_smLaw _ one_pos (hasFinSecMom_scaleM _ b hp'.hm₂), secMom_scaleM, mul_one]
      nlinarith [hp'.p₂, sq_nonneg b]
    have hmax_b1 : diffEnt (scaleM b c'.X₁Law) 1 ≤ gaussEnt n (1 + b ^ 2 * P) := by
      apply diffEnt_le_gaussEnt _ (by positivity) one_pos (hasFinSecMom_scaleM _ b hp'.hm₁)
      rw [secMom_smLaw _ one_pos (hasFinSecMom_scaleM _ b hp'.hm₁), secMom_scaleM, mul_one]
      nlinarith [hp'.p₁, sq_nonneg b]
    have hmax_Y : diffEnt (c'.linLaw 1 1) 1 ≤ gaussEnt n (1 + 2 * P) := by
      apply diffEnt_le_gaussEnt _ (by positivity) one_pos (c'.hasFinSecMom_linLaw hp' 1 1)
      rw [secMom_smLaw _ one_pos (c'.hasFinSecMom_linLaw hp' 1 1),
        c'.secMom_linLaw_centered hp' hc' 1 1]
      linarith [hp'.p₁, hp'.p₂]
    have hexp_le : c'.expDiffSq ≤ 2 * (n : ℝ) * P := by
      rw [c'.expDiffSq_centered hp' hc']; linarith [hp'.p₁, hp'.p₂]
    have h2 := c'.proposition_2_part1 hn hP0 hp' hc' ht0 ht1 le_rfl
    have hrmi_phi : c'.RMI ≤ c'.twoInputFunctional (c * P) 1 / (n : ℝ) :=
      h2.trans (min_le_right _ _)
    unfold MACCode.twoInputFunctional at hrmi_phi
    have hcap_lhs : (gaussEnt n Vp - gaussEnt n (1 + b ^ 2 * P)) / (n : ℝ) =
        CapR (a ^ 2 * P / (1 + b ^ 2 * P)) := by
      rw [← sub_sub_sub_cancel_right (gaussEnt n Vp) (gaussEnt n (1 + b ^ 2 * P)) (gaussEnt n 1),
        gaussEnt_sub_gaussEnt_one n hV_pos, gaussEnt_sub_gaussEnt_one n (by positivity),
        ← mul_sub, ← Real.log_div hV_pos.ne' (by positivity)]
      unfold CapR
      have harg : Vp / (1 + b ^ 2 * P) = 1 + a ^ 2 * P / (1 + b ^ 2 * P) := by
        dsimp only [Vp, a, b]; field_simp [(by positivity : 1 + (1 - c * P) ^ 2 * P ≠ 0)]; ring
      rw [harg]; field_simp [hn_pos.ne']
    have hcap_rhs : (gaussEnt n (1 + 2 * P) - gaussEnt n 1) / (n : ℝ) - c'.RMI =
        CapR (P / (1 + P)) + c'.deficit P := by
      rw [gaussEnt_sub_gaussEnt_one n (by positivity)]
      unfold MACCode.deficit Cap CapR
      have h1 : (n : ℝ) / 2 * Real.log (1 + 2 * P) / (n : ℝ) = (1 / 2) * Real.log (1 + 2 * P) := by
        field_simp [hn_pos.ne']
      rw [h1]
      have hlog : Real.log (1 + 2 * P) - Real.log (1 + P) = Real.log (1 + P / (1 + P)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [(by positivity : 1 + P ≠ 0)]; ring
      linarith
    have hpen : (c * P) ^ 2 / (2 * 1) * c'.expDiffSq / (n : ℝ) ≤ P * (c * P) ^ 2 / 1 := by
      have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (c * P) ^ 2 / (2 * 1))
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
      have h3 : (c * P) ^ 2 / (2 * 1) * (2 * (n : ℝ) * P) / (n : ℝ) = P * (c * P) ^ 2 / 1 := by
        field_simp [hn_pos.ne']
      linarith
    have h2K : K * ((gaussEnt n (1 + P) - diffEnt c'.X₁Law 1) / (n : ℝ) +
        (gaussEnt n (1 + P) - diffEnt c'.X₂Law 1) / (n : ℝ)) ≤ 2 * K * c'.deficit P := by
      nlinarith
    rw [div_le_iff₀ h12K]
    unfold LFunc
    have hmY := div_le_div_of_nonneg_right hmax_Y hn_pos.le
    have hmb1 := div_le_div_of_nonneg_right hmax_b1 hn_pos.le
    have hmb2 := div_le_div_of_nonneg_right hmax_b2 hn_pos.le
    have hphi_div : c'.RMI ≤ (diffEnt (c'.linLaw 1 1) 1 / (n : ℝ) - gaussEnt n 1 / (n : ℝ)) +
        (c * P) ^ 2 / (2 * 1) * c'.expDiffSq / (n : ℝ) -
        (1 / 2 : ℝ) * ((diffEnt (c'.linLaw a b) 1 / (n : ℝ) - diffEnt (scaleM b c'.X₂Law) 1 / (n : ℝ)) +
          (diffEnt (c'.linLaw b a) 1 / (n : ℝ) - diffEnt (scaleM b c'.X₁Law) 1 / (n : ℝ))) := by
      have hrew : ((diffEnt (c'.linLaw 1 1) 1 - gaussEnt n 1) + (c * P) ^ 2 / (2 * 1) * c'.expDiffSq -
          (1 / 2 : ℝ) * ((diffEnt (c'.linLaw a b) 1 - diffEnt (scaleM b c'.X₂Law) 1) +
            (diffEnt (c'.linLaw b a) 1 - diffEnt (scaleM b c'.X₁Law) 1))) / (n : ℝ) =
          (diffEnt (c'.linLaw 1 1) 1 / (n : ℝ) - gaussEnt n 1 / (n : ℝ)) +
          (c * P) ^ 2 / (2 * 1) * c'.expDiffSq / (n : ℝ) -
          (1 / 2 : ℝ) * ((diffEnt (c'.linLaw a b) 1 / (n : ℝ) - diffEnt (scaleM b c'.X₂Law) 1 / (n : ℝ)) +
            (diffEnt (c'.linLaw b a) 1 / (n : ℝ) - diffEnt (scaleM b c'.X₁Law) 1 / (n : ℝ))) := by ring
      linarith
    rw [sub_div] at hcap_lhs hcap_rhs hcp_c hcm_c
    have hcp_le : gaussEnt n Vp / (n : ℝ) - diffEnt (c'.linLaw a b) 1 / (n : ℝ) ≤ 2 * K * c'.deficit P := by
      linarith [hcp_c, h2K]
    have hcm_le : gaussEnt n Vp / (n : ℝ) - diffEnt (c'.linLaw b a) 1 / (n : ℝ) ≤ 2 * K * c'.deficit P := by
      linarith [hcm_c, h2K]
    linarith [hphi_div, hcap_lhs, hcap_rhs, hpen, hmY, hmb1, hmb2, hcp_le, hcm_le]
  -- Pass to Ccomp P
  have hcap_bound : LFunc P (c * P) 1 / (1 + 2 * K) ≤ CapR P - Ccomp P * Real.log 2 := by
    by_cases hnn : 0 ≤ CapR P - LFunc P (c * P) 1 / (1 + 2 * K)
    · have h := CcompGroup_le_of_RMI_le hnn fun n G _ _ code hn _ hp => by
        have hd := hdef n G code hn hp
        unfold MACCode.deficit at hd; rw [Cap_eq_CapR] at hd; linarith
      have := (le_div_iff₀ hlog2).mp h.2
      linarith
    · push_neg at hnn
      -- Zero code contradiction (same as Theorem 3(c)) or just note Ccomp P = 0:
      -- Wait: if CapR P - L/(1+2K) < 0, then for zero code, 0 ≤ c.deficit P = CapR P < L/(1+2K), contradicting hdef!
      exfalso
      let zeroC : MACCode Unit 1 :=
        { Ω₁ := Unit, Ω₂ := Unit, instM₁ := inferInstance, instM₂ := inferInstance,
          ν₁ := Measure.dirac (), ν₂ := Measure.dirac (),
          instP₁ := inferInstance, instP₂ := inferInstance,
          f₁ := fun _ _ => 0, f₂ := fun _ _ => 0, g := fun _ => (),
          mf₁ := fun _ => measurable_const, mf₂ := fun _ => measurable_const,
          mg := fun u => by cases u; simp }
      have hpow0 : zeroC.PowerLE P := by
        have hX1 : zeroC.X₁Law = Measure.dirac 0 := by
          unfold MACCode.X₁Law zeroC
          haveI := isProb_unifM Unit; rw [Measure.map_const]; simp
        have hX2 : zeroC.X₂Law = Measure.dirac 0 := by
          unfold MACCode.X₂Law zeroC
          haveI := isProb_unifM Unit; rw [Measure.map_const]; simp
        exact ⟨hX1 ▸ hasFinSecMom_dirac 0, hX2 ▸ hasFinSecMom_dirac 0,
          by rw [hX1, secMom_dirac, nsq_zero]; positivity,
          by rw [hX2, secMom_dirac, nsq_zero]; positivity⟩
      have hrmi0 : zeroC.RMI = 0 := by
        have h1 := zeroC.lemma_1_cutset one_pos hP0 hpow0
        have hX1 : zeroC.X₁Law = Measure.dirac 0 := by
          unfold MACCode.X₁Law zeroC
          haveI := isProb_unifM Unit; rw [Measure.map_const]; simp
        have hle0 : zeroC.RMI ≤ 0 := by
          have h := h1.2.2.1.2.1; have h' := h1.2.2.1.2.2
          rw [hX1, diffEnt_dirac 0 one_pos, sub_self, zero_div, sub_zero] at h
          rw [hX1, diffEnt_dirac 0 one_pos] at h'
          unfold MACCode.deficit at h'; linarith
        have hge0 : 0 ≤ zeroC.RMI := by
          haveI := zeroC.isProb_jointLaw
          unfold MACCode.RMI MACCode.MI_UY
          rw [Nat.cast_one, div_one, sub_nonneg]
          have htest := condEnt_le_of_test (μ := zeroC.jointLaw) (U := zeroC.U_rv) (O := zeroC.Y_rv)
            zeroC.measurable_U_rv zeroC.measurable_Y_rv
            (F := fun _ _ => (Fintype.card Unit : ℝ)⁻¹)
            (fun _ => measurable_const) (fun _ _ => by positivity) (fun _ => by simp)
            (ae_of_all _ fun _ => by positivity) (integrable_const _)
          simpa [Real.log_inv] using htest
        exact le_antisymm hle0 hge0
      have hd := hdef 1 Unit zeroC one_pos hpow0
      unfold MACCode.deficit at hd; rw [hrmi0, sub_zero, Cap_eq_CapR] at hd; linarith
  -- Use hMP: |LFunc P (c*P) 1 - c * P²| ≤ M * P³
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hP0 3), abs_le] at hMP
  have hL_lb : c * P ^ 2 - M * P ^ 3 ≤ LFunc P (c * P) 1 := by linarith [hMP.1]
  have hdiv := div_le_div_of_nonneg_right hL_lb h12K.le
  have hrew : (c * P ^ 2 - M * P ^ 3) / (1 + 2 * K) =
      (c / (1 + 2 * K)) * P ^ 2 - (M / (1 + 2 * K)) * P ^ 3 := by ring
  linarith

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
