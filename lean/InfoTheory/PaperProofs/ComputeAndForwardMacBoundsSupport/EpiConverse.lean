import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.Lemmas1And2
import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.TableCert

/-!
# Theorems 1 and 2: Transport-Free Smoothed-EPI Converse and Exact High-SNR Scaling

Proves genuinely from `ShannonEPI` + `Lemmas1And2` + `EpiAsymp` + `TableCert`:
- `theorem_1_epi`: **Theorem 1 (`thm:epi`)** — eq. (10) quadratic EPI bound for all `t ∈ [0, 1]`,
  `σ² ≥ 2 + 2t²`, `R_MI ≤ B_EPI(P, t)`, and `C_comp(P) ≤ B_EPI(P, t) / ln 2`.
- `theorem_2_epi_asymp`: **Theorem 2(a)** — `B_EPI(P, 1/P)` closed form, non-asymptotic `P > 2`
  strictness, exact `1/(8P) - 7/(32P²) + O(P⁻³)` high-SNR scaling. The entry module adds
  the lattice comparison in `theorem_2_lattice`.
- `theorem_2_epi_asymp`: **Theorem 2(b)** — `[1, 2]` strictness via `t = 3/8` (`≥ 493/320324`),
  `B_EPI(1, 3/8) / ln 2 < 0.497715`, and strict cut-set looseness for every `P ≥ 1`.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics
open scoped Topology ENNReal
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-! ### Helper: `entPower` lower bound from `ShannonEPI` for `a X₁ + b X₂ + √s2 Z` -/

lemma entPower_linLaw_ge (hEPI : ShannonEPI) {G : Type} [Group G] [Fintype G] {n : ℕ}
    (c : MACCode G n) {P a b s2 : ℝ} (hn : 0 < n) (hp : c.PowerLE P)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs2 : a ^ 2 + b ^ 2 ≤ s2) :
    a ^ 2 * entPower n c.X₁Law 1 + b ^ 2 * entPower n c.X₂Law 1 + (s2 - a ^ 2 - b ^ 2) ≤
      entPower n (c.linLaw a b) s2 := by
  haveI := c.isProb_X₁Law
  haveI := c.isProb_X₂Law
  haveI := isProb_scaleM c.X₁Law a
  haveI := isProb_scaleM c.X₂Law b
  haveI := c.isProb_linLaw a b
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have h1 := hEPI n (scaleM a c.X₁Law) (scaleM b c.X₂Law) hn
    (isProb_scaleM _ a) (isProb_scaleM _ b)
    (hasFinSecMom_scaleM _ a hp.hm₁) (hasFinSecMom_scaleM _ b hp.hm₂)
    (a ^ 2) (b ^ 2) ha2 hb2
  have hsc1 := entPower_scale hn c.X₁Law ha one_pos hp.hm₁
  have hsc2 := entPower_scale hn c.X₂Law hb one_pos hp.hm₂
  rw [mul_one] at hsc1 hsc2
  rw [hsc1, hsc2] at h1
  rcases hs2.eq_or_lt with rfl | hlt
  · simp only [add_sub_cancel_left, sub_self, add_zero]
    exact h1
  · set w := s2 - a ^ 2 - b ^ 2
    have hw : 0 < w := by dsimp only [w]; linarith
    have h2 := hEPI n (c.linLaw a b) (Measure.dirac (0 : V n)) hn
      (c.isProb_linLaw a b) inferInstance
      (c.hasFinSecMom_linLaw hp a b) (hasFinSecMom_dirac 0)
      (a ^ 2 + b ^ 2) w (add_pos ha2 hb2) hw
    have hconv0 : convM (c.linLaw a b) (Measure.dirac (0 : V n)) = c.linLaw a b := by
      unfold convM
      refine Measure.ext fun s hs => ?_
      let fadd : V n × V n → V n := fun p => p.1 + p.2
      have hadd : Measurable fadd := by fun_prop
      have hind_add : Measurable ((fadd ⁻¹' s).indicator (1 : V n × V n → ℝ≥0∞)) :=
        measurable_const.indicator (hadd hs)
      rw [Measure.map_apply hadd hs, ← lintegral_indicator_one (hadd hs),
        lintegral_prod _ hind_add.aemeasurable]
      simp_rw [lintegral_dirac]
      have heq : (fun x : V n => (fadd ⁻¹' s).indicator (1 : V n × V n → ℝ≥0∞) (x, 0)) =
          s.indicator (1 : V n → ℝ≥0∞) := by
        funext x; by_cases hx : x ∈ s <;> simp [Set.indicator, fadd, hx]
      rw [heq, lintegral_indicator_one hs]
    rw [hconv0, entPower_dirac hn 0 hw, show a ^ 2 + b ^ 2 + w = s2 by dsimp only [w]; ring] at h2
    change a ^ 2 * entPower n c.X₁Law 1 + b ^ 2 * entPower n c.X₂Law 1 ≤
      entPower n (c.linLaw a b) (a ^ 2 + b ^ 2) at h1
    linarith

/-! ### Theorem 1: Transport-Free Smoothed-EPI Converse -/

/-- Core inequality (eq. (10)) of Theorem 1 for `t ∈ [0, 1)` and `σ² ≥ 2 + 2t²`. -/
lemma theorem_1_epi_lt_one (hEPI : ShannonEPI) {G : Type} [Group G] [Fintype G] {n : ℕ}
    (c : MACCode G n) {P t s2 : ℝ} (hn : 0 < n) (hP : 0 < P) (hp : c.PowerLE P)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hs2 : (1 + t) ^ 2 + (1 - t) ^ 2 ≤ s2) :
    let a := 1 + t
    let b := 1 - t
    (a ^ 2 + b ^ 2) * Real.exp (4 * c.RMI) + (s2 - a ^ 2 - b ^ 2) * Real.exp (2 * c.RMI) ≤
      (1 + 2 * P) * (s2 + b ^ 2 * P) * Real.exp (2 * P * t ^ 2 / s2) := by
  intro a b
  -- WLOG replace c by c.center
  rw [← c.center_RMI]
  set c' := c.center
  have hp' : c'.PowerLE P := c.center_powerLE hp
  have hc' : c'.IsCentered := c.center_isCentered hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hs2_ge1 : 1 ≤ s2 := by
    have : 2 ≤ a ^ 2 + b ^ 2 := by dsimp only [a, b]; nlinarith
    linarith
  have hs2_pos : 0 < s2 := by linarith
  -- Lemma 1: N(Tᵢ) ≥ exp(2 R_MI)
  have h1 := c'.lemma_1_cutset hn hP hp'
  have hN1 : Real.exp (2 * c'.RMI) ≤ entPower n c'.X₁Law 1 := h1.2.1.1
  have hN2 : Real.exp (2 * c'.RMI) ≤ entPower n c'.X₂Law 1 := h1.2.1.2
  -- EPI lower bound on N(Y₊) and N(Y₋):
  set M := (a ^ 2 + b ^ 2) * Real.exp (2 * c'.RMI) + (s2 - a ^ 2 - b ^ 2)
  have hM_pos : 0 < M := by
    have h1 : 0 < (a ^ 2 + b ^ 2) * Real.exp (2 * c'.RMI) := by positivity
    have h2 : 0 ≤ s2 - a ^ 2 - b ^ 2 := by linarith
    linarith
  have hNp : M ≤ entPower n (c'.linLaw a b) s2 := by
    have he := entPower_linLaw_ge hEPI c' hn hp' ha_pos.ne' hb_pos.ne' hs2
    have hge : (a ^ 2 + b ^ 2) * Real.exp (2 * c'.RMI) ≤
        a ^ 2 * entPower n c'.X₁Law 1 + b ^ 2 * entPower n c'.X₂Law 1 := by
      have := mul_le_mul_of_nonneg_left hN1 (sq_nonneg a)
      have := mul_le_mul_of_nonneg_left hN2 (sq_nonneg b)
      linarith
    dsimp only [M]; linarith
  have hNm : M ≤ entPower n (c'.linLaw b a) s2 := by
    have hs2' : b ^ 2 + a ^ 2 ≤ s2 := by linarith
    have he := entPower_linLaw_ge hEPI c' hn hp' hb_pos.ne' ha_pos.ne' hs2'
    have hge : (a ^ 2 + b ^ 2) * Real.exp (2 * c'.RMI) ≤
        b ^ 2 * entPower n c'.X₁Law 1 + a ^ 2 * entPower n c'.X₂Law 1 := by
      have := mul_le_mul_of_nonneg_left hN1 (sq_nonneg b)
      have := mul_le_mul_of_nonneg_left hN2 (sq_nonneg a)
      linarith
    dsimp only [M]; linarith
  -- Convert M ≤ entPower n μ s2 to gaussEnt n M ≤ diffEnt μ s2
  have hEnt_ge : ∀ (μ : Measure (V n)), M ≤ entPower n μ s2 → gaussEnt n M ≤ diffEnt μ s2 := by
    intro μ hle
    have hlog := Real.log_le_log hM_pos hle
    unfold entPower at hlog
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
    unfold gaussEnt
    have hmul : Real.log (2 * π * Real.exp 1 * M) = Real.log (2 * π * Real.exp 1) + Real.log M :=
      Real.log_mul (by positivity) hM_pos.ne'
    rw [hmul]
    have h2 : Real.log (2 * π * Real.exp 1) + Real.log M ≤ 2 / (n : ℝ) * diffEnt μ s2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    have hcancel : (n : ℝ) / 2 * (2 / (n : ℝ) * diffEnt μ s2) = diffEnt μ s2 := by
      field_simp [hn_pos.ne']
    linarith
  have hhp := hEnt_ge (c'.linLaw a b) hNp
  have hhm := hEnt_ge (c'.linLaw b a) hNm
  -- Gaussian maximum entropy upper bounds:
  haveI := c'.isProb_X₁Law
  haveI := c'.isProb_X₂Law
  haveI := isProb_scaleM c'.X₁Law b
  haveI := isProb_scaleM c'.X₂Law b
  haveI := c'.isProb_linLaw 1 1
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
  -- Combine inside Lemma 2:
  have ⟨h7, h8, h9⟩ := c'.lemma_2_midpoint hn hp' hc' ht0 ht1.le hs2_ge1
  have hcomb : gaussEnt n M - gaussEnt n (s2 + b ^ 2 * P) ≤
      gaussEnt n (1 + 2 * P) - gaussEnt n 1 - (n : ℝ) * c'.RMI +
        t ^ 2 / (2 * s2) * (2 * (n : ℝ) * P) := by
    have hpen : t ^ 2 / (2 * s2) * c'.expDiffSq ≤ t ^ 2 / (2 * s2) * (2 * (n : ℝ) * P) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    linarith
  -- Simplify Gaussian entropy differences and divide by n:
  have hdiff_lhs : gaussEnt n M - gaussEnt n (s2 + b ^ 2 * P) =
      (n : ℝ) / 2 * Real.log (M / (s2 + b ^ 2 * P)) := by
    rw [← sub_sub_sub_cancel_right (gaussEnt n M) (gaussEnt n (s2 + b ^ 2 * P)) (gaussEnt n 1),
      gaussEnt_sub_gaussEnt_one n hM_pos, gaussEnt_sub_gaussEnt_one n (by positivity),
      ← mul_sub, ← Real.log_div hM_pos.ne' (by positivity)]
  have hdiff_rhs : gaussEnt n (1 + 2 * P) - gaussEnt n 1 = (n : ℝ) / 2 * Real.log (1 + 2 * P) :=
    gaussEnt_sub_gaussEnt_one n (by positivity)
  rw [hdiff_lhs, hdiff_rhs] at hcomb
  -- Multiply by 2 / n:
  have hlog_ineq : Real.log (M / (s2 + b ^ 2 * P)) ≤
      Real.log (1 + 2 * P) - 2 * c'.RMI + 2 * P * t ^ 2 / s2 := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))
    have h1 : 2 / (n : ℝ) * ((n : ℝ) / 2 * Real.log (M / (s2 + b ^ 2 * P))) =
        Real.log (M / (s2 + b ^ 2 * P)) := by field_simp [hn_pos.ne']
    have h2 : 2 / (n : ℝ) * ((n : ℝ) / 2 * Real.log (1 + 2 * P) - (n : ℝ) * c'.RMI +
        t ^ 2 / (2 * s2) * (2 * (n : ℝ) * P)) =
        Real.log (1 + 2 * P) - 2 * c'.RMI + 2 * P * t ^ 2 / s2 := by
      field_simp [hn_pos.ne', hs2_pos.ne']
    linarith
  -- Exponentiate and multiply by (s2 + b² P) * exp(2 R_MI):
  have hexp_ineq := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log (div_pos hM_pos (by positivity)),
    Real.exp_add, Real.exp_sub, Real.exp_log (by positivity)] at hexp_ineq
  have hmul1 := mul_le_mul_of_nonneg_right hexp_ineq
    (by positivity : 0 ≤ (s2 + b ^ 2 * P) * Real.exp (2 * c'.RMI))
  have hL : M / (s2 + b ^ 2 * P) * ((s2 + b ^ 2 * P) * Real.exp (2 * c'.RMI)) =
      (a ^ 2 + b ^ 2) * Real.exp (4 * c'.RMI) + (s2 - a ^ 2 - b ^ 2) * Real.exp (2 * c'.RMI) := by
    have hne : s2 + b ^ 2 * P ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, mul_comm M, mul_assoc, div_eq_mul_inv, mul_comm (s2 + b ^ 2 * P),
      mul_assoc, mul_inv_cancel₀ hne, mul_one]
    dsimp only [M]
    have h4 : Real.exp (2 * c'.RMI) * Real.exp (2 * c'.RMI) = Real.exp (4 * c'.RMI) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * c'.RMI) * ((a ^ 2 + b ^ 2) * Real.exp (2 * c'.RMI) + (s2 - a ^ 2 - b ^ 2))
        = (a ^ 2 + b ^ 2) * (Real.exp (2 * c'.RMI) * Real.exp (2 * c'.RMI)) +
            (s2 - a ^ 2 - b ^ 2) * Real.exp (2 * c'.RMI) := by ring
      _ = (a ^ 2 + b ^ 2) * Real.exp (4 * c'.RMI) +
            (s2 - a ^ 2 - b ^ 2) * Real.exp (2 * c'.RMI) := by rw [h4]
  have hR : (1 + 2 * P) / Real.exp (2 * c'.RMI) * Real.exp (2 * P * t ^ 2 / s2) *
      ((s2 + b ^ 2 * P) * Real.exp (2 * c'.RMI)) =
      (1 + 2 * P) * (s2 + b ^ 2 * P) * Real.exp (2 * P * t ^ 2 / s2) := by
    have he : Real.exp (2 * c'.RMI) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [he]
  linarith

/-- **Theorem 1 (`thm:epi`)**: Transport-free smoothed-EPI converse for ALL `t ∈ [0, 1]` and
`σ² ≥ 2 + 2t²`, including the `t = 1` endpoint by continuity, `R_MI ≤ B_EPI(P, t)`, and
`C_comp(P) ≤ B_EPI(P, t) / ln 2` (both over `𝔽_p^k` and over arbitrary finite groups). -/
theorem theorem_1_epi (hEPI : ShannonEPI) {P t s2 : ℝ} (hP : 0 < P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs2 : (1 + t) ^ 2 + (1 - t) ^ 2 ≤ s2) :
    (∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
      0 < n → c.PowerLE P →
      ((1 + t) ^ 2 + (1 - t) ^ 2) * Real.exp (4 * c.RMI) +
        (s2 - (1 + t) ^ 2 - (1 - t) ^ 2) * Real.exp (2 * c.RMI) ≤
        (1 + 2 * P) * (s2 + (1 - t) ^ 2 * P) * Real.exp (2 * P * t ^ 2 / s2)) ∧
    (∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
      0 < n → c.PowerLE P → c.RMI ≤ BEPI P t) ∧
    (CcompGroup P ≤ BEPI P t / Real.log 2 ∧ Ccomp P ≤ BEPI P t / Real.log 2) := by
  have hquad : ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
      0 < n → c.PowerLE P →
      ((1 + t) ^ 2 + (1 - t) ^ 2) * Real.exp (4 * c.RMI) +
        (s2 - (1 + t) ^ 2 - (1 - t) ^ 2) * Real.exp (2 * c.RMI) ≤
        (1 + 2 * P) * (s2 + (1 - t) ^ 2 * P) * Real.exp (2 * P * t ^ 2 / s2) := by
    intro n G _ _ c hn hp
    rcases ht1.eq_or_lt with rfl | hlt
    · -- Endpoint t = 1 (so s2 ≥ 4): pass to the limit t' → 1⁻ by continuity!
      have hs4 : 4 ≤ s2 := by linarith
      let fL : ℝ → ℝ := fun u =>
        ((1 + u) ^ 2 + (1 - u) ^ 2) * Real.exp (4 * c.RMI) +
          (s2 - (1 + u) ^ 2 - (1 - u) ^ 2) * Real.exp (2 * c.RMI)
      let fR : ℝ → ℝ := fun u =>
        (1 + 2 * P) * (s2 + (1 - u) ^ 2 * P) * Real.exp (2 * P * u ^ 2 / s2)
      have hcontL : Continuous fL := by unfold fL; fun_prop
      have hcontR : Continuous fR := by unfold fR; fun_prop
      have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), fL u ≤ fR u := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
        have hu_s2 : (1 + u) ^ 2 + (1 - u) ^ 2 ≤ s2 := by nlinarith [hu.1, hu.2]
        exact theorem_1_epi_lt_one hEPI c hn hP hp hu.1.le hu.2 hu_s2
      exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
    · exact theorem_1_epi_lt_one hEPI c hn hP hp ht0 hlt hs2
  -- Specialization to s2 = 2 + 2t² gives R_MI ≤ BEPI P t
  have hrmi : ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
      0 < n → c.PowerLE P → c.RMI ≤ BEPI P t := by
    intro n G _ _ c hn hp
    have hs_eq : (1 + t) ^ 2 + (1 - t) ^ 2 = 2 + 2 * t ^ 2 := by ring
    have hq : (2 + 2 * t ^ 2) * Real.exp (4 * c.RMI) ≤
        (1 + 2 * P) * (2 + 2 * t ^ 2 + (1 - t) ^ 2 * P) *
          Real.exp (2 * P * t ^ 2 / (2 + 2 * t ^ 2)) := by
      -- Apply hquad at s2' = 2 + 2t² (re-invoke for s2' = (1+t)² + (1-t)²)
      rcases ht1.eq_or_lt with rfl | hlt
      · let fL : ℝ → ℝ := fun u =>
          ((1 + u) ^ 2 + (1 - u) ^ 2) * Real.exp (4 * c.RMI) +
            (4 - (1 + u) ^ 2 - (1 - u) ^ 2) * Real.exp (2 * c.RMI)
        let fR : ℝ → ℝ := fun u =>
          (1 + 2 * P) * (4 + (1 - u) ^ 2 * P) * Real.exp (2 * P * u ^ 2 / 4)
        have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), fL u ≤ fR u := by
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
          exact theorem_1_epi_lt_one hEPI c hn hP hp hu.1.le hu.2 (s2 := 4) (by nlinarith [hu.1, hu.2])
        have hlim := le_of_tendsto_of_tendsto
          ((by unfold fL; fun_prop : Continuous fL).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          ((by unfold fR; fun_prop : Continuous fR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          hev
        dsimp only [fL, fR] at hlim
        norm_num at hlim ⊢
        linarith
      · have h := theorem_1_epi_lt_one hEPI c hn hP hp ht0 hlt le_rfl
        dsimp only at h
        have hsub : (1 + t) ^ 2 + (1 - t) ^ 2 - (1 + t) ^ 2 - (1 - t) ^ 2 = 0 := by ring
        rw [hsub, zero_mul, add_zero, hs_eq] at h
        exact h
    have hden_pos : 0 < 2 + 2 * t ^ 2 := by positivity
    have hdiv : Real.exp (4 * c.RMI) ≤
        ((1 + 2 * P) * (2 + 2 * t ^ 2 + (1 - t) ^ 2 * P) / (2 + 2 * t ^ 2)) *
          Real.exp (2 * P * t ^ 2 / (2 + 2 * t ^ 2)) := by
      rw [← mul_div_right_comm]
      exact (le_div_iff₀' hden_pos).mpr hq
    have hlog := Real.log_le_log (Real.exp_pos _) hdiv
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    unfold BEPI
    have hpen : 2 * P * t ^ 2 / (2 + 2 * t ^ 2) / 4 = P * t ^ 2 / (4 * (1 + t ^ 2)) := by
      field_simp [hden_pos.ne', (by positivity : 1 + t ^ 2 ≠ 0)]
    linarith
  have hBEPI_nn : 0 ≤ BEPI P t := by
    unfold BEPI
    have harg : 1 ≤ (1 + 2 * P) * (2 + 2 * t ^ 2 + (1 - t) ^ 2 * P) / (2 + 2 * t ^ 2) := by
      rw [one_le_div (by positivity)]
      have h1 : 2 + 2 * t ^ 2 ≤ 2 + 2 * t ^ 2 + (1 - t) ^ 2 * P := by nlinarith [sq_nonneg (1 - t)]
      nlinarith
    have hl : 0 ≤ Real.log ((1 + 2 * P) * (2 + 2 * t ^ 2 + (1 - t) ^ 2 * P) / (2 + 2 * t ^ 2)) :=
      Real.log_nonneg harg
    have hp2 : 0 ≤ P * t ^ 2 / (4 * (1 + t ^ 2)) := by positivity
    linarith
  have hcap := CcompGroup_le_of_RMI_le hBEPI_nn (fun n G _ _ c hn _ hp => hrmi n G c hn hp)
  exact ⟨hquad, hrmi, hcap⟩

/-! ### Theorem 2: Exact `Θ(1/P)` High-SNR Deficit and Strictness for All `P ≥ 1` -/

/-- **Theorem 2 (`thm:epi-asymp`)**:
(a) At `t = 1/P` (`P ≥ 1`): closed-form `B_EPI(P, 1/P)`, non-asymptotic gap for `P > 2`,
    exact `1/(8P) - 7/(32P²) + O(P⁻³)` high-SNR expansion. See `theorem_2_lattice` in the entry module.
(b) On `[1, 2]` at `t = 3/8`: `C(P) - B_EPI(P, 3/8) ≥ C(1) - B_EPI(1, 3/8) ≥ 493/320324 > 0`,
    `B_EPI(1, 3/8) = ¼ ln(513/146) + 9/292 < 0.497715 ln 2`, and strict cut-set looseness
    `C_comp(P) < ½ log₂(1 + P)` for every `P ≥ 1`. -/
theorem theorem_2_epi_asymp (hEPI : ShannonEPI) :
    -- (a) High-SNR t = 1/P
    (∀ P : ℝ, 1 ≤ P →
      (∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
        0 < n → c.PowerLE P → c.RMI ≤ BEPI P (1 / P)) ∧
      BEPI P (1 / P) =
        (1 / 4 : ℝ) * Real.log ((P + 1 / 2) * (P + 2 / (P ^ 2 + 1))) + P / (4 * (P ^ 2 + 1)) ∧
      Ccomp P ≤ BEPI P (1 / P) / Real.log 2) ∧
    (∀ P : ℝ, 2 < P →
      P * (P - 2) * (P - 1 / 2) / (4 * (P ^ 2 + 1) * (2 * P ^ 2 + 5 / 2 * P + 2)) ≤
        CapR P - BEPI P (1 / P) ∧
      0 < P * (P - 2) * (P - 1 / 2) / (4 * (P ^ 2 + 1) * (2 * P ^ 2 + 5 / 2 * P + 2))) ∧
    ((fun P : ℝ => (CapR P - BEPI P (1 / P)) - (1 / (8 * P) - 7 / (32 * P ^ 2))) =O[atTop]
      (fun P : ℝ => P ^ (-3 : ℤ))) ∧
    ((fun P : ℝ => BEPI P (1 / P) / Real.log 2 -
      ((1 / 2 : ℝ) * Real.logb 2 (3 / 4 + P) + 7 / (64 * P ^ 2 * Real.log 2))) =O[atTop]
      (fun P : ℝ => P ^ (-3 : ℤ))) ∧
    -- (b) [1, 2] at t = 3/8 and strictness for all P ≥ 1
    (∀ P : ℝ, 1 ≤ P → P ≤ 2 →
      (493 / 320324 : ℝ) ≤ CapR 1 - BEPI 1 (3 / 8) ∧
      CapR 1 - BEPI 1 (3 / 8) ≤ CapR P - BEPI P (3 / 8) ∧
      Ccomp P ≤ BEPI P (3 / 8) / Real.log 2) ∧
    (BEPI 1 (3 / 8) = (1 / 4 : ℝ) * Real.log (513 / 146) + 9 / 292 ∧
      BEPI 1 (3 / 8) / Real.log 2 < (497715 / 1000000 : ℝ)) ∧
    (∀ P : ℝ, 1 ≤ P → Ccomp P < (1 / 2 : ℝ) * Real.logb 2 (1 + P)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, fun P hP => Cap_sub_BEPI_inv_ge hP, Cap_sub_BEPI_inv_asymp, BEPI_inv_high_snr_bits,
    ?_, ⟨BEPI_one_three_eighths_eq, BEPI_one_three_eighths_lt_bits⟩, ?_⟩
  · intro P hP
    have hP0 : 0 < P := by linarith
    have ht1 : 1 / P ≤ 1 := (div_le_one hP0).mpr hP
    have h1 := theorem_1_epi hEPI hP0 (by positivity) ht1 le_rfl
    exact ⟨h1.2.1, BEPI_inv_eq hP0, h1.2.2.2⟩
  · intro P hP1 hP2
    have h1 := theorem_1_epi hEPI (by linarith) (by norm_num) (by norm_num)
      (s2 := (1 + (3 / 8 : ℝ)) ^ 2 + (1 - 3 / 8) ^ 2) le_rfl
    have ⟨ha, hb⟩ := Cap_sub_BEPI_three_eighths hP1 hP2
    exact ⟨ha, hb, h1.2.2.2⟩
  · intro P hP
    obtain ⟨t, ⟨ht0, ht1⟩, hlt⟩ := exists_BEPI_lt_Cap hP
    have h1 := theorem_1_epi hEPI (P := P) (by linarith) ht0 ht1
      (s2 := (1 + t) ^ 2 + (1 - t) ^ 2) le_rfl
    have hcap_eq : CapR P / Real.log 2 = (1 / 2 : ℝ) * Real.logb 2 (1 + P) := by
      unfold CapR; rw [Real.logb]; ring
    rw [← hcap_eq]
    exact lt_of_le_of_lt h1.2.2.2 (div_lt_div_of_pos_right hlt hlog2)

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
