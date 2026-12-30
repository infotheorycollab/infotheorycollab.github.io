import InfoTheory.PaperProofs.IdentificationEntropySupport.MultiscaleCode

/-!
# Classical Multiscale Identification Code Achievability

This module proves `classical_multiscale_code`: given `n` nonempty `t`-separated coordinate
letter sets `S i` of size `≤ m^B'` (with `t = L^10 / √m`, `m = n / s`, `L = log m`),
for sufficiently large `m` there exists a `ClassicalSetIdCode` (using ordinary measurable
acceptance sets!) with all codewords in `∏_i S i`, both error probabilities at most
`exp (-s - η)`, and log message count at least `∑_i log |S i| - O_{B'}(n log L)`.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section ClassicalAchievability

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- Helper: for a probability measure `ν = μ.withDensity (ofReal ∘ f)` with `f` bounded in `[0, K]`
and `g` bounded measurable, `∫ g dν = ∫ (f * g) dμ`. -/
private lemma integral_regClassicalMeasure_eq (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {S : Finset X} (hS : S.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x : X} (hx : x ∈ S) (g : Ω → ℝ) (hgm : Measurable g) {B : ℝ} (hg_bd : ∀ ω, |g ω| ≤ B) :
    ∫ ω, g ω ∂(regClassicalMeasure p S α x) =
      ∫ ω, regClassicalDens p S α x ω * g ω ∂(uniformMix p S) := by
  haveI := uniformMix_isProbabilityMeasure p hS
  haveI := regClassicalMeasure_isProbabilityMeasure p hS hα0.le hα1 x
  set μ := uniformMix p S
  have hax : regClassicalMeasure p S α x ≪ μ := by
    have hpx : p x ≪ μ := (le_card_smul_uniformMix p hx).absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
    intro s hs
    have hμs : uniformMix p S s = 0 := hs
    simp [regClassicalMeasure, hpx hs, hμs]
  have hrx := regClassicalMeasure_rnDeriv_eq p hS hα0.le hα1 hx
  have hwd : regClassicalMeasure p S α x =
      μ.withDensity (fun ω => ENNReal.ofReal (regClassicalDens p S α x ω)) := by
    have h1 := (Measure.withDensity_rnDeriv_eq (regClassicalMeasure p S α x) μ hax).symm
    rw [h1]
    refine withDensity_congr_ae ?_
    filter_upwards [hrx, Measure.rnDeriv_lt_top (regClassicalMeasure p S α x) μ] with ω hω htop
    rw [← hω, ENNReal.ofReal_toReal htop.ne]
  rw [hwd, integral_withDensity_eq_integral_toReal_smul
    ((regClassicalDens_measurable p S α x).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (le_trans hα0.le (regClassicalDens_bounds p hS hα0.le hα1 x ω).1),
    smul_eq_mul]

/-- Explicit log-scale threshold for `classical_multiscale_code`. -/
noncomputable def classicalLogThreshold (B' η : ℝ) : ℝ :=
  max (treeLogThreshold B' (B' + 4)) (max (10000 * (B' + 4) ^ 2) (10 * η + 100))

set_option maxHeartbeats 800000 in
/-- Classical multiscale identification code achievability (Sections IV–V of `main.tex`):
given `n` nonempty `t`-separated coordinate alphabets `S i` with `|S i| ≤ m^B'`,
produces a `ClassicalSetIdCode` (using ordinary measurable sets!) with all codewords in `∏_i S i`,
both errors `≤ exp (-s - η)`, and `n⁻¹ log M ≥ n⁻¹ ∑_i log |S i| - 4 (B' + 6) log L`. -/
theorem classical_multiscale_code (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {n : ℕ} {s B' η : ℝ} (hs : 1 ≤ s) (hB' : 1 ≤ B') (hη : 0 ≤ η)
    (hm_large : Real.exp (classicalLogThreshold B' η) ≤ (n : ℝ) / s)
    (S : Fin n → Finset X) (hS_ne : ∀ i, (S i).Nonempty)
    (hS_card : ∀ i, ((S i).card : ℝ) ≤ ((n : ℝ) / s) ^ B')
    (hS_pack : ∀ i, IsPacking (fun x y => classicalHellinger (p x) (p y))
      ((Real.log ((n : ℝ) / s)) ^ 10 / Real.sqrt ((n : ℝ) / s)) (S i)) :
    let m := (n : ℝ) / s
    let L := Real.log m
    ∃ (M : ℕ) (C : ClassicalSetIdCode p n M (Real.exp (-s - η)) (Real.exp (-s - η))),
      0 < M ∧
      (∀ k : Fin M, ∀ i : Fin n, C.code k i ∈ S i) ∧
      (1 / (n : ℝ)) * (∑ i : Fin n, Real.log ((S i).card : ℝ)) -
          (4 * (B' + 6)) * Real.log L ≤
        (1 / (n : ℝ)) * Real.log (M : ℝ) := by
  classical
  set m : ℝ := (n : ℝ) / s
  set L : ℝ := Real.log m
  set C₁ : ℝ := B' + 4
  set α : ℝ := m ^ (-4 : ℤ)
  have hs_pos : 0 < s := by linarith
  have hC₁ : 1 ≤ C₁ := by linarith
  have hm_tree : Real.exp (treeLogThreshold B' C₁) ≤ m :=
    le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hm_large
  have hL_ge_thresh : classicalLogThreshold B' η ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hm_large
    rwa [Real.log_exp] at this
  have hL_ge_C1sq : 10000 * C₁ ^ 2 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge_thresh
  have hL_ge_η : 10 * η + 100 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge_thresh
  have hL_ge100 : 100 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hm_large
  have hm_ge_e10 : Real.exp 10 ≤ m :=
    le_trans (Real.exp_le_exp.mpr (by linarith : (10 : ℝ) ≤ L)) (by rw [Real.exp_log hm_pos])
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    exact le_trans h1 hm_ge_e10
  have hα_pos : 0 < α := by positivity
  have hα_le_half : α ≤ 1 / 2 := by
    simp only [α, zpow_neg, zpow_ofNat]
    rw [inv_le_comm₀ (pow_pos hm_pos 4) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    have : (2 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm_ge2 4
    linarith
  have hα_lt1 : α < 1 := by linarith
  -- Regularized coordinate measures, distances, and divergences.
  let preg : Fin n → X → Measure Ω := fun i x => regClassicalMeasure p (S i) α x
  haveI hpreg_prob : ∀ i x, IsProbabilityMeasure (preg i x) :=
    fun i x => regClassicalMeasure_isProbabilityMeasure p (hS_ne i) hα_pos.le hα_lt1.le x
  let h_reg : Fin n → X → X → ℝ := fun i x y => classicalHellinger (preg i x) (preg i y)
  let D_reg : Fin n → X → X → ℝ := fun i x y => regClassicalKL p (S i) α x y
  -- Log-density bound `|log (regClassicalDens p (S i) α x ω)| ≤ C₁ * L`.
  have hlog_α : |Real.log α| ≤ C₁ * L := by
    have h1 : Real.log α = -(4 * L) := by
      simp only [α, zpow_neg, zpow_ofNat, Real.log_inv, Real.log_pow, L]; ring
    rw [h1, abs_neg, abs_of_nonneg (by positivity)]; nlinarith
  have hlog_card : ∀ i, |Real.log ((S i).card : ℝ)| ≤ C₁ * L := by
    intro i
    have h1 : (1 : ℝ) ≤ ((S i).card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr (hS_ne i)
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    calc
      Real.log ((S i).card : ℝ) ≤ Real.log (m ^ B') :=
        Real.log_le_log (by linarith) (hS_card i)
      _ = B' * L := Real.log_rpow hm_pos B'
      _ ≤ C₁ * L := by nlinarith
  have hlog_dens_bd : ∀ i x ω, |Real.log (regClassicalDens p (S i) α x ω)| ≤ C₁ * L := by
    intro i x ω
    have hb := regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le x ω
    have h1 : Real.log α ≤ Real.log (regClassicalDens p (S i) α x ω) := Real.log_le_log hα_pos hb.1
    have h2 : Real.log (regClassicalDens p (S i) α x ω) ≤ Real.log ((S i).card : ℝ) :=
      Real.log_le_log (lt_of_lt_of_le hα_pos hb.1) hb.2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log α), hlog_α],
      by linarith [le_abs_self (Real.log ((S i).card : ℝ)), hlog_card i]⟩
  -- Separation preservation: `2 * √(2 α) ≤ t / 2`.
  have hpert_le : 2 * Real.sqrt (2 * α) ≤ (L ^ 10 / Real.sqrt m) / 2 := by
    have h1 : 2 * Real.sqrt (2 * α) = 2 * Real.sqrt 2 / m ^ 2 := by
      simp only [α, zpow_neg, zpow_ofNat]
      rw [← div_eq_mul_inv, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
        show m ^ 4 = (m ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg m)]
      ring
    rw [h1, div_div, div_le_div_iff₀ (pow_pos hm_pos 2) (by positivity)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hL10 : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ (by linarith)
    have hm32 : 8 ≤ m ^ 2 / Real.sqrt m := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hm_pos)]
      have hsq : Real.sqrt m ≤ m := by
        have h1' : Real.sqrt m ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hm_pos.le] at h1'
      have hm_ge8 : 8 ≤ m := by
        have : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
        linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hm32 (Real.sqrt_pos.mpr hm_pos).le
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne'] at hmul
    have h8 : 2 * Real.sqrt 2 * (2 * Real.sqrt m) ≤ 8 * Real.sqrt m := by nlinarith [Real.sqrt_nonneg m]
    have hm2 : 8 * Real.sqrt m ≤ L ^ 10 * m ^ 2 := by nlinarith [pow_pos hm_pos 2]
    linarith
  have h_sep_reg : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y →
      (L ^ 10 / Real.sqrt m) / 2 ≤ h_reg i x y := by
    intro i x hx y hy hne
    have h1 := hS_pack i x hx y hy hne
    have h2 := classicalHellinger_triangle (p x) (preg i x) (p y)
    have h3 := classicalHellinger_triangle (preg i x) (preg i y) (p y)
    have hrx := classicalHellinger_reg_le p (hS_ne i) hα_pos.le hα_lt1.le hx
    have hry := classicalHellinger_reg_le p (hS_ne i) hα_pos.le hα_lt1.le hy
    rw [classicalHellinger_symm] at hrx
    linarith
  -- Bound `h_reg ≤ √2` and `D_reg ≤ 2 * C₁ * L`.
  have h_le_sqrt2 : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, h_reg i x y ≤ Real.sqrt 2 := by
    intro i x _ y _
    unfold h_reg classicalHellinger classicalHellingerSq
    apply Real.sqrt_le_sqrt
    linarith [classicalAffinity_nonneg (preg i x) (preg i y)]
  have hD_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, D_reg i x y ≤ 2 * C₁ * L := by
    intro i x hx y _
    haveI := uniformMix_isProbabilityMeasure p (hS_ne i)
    set μ := uniformMix p (S i)
    have hax : preg i x ≪ μ := by
      have hpx : p x ≪ μ := (le_card_smul_uniformMix p hx).absolutelyContinuous.trans
        (Measure.AbsolutelyContinuous.rfl.smul_left _)
      intro s hs
      have hμs : uniformMix p (S i) s = 0 := hs
      simp [preg, regClassicalMeasure, hpx hs, hμs]
    have hint_fx : ∫ ω, regClassicalDens p (S i) α x ω ∂μ = 1 := by
      have h1 := Measure.integral_toReal_rnDeriv hax
      rw [integral_congr_ae (regClassicalMeasure_rnDeriv_eq p (hS_ne i) hα_pos.le hα_lt1.le hx)] at h1
      simpa [Measure.real] using h1
    have hfx_int : Integrable (regClassicalDens p (S i) α x) μ :=
      (integrable_const ((S i).card : ℝ)).mono' (regClassicalDens_measurable p (S i) α x).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hα_pos.le (regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le x ω).1)]
          exact (regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le x ω).2)
    have hkl_int : Integrable (fun ω => regClassicalDens p (S i) α x ω *
        (Real.log (regClassicalDens p (S i) α x ω) - Real.log (regClassicalDens p (S i) α y ω))) μ :=
      (integrable_const (((S i).card : ℝ) * (2 * C₁ * L))).mono'
        ((regClassicalDens_measurable p (S i) α x).mul
          ((regClassicalDens_measurable p (S i) α x).log.sub
            (regClassicalDens_measurable p (S i) α y).log)).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          have bx := regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le x ω
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_trans hα_pos.le bx.1)]
          have hd : |Real.log (regClassicalDens p (S i) α x ω) - Real.log (regClassicalDens p (S i) α y ω)| ≤ 2 * C₁ * L := by
            have := abs_sub (Real.log (regClassicalDens p (S i) α x ω)) (Real.log (regClassicalDens p (S i) α y ω))
            linarith [hlog_dens_bd i x ω, hlog_dens_bd i y ω]
          exact mul_le_mul bx.2 hd (abs_nonneg _) (Nat.cast_nonneg _))
    have hle_int : ∫ ω, regClassicalDens p (S i) α x ω *
        (Real.log (regClassicalDens p (S i) α x ω) - Real.log (regClassicalDens p (S i) α y ω)) ∂μ ≤
        ∫ ω, (2 * C₁ * L) * regClassicalDens p (S i) α x ω ∂μ :=
      integral_mono hkl_int (hfx_int.const_mul _) fun ω => by
        have bx := regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le x ω
        have hd : Real.log (regClassicalDens p (S i) α x ω) - Real.log (regClassicalDens p (S i) α y ω) ≤ 2 * C₁ * L := by
          have := le_abs_self (Real.log (regClassicalDens p (S i) α x ω) - Real.log (regClassicalDens p (S i) α y ω))
          have := abs_sub (Real.log (regClassicalDens p (S i) α x ω)) (Real.log (regClassicalDens p (S i) α y ω))
          linarith [hlog_dens_bd i x ω, hlog_dens_bd i y ω]
        calc
          regClassicalDens p (S i) α x ω *
              (Real.log (regClassicalDens p (S i) α x ω) - Real.log (regClassicalDens p (S i) α y ω))
            ≤ regClassicalDens p (S i) α x ω * (2 * C₁ * L) :=
                mul_le_mul_of_nonneg_left hd (le_trans hα_pos.le bx.1)
          _ = (2 * C₁ * L) * regClassicalDens p (S i) α x ω := by ring
    rw [integral_const_mul, hint_fx, mul_one] at hle_int
    exact hle_int
  -- Extract the multiscale tree!
  obtain ⟨J, codeWords, center, hJ_pos, hJ_le_log, hR_gt, hcw_ne, hcw_sub, hcen_sub,
    hdist_xc, hdiv_rival, hlog_ret⟩ :=
    multiscale_tree_from_regularized hs hB' hC₁ hm_tree S hS_ne hS_card h_reg
      (fun i x y => classicalHellinger_nonneg _ _)
      (fun i x => classicalHellinger_self _)
      (fun i x y => classicalHellinger_symm _ _)
      (fun i x y z => classicalHellinger_triangle _ _ _)
      h_le_sqrt2 h_sep_reg D_reg
      (fun i x hx y hy => by
        have h := regClassicalKL_ge_hellingerSq p (hS_ne i) hα_pos hα_lt1.le hx hy
        rwa [← classicalHellinger_sq_eq] at h)
      hD_le
  -- Define the multiscale acceptance sets `A x = ⋂ j : Fin J, E x j`.
  let W : Fin J → ℝ := fun j => L ^ 3 * Real.sqrt s * treeRadius n s L j.1
  let g : (Fin n → X) → Fin J → Fin n → Ω → ℝ := fun x j i ω =>
    Real.log (regClassicalDens p (S i) α (x i) ω) -
    Real.log (regClassicalDens p (S i) α (center x j i) ω)
  let E : (Fin n → X) → Fin J → Set (Fin n → Ω) := fun x j =>
    {ω : Fin n → Ω | wordDiv D_reg (center x j) x - W j / 2 ≤ ∑ i : Fin n, g x j i (ω i)}
  let A : (Fin n → X) → Set (Fin n → Ω) := fun x => ⋂ j : Fin J, E x j
  have hg_meas : ∀ x j i, Measurable (g x j i) := fun x j i =>
    (regClassicalDens_measurable p (S i) α (x i)).log.sub
      (regClassicalDens_measurable p (S i) α (center x j i)).log
  have hE_meas : ∀ x j, MeasurableSet (E x j) := fun x j =>
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ => (hg_meas x j i).comp (measurable_pi_apply i))
  have hA_meas : ∀ x, MeasurableSet (A x) := fun x => MeasurableSet.iInter fun j => hE_meas x j
  have hg_bd : ∀ x j i ω, |g x j i ω| ≤ 2 * C₁ * L := fun x j i ω => by
    have := abs_sub (Real.log (regClassicalDens p (S i) α (x i) ω))
      (Real.log (regClassicalDens p (S i) α (center x j i) ω))
    linarith [hlog_dens_bd i (x i) ω, hlog_dens_bd i (center x j i) ω]
  -- Common tail bound `ε := exp (-L^4 * s / (2304 * C₁^2))`.
  set ε : ℝ := Real.exp (-L ^ 4 * s / (2304 * C₁ ^ 2))
  have hbern_le_ε : ∀ j : Fin J,
      Real.exp (-min ((W j / 3) ^ 2 / (4 * (64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)))
        ((W j / 3) / (2 * (4 * C₁ * L)))) ≤ ε := by
    intro j
    have hRj_pos : 0 < treeRadius n s L j.1 :=
      lt_trans (by positivity) (hR_gt j)
    apply Real.exp_le_exp.mpr
    have h1 : L ^ 4 * s / (2304 * C₁ ^ 2) ≤
        (W j / 3) ^ 2 / (4 * (64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)) := by
      have heq : (W j / 3) ^ 2 / (4 * (64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)) =
          L ^ 4 * s / (2304 * C₁ ^ 2) := by
        simp only [W]
        have hsq : (L ^ 3 * Real.sqrt s * treeRadius n s L j.1 / 3) ^ 2 =
            L ^ 6 * s * treeRadius n s L j.1 ^ 2 / 9 := by
          have : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
          calc
            (L ^ 3 * Real.sqrt s * treeRadius n s L j.1 / 3) ^ 2
              = L ^ 6 * (Real.sqrt s) ^ 2 * treeRadius n s L j.1 ^ 2 / 9 := by ring
            _ = L ^ 6 * s * treeRadius n s L j.1 ^ 2 / 9 := by rw [this]
        rw [hsq]
        have hC₁_ne : C₁ ≠ 0 := by linarith
        field_simp [hC₁_ne, hL_pos.ne', hRj_pos.ne']
        ring
      linarith
    have h2 : L ^ 4 * s / (2304 * C₁ ^ 2) ≤ (W j / 3) / (2 * (4 * C₁ * L)) := by
      have hgt := hR_gt j
      have hW_gt : 2 * L ^ 11 * s < W j := by
        simp only [W]
        calc
          2 * L ^ 11 * s = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by
            have : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
            calc
              2 * L ^ 11 * s = 2 * L ^ 11 * (Real.sqrt s * Real.sqrt s) := by rw [this]
              _ = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by ring
          _ < L ^ 3 * Real.sqrt s * treeRadius n s L j.1 :=
              mul_lt_mul_of_pos_left hgt (by positivity)
      have hL10 : L ^ 4 ≤ L ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hW_div : L ^ 10 * s / (12 * C₁) ≤ (W j / 3) / (2 * (4 * C₁ * L)) := by
        have hC₁_ne : C₁ ≠ 0 := by linarith
        have heq : (2 * L ^ 11 * s / 3) / (2 * (4 * C₁ * L)) = L ^ 10 * s / (12 * C₁) := by
          field_simp [hC₁_ne, hL_pos.ne']; ring
        rw [← heq]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hW_gt.le (by norm_num)) (by positivity)
      have hcomp : L ^ 4 * s / (2304 * C₁ ^ 2) ≤ L ^ 10 * s / (12 * C₁) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1' : L ^ 4 * s * (12 * C₁) ≤ L ^ 10 * s * (12 * C₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL10 hs_pos.le) (by positivity)
        have h2' : 12 * C₁ ≤ 2304 * C₁ ^ 2 := by nlinarith
        have h3' : L ^ 10 * s * (12 * C₁) ≤ L ^ 10 * s * (2304 * C₁ ^ 2) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
        linarith
      exact le_trans hcomp hW_div
    have hmin : L ^ 4 * s / (2304 * C₁ ^ 2) ≤
        min ((W j / 3) ^ 2 / (4 * (64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)))
          ((W j / 3) / (2 * (4 * C₁ * L))) := le_min h1 h2
    have hneg : -(L ^ 4 * s / (2304 * C₁ ^ 2)) = -L ^ 4 * s / (2304 * C₁ ^ 2) := by ring
    linarith
  -- Error bound under regularized target `reg_x`: `≤ J * ε`.
  have herr1_reg : ∀ x ∈ codeWords,
      ((Measure.pi fun i => preg i (x i)) (A x)ᶜ).toReal ≤ (J : ℝ) * ε := by
    intro x hx
    have hcompl : (A x)ᶜ = ⋃ j : Fin J, (E x j)ᶜ := by simp [A]
    have hlevel : ∀ j : Fin J, ((Measure.pi fun i => preg i (x i)) (E x j)ᶜ).toReal ≤ ε := by
      intro j
      have hRj_pos : 0 < treeRadius n s L j.1 := lt_trans (by positivity) (hR_gt j)
      let Z : Fin n → Ω → ℝ := fun i ω => D_reg i (x i) (center x j i) - g x j i ω
      have hZm : ∀ i, Measurable (Z i) := fun i => measurable_const.sub (hg_meas x j i)
      have hZ_bd : ∀ i ω, |Z i ω| ≤ 4 * C₁ * L := fun i ω => by
        have h1 := abs_sub (D_reg i (x i) (center x j i)) (g x j i ω)
        have hDnn : 0 ≤ D_reg i (x i) (center x j i) :=
          le_trans (sq_nonneg _) (by
            have h := regClassicalKL_ge_hellingerSq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub x hx i) (hcen_sub x hx j i)
            rwa [← classicalHellinger_sq_eq] at h)
        have hDle := hD_le i (x i) (hcw_sub x hx i) (center x j i) (hcen_sub x hx j i)
        rw [abs_of_nonneg hDnn] at h1
        linarith [hg_bd x j i ω]
      have hZ_mean : ∀ i, ∫ ω, Z i ω ∂(preg i (x i)) = 0 := by
        intro i
        have hg_int : ∫ ω, g x j i ω ∂(preg i (x i)) = D_reg i (x i) (center x j i) := by
          rw [integral_regClassicalMeasure_eq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub x hx i)
            (g x j i) (hg_meas x j i) (hg_bd x j i)]
          rfl
        have hgi : Integrable (g x j i) (preg i (x i)) :=
          (integrable_const (2 * C₁ * L)).mono' (hg_meas x j i).aestronglyMeasurable
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg_bd x j i ω)
        rw [integral_sub (integrable_const _) hgi, integral_const, smul_eq_mul, Measure.real,
          measure_univ, ENNReal.toReal_one, one_mul, hg_int, sub_self]
      have hZ_var : ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂(preg i (x i)) ≤
          64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by
        have hcoord : ∀ i : Fin n, ∫ ω, Z i ω ^ 2 ∂(preg i (x i)) ≤
            16 * (C₁ * L) ^ 2 * h_reg i (x i) (center x j i) ^ 2 := by
          intro i
          -- `∫ (μ - g)² = ∫ g² - μ² ≤ ∫ g² ≤ 16 (C₁ L)² h_reg²`.
          have hg_int : ∫ ω, g x j i ω ∂(preg i (x i)) = D_reg i (x i) (center x j i) := by
            rw [integral_regClassicalMeasure_eq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub x hx i)
              (g x j i) (hg_meas x j i) (hg_bd x j i)]
            rfl
          have hgi : Integrable (g x j i) (preg i (x i)) :=
            (integrable_const (2 * C₁ * L)).mono' (hg_meas x j i).aestronglyMeasurable
              (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg_bd x j i ω)
          have hg2i : Integrable (fun ω => g x j i ω ^ 2) (preg i (x i)) :=
            (integrable_const ((2 * C₁ * L) ^ 2)).mono' ((hg_meas x j i).pow_const 2).aestronglyMeasurable
              (ae_of_all _ fun ω => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x j i ω) 2)
          have hvar_eq : ∫ ω, Z i ω ^ 2 ∂(preg i (x i)) =
              (∫ ω, g x j i ω ^ 2 ∂(preg i (x i))) - D_reg i (x i) (center x j i) ^ 2 := by
            have hfun : (fun ω => Z i ω ^ 2) =
                fun ω => (D_reg i (x i) (center x j i) ^ 2 - 2 * D_reg i (x i) (center x j i) * g x j i ω) + g x j i ω ^ 2 := by
              funext ω; simp only [Z]; ring
            have hadd1 : ∫ ω, ((D_reg i (x i) (center x j i) ^ 2 - 2 * D_reg i (x i) (center x j i) * g x j i ω) + g x j i ω ^ 2) ∂(preg i (x i)) =
                (∫ ω, (D_reg i (x i) (center x j i) ^ 2 - 2 * D_reg i (x i) (center x j i) * g x j i ω) ∂(preg i (x i))) +
                ∫ ω, g x j i ω ^ 2 ∂(preg i (x i)) :=
              integral_add ((integrable_const _).sub (hgi.const_mul _)) hg2i
            have hsub1 : ∫ ω, (D_reg i (x i) (center x j i) ^ 2 - 2 * D_reg i (x i) (center x j i) * g x j i ω) ∂(preg i (x i)) =
                (∫ _ : Ω, D_reg i (x i) (center x j i) ^ 2 ∂(preg i (x i))) -
                ∫ ω, (2 * D_reg i (x i) (center x j i)) * g x j i ω ∂(preg i (x i)) :=
              integral_sub (integrable_const _) (hgi.const_mul _)
            rw [hfun, hadd1, hsub1, integral_const, smul_eq_mul, Measure.real, measure_univ,
              ENNReal.toReal_one, one_mul, integral_const_mul, hg_int]
            ring
          have hg2_le : ∫ ω, g x j i ω ^ 2 ∂(preg i (x i)) ≤
              16 * (C₁ * L) ^ 2 * h_reg i (x i) (center x j i) ^ 2 := by
            rw [integral_regClassicalMeasure_eq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub x hx i)
              (fun ω => g x j i ω ^ 2) ((hg_meas x j i).pow_const 2) (fun ω => by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x j i ω) 2)]
            have hsm := regClassical_second_moment_le p (hS_ne i) hα_pos hα_lt1.le
              (by nlinarith : 1 ≤ C₁ * L) hlog_α (hlog_card i) (hcw_sub x hx i) (hcen_sub x hx j i)
            rwa [← classicalHellinger_sq_eq] at hsm
          linarith [sq_nonneg (D_reg i (x i) (center x j i))]
        calc
          ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂(preg i (x i))
            ≤ ∑ i : Fin n, 16 * (C₁ * L) ^ 2 * h_reg i (x i) (center x j i) ^ 2 :=
                Finset.sum_le_sum fun i _ => hcoord i
          _ = 16 * (C₁ * L) ^ 2 * wordDistSq h_reg x (center x j) := by
                rw [← Finset.mul_sum]; rfl
          _ ≤ 16 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 :=
                mul_le_mul_of_nonneg_left (hdist_xc x hx j) (by positivity)
          _ ≤ 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by nlinarith [sq_nonneg (C₁ * L), sq_nonneg (treeRadius n s L j.1)]
      have hsub : (E x j)ᶜ ⊆ {ω : Fin n → Ω | W j / 3 ≤ ∑ i : Fin n, Z i (ω i)} := by
        intro ω hω
        have hlt : ∑ i : Fin n, g x j i (ω i) < wordDiv D_reg (center x j) x - W j / 2 := not_le.mp hω
        have hsum_eq : ∑ i : Fin n, Z i (ω i) = wordDiv D_reg (center x j) x - ∑ i : Fin n, g x j i (ω i) := by
          simp only [Z, Finset.sum_sub_distrib, wordDiv]
        have hW_pos : 0 < W j := by positivity
        show W j / 3 ≤ ∑ i : Fin n, Z i (ω i)
        linarith only [hlt, hsum_eq, hW_pos]
      have hmeas_le := ENNReal.toReal_mono
        (measure_ne_top (Measure.pi fun i => preg i (x i)) _) (measure_mono hsub)
      have htail := classical_bernstein_tail (fun i => preg i (x i)) Z hZm
        (by positivity : 0 < 4 * C₁ * L)
        (by positivity : 0 < 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)
        (by positivity : 0 < W j / 3)
        hZ_bd hZ_mean hZ_var
      exact le_trans (le_trans hmeas_le htail) (hbern_le_ε j)
    rw [hcompl]
    calc
      ((Measure.pi fun i => preg i (x i)) (⋃ j : Fin J, (E x j)ᶜ)).toReal
        ≤ (∑ j : Fin J, (Measure.pi fun i => preg i (x i)) (E x j)ᶜ).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top _ _) (measure_iUnion_fintype_le _ _)
      _ = ∑ j : Fin J, ((Measure.pi fun i => preg i (x i)) (E x j)ᶜ).toReal :=
            ENNReal.toReal_sum fun j _ => measure_ne_top _ _
      _ ≤ ∑ _j : Fin J, ε := Finset.sum_le_sum fun j _ => hlevel j
      _ = (J : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Error bound under regularized rival `reg_y` (`y ≠ x`): `≤ ε`.
  have herr2_reg : ∀ x ∈ codeWords, ∀ y ∈ codeWords, y ≠ x →
      ((Measure.pi fun i => preg i (y i)) (A x)).toReal ≤ ε := by
    intro x hx y hy hne
    obtain ⟨j, hcen_eq, hbin_le, hdist_yx, hdist_yc, hsep_W⟩ := hdiv_rival x hx y hy hne.symm
    have hRj_pos : 0 < treeRadius n s L j.1 := lt_trans (by positivity) (hR_gt j)
    -- Mean of `g x j i` under `preg i (y i)` is `D_reg i (y i) (c i) - D_reg i (y i) (x i)`.
    let μ_g : Fin n → ℝ := fun i => D_reg i (y i) (center x j i) - D_reg i (y i) (x i)
    let Z : Fin n → Ω → ℝ := fun i ω => g x j i ω - μ_g i
    have hZm : ∀ i, Measurable (Z i) := fun i => (hg_meas x j i).sub measurable_const
    have hμg_bd : ∀ i, |μ_g i| ≤ 2 * C₁ * L := fun i => by
      have hD1_nn : 0 ≤ D_reg i (y i) (center x j i) :=
        le_trans (sq_nonneg _) (by
          have h := regClassicalKL_ge_hellingerSq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub y hy i) (hcen_sub x hx j i)
          rwa [← classicalHellinger_sq_eq] at h)
      have hD2_nn : 0 ≤ D_reg i (y i) (x i) :=
        le_trans (sq_nonneg _) (by
          have h := regClassicalKL_ge_hellingerSq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub y hy i) (hcw_sub x hx i)
          rwa [← classicalHellinger_sq_eq] at h)
      have hD1_le := hD_le i (y i) (hcw_sub y hy i) (center x j i) (hcen_sub x hx j i)
      have hD2_le := hD_le i (y i) (hcw_sub y hy i) (x i) (hcw_sub x hx i)
      rw [abs_le]; constructor <;> linarith
    have hZ_bd : ∀ i ω, |Z i ω| ≤ 4 * C₁ * L := fun i ω => by
      have := abs_sub (g x j i ω) (μ_g i)
      linarith [hg_bd x j i ω, hμg_bd i]
    have hg_mean_y : ∀ i, ∫ ω, g x j i ω ∂(preg i (y i)) = μ_g i := by
      intro i
      rw [integral_regClassicalMeasure_eq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub y hy i)
        (g x j i) (hg_meas x j i) (hg_bd x j i)]
      haveI := uniformMix_isProbabilityMeasure p (hS_ne i)
      set μ := uniformMix p (S i)
      have h_int_sub : ∀ z ∈ S i, Integrable (fun ω => regClassicalDens p (S i) α (y i) ω *
          (Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α z ω))) μ := by
        intro z _
        refine (integrable_const (((S i).card : ℝ) * (2 * C₁ * L))).mono'
          ((regClassicalDens_measurable p (S i) α (y i)).mul
            ((regClassicalDens_measurable p (S i) α (y i)).log.sub
              (regClassicalDens_measurable p (S i) α z).log)).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            have by' := regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le (y i) ω
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_trans hα_pos.le by'.1)]
            have hd := abs_sub (Real.log (regClassicalDens p (S i) α (y i) ω)) (Real.log (regClassicalDens p (S i) α z ω))
            exact mul_le_mul by'.2 (by linarith [hlog_dens_bd i (y i) ω, hlog_dens_bd i z ω]) (abs_nonneg _) (Nat.cast_nonneg _))
      have hfun : (fun ω => regClassicalDens p (S i) α (y i) ω * g x j i ω) =
          fun ω => regClassicalDens p (S i) α (y i) ω *
            (Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α (center x j i) ω)) -
          regClassicalDens p (S i) α (y i) ω *
            (Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α (x i) ω)) := by
        funext ω; simp only [g]; ring
      rw [hfun, integral_sub (h_int_sub _ (hcen_sub x hx j i)) (h_int_sub _ (hcw_sub x hx i))]
      rfl
    have hZ_mean : ∀ i, ∫ ω, Z i ω ∂(preg i (y i)) = 0 := by
      intro i
      have hgi : Integrable (g x j i) (preg i (y i)) :=
        (integrable_const (2 * C₁ * L)).mono' (hg_meas x j i).aestronglyMeasurable
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg_bd x j i ω)
      rw [integral_sub hgi (integrable_const _), integral_const, smul_eq_mul, Measure.real,
        measure_univ, ENNReal.toReal_one, one_mul, hg_mean_y i, sub_self]
    have hZ_var : ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂(preg i (y i)) ≤
        64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by
      have hcoord : ∀ i : Fin n, ∫ ω, Z i ω ^ 2 ∂(preg i (y i)) ≤
          32 * (C₁ * L) ^ 2 * (h_reg i (y i) (x i) ^ 2 + h_reg i (y i) (center x j i) ^ 2) := by
        intro i
        have hgi : Integrable (g x j i) (preg i (y i)) :=
          (integrable_const (2 * C₁ * L)).mono' (hg_meas x j i).aestronglyMeasurable
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg_bd x j i ω)
        have hg2i : Integrable (fun ω => g x j i ω ^ 2) (preg i (y i)) :=
          (integrable_const ((2 * C₁ * L) ^ 2)).mono' ((hg_meas x j i).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x j i ω) 2)
        have hvar_eq : ∫ ω, Z i ω ^ 2 ∂(preg i (y i)) =
            (∫ ω, g x j i ω ^ 2 ∂(preg i (y i))) - (μ_g i) ^ 2 := by
          have hfun : (fun ω => Z i ω ^ 2) =
              fun ω => (g x j i ω ^ 2 - 2 * μ_g i * g x j i ω) + (μ_g i) ^ 2 := by
            funext ω; simp only [Z]; ring
          have hadd1 : ∫ ω, ((g x j i ω ^ 2 - 2 * μ_g i * g x j i ω) + (μ_g i) ^ 2) ∂(preg i (y i)) =
              (∫ ω, (g x j i ω ^ 2 - 2 * μ_g i * g x j i ω) ∂(preg i (y i))) +
              ∫ _ : Ω, (μ_g i) ^ 2 ∂(preg i (y i)) :=
            integral_add (hg2i.sub (hgi.const_mul _)) (integrable_const _)
          have hsub1 : ∫ ω, (g x j i ω ^ 2 - 2 * μ_g i * g x j i ω) ∂(preg i (y i)) =
              (∫ ω, g x j i ω ^ 2 ∂(preg i (y i))) - ∫ ω, (2 * μ_g i) * g x j i ω ∂(preg i (y i)) :=
            integral_sub hg2i (hgi.const_mul _)
          rw [hfun, hadd1, hsub1, integral_const_mul, hg_mean_y i,
            integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
          ring
        have hg2_le : ∫ ω, g x j i ω ^ 2 ∂(preg i (y i)) ≤
            32 * (C₁ * L) ^ 2 * (h_reg i (y i) (x i) ^ 2 + h_reg i (y i) (center x j i) ^ 2) := by
          rw [integral_regClassicalMeasure_eq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub y hy i)
            (fun ω => g x j i ω ^ 2) ((hg_meas x j i).pow_const 2) (fun ω => by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x j i ω) 2)]
          haveI := uniformMix_isProbabilityMeasure p (hS_ne i)
          set μ := uniformMix p (S i)
          have hint_sq : ∀ z ∈ S i, Integrable (fun ω => regClassicalDens p (S i) α (y i) ω *
              (Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α z ω)) ^ 2) μ := by
            intro z _
            refine (integrable_const (((S i).card : ℝ) * (2 * C₁ * L) ^ 2)).mono'
              ((regClassicalDens_measurable p (S i) α (y i)).mul
                (((regClassicalDens_measurable p (S i) α (y i)).log.sub
                  (regClassicalDens_measurable p (S i) α z).log).pow_const 2)).aestronglyMeasurable
              (ae_of_all _ fun ω => by
                have by' := regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le (y i) ω
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_trans hα_pos.le by'.1) (sq_nonneg _))]
                have hd := abs_sub (Real.log (regClassicalDens p (S i) α (y i) ω)) (Real.log (regClassicalDens p (S i) α z ω))
                have hsq : (Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α z ω)) ^ 2 ≤ (2 * C₁ * L) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hlog_dens_bd i (y i) ω, hlog_dens_bd i z ω]) 2
                exact mul_le_mul by'.2 hsq (sq_nonneg _) (Nat.cast_nonneg _))
          have h1_int := hint_sq (x i) (hcw_sub x hx i)
          have h2_int := hint_sq (center x j i) (hcen_sub x hx j i)
          have hlhs_int : Integrable (fun ω => regClassicalDens p (S i) α (y i) ω * g x j i ω ^ 2) μ :=
            (integrable_const (((S i).card : ℝ) * (2 * C₁ * L) ^ 2)).mono'
              ((regClassicalDens_measurable p (S i) α (y i)).mul ((hg_meas x j i).pow_const 2)).aestronglyMeasurable
              (ae_of_all _ fun ω => by
                have by' := regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le (y i) ω
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_trans hα_pos.le by'.1) (sq_nonneg _))]
                have hsq : g x j i ω ^ 2 ≤ (2 * C₁ * L) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x j i ω) 2
                exact mul_le_mul by'.2 hsq (sq_nonneg _) (Nat.cast_nonneg _))
          have hpt_le : ∫ ω, regClassicalDens p (S i) α (y i) ω * g x j i ω ^ 2 ∂μ ≤
              ∫ ω, (2 * (regClassicalDens p (S i) α (y i) ω *
                  (Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α (x i) ω)) ^ 2) +
                2 * (regClassicalDens p (S i) α (y i) ω *
                  (Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α (center x j i) ω)) ^ 2)) ∂μ :=
            integral_mono hlhs_int ((h1_int.const_mul 2).add (h2_int.const_mul 2)) fun ω => by
              have by' := regClassicalDens_bounds p (hS_ne i) hα_pos.le hα_lt1.le (y i) ω
              have hnn : 0 ≤ regClassicalDens p (S i) α (y i) ω := le_trans hα_pos.le by'.1
              set u := Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α (x i) ω)
              set v := Real.log (regClassicalDens p (S i) α (y i) ω) - Real.log (regClassicalDens p (S i) α (center x j i) ω)
              have hg_eq : g x j i ω = v - u := by simp only [g, u, v]; ring
              rw [hg_eq]
              have hsq : (v - u) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u + v)]
              nlinarith
          rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
            integral_const_mul, integral_const_mul] at hpt_le
          have hsm1 := regClassical_second_moment_le p (hS_ne i) hα_pos hα_lt1.le
            (by nlinarith : 1 ≤ C₁ * L) hlog_α (hlog_card i) (hcw_sub y hy i) (hcw_sub x hx i)
          have hsm2 := regClassical_second_moment_le p (hS_ne i) hα_pos hα_lt1.le
            (by nlinarith : 1 ≤ C₁ * L) hlog_α (hlog_card i) (hcw_sub y hy i) (hcen_sub x hx j i)
          rw [← classicalHellinger_sq_eq] at hsm1 hsm2
          linarith only [hpt_le, hsm1, hsm2]
        linarith only [hvar_eq, hg2_le, sq_nonneg (μ_g i)]
      calc
        ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂(preg i (y i))
          ≤ ∑ i : Fin n, 32 * (C₁ * L) ^ 2 * (h_reg i (y i) (x i) ^ 2 + h_reg i (y i) (center x j i) ^ 2) :=
              Finset.sum_le_sum fun i _ => hcoord i
        _ = 32 * (C₁ * L) ^ 2 * (wordDistSq h_reg y x + wordDistSq h_reg y (center x j)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
        _ ≤ 32 * (C₁ * L) ^ 2 * (treeRadius n s L j.1 ^ 2 + treeRadius n s L j.1 ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hdist_yx hdist_yc) (by positivity)
        _ = 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by ring
    -- Show `A x ⊆ E x j ⊆ {ω | W j / 3 ≤ ∑ i, Z i (ω i)}`.
    have hsub : A x ⊆ {ω : Fin n → Ω | W j / 3 ≤ ∑ i : Fin n, Z i (ω i)} := by
      intro ω hω
      have hωj : ω ∈ E x j := Set.mem_iInter.mp hω j
      have hsum_eq : ∑ i : Fin n, Z i (ω i) = (∑ i : Fin n, g x j i (ω i)) -
          (wordDiv D_reg (center x j) y - wordDiv D_reg x y) := by
        simp only [Z, μ_g, Finset.sum_sub_distrib, wordDiv]
      have hD_yx_ge : W j ≤ wordDiv D_reg x y := by
        calc
          W j ≤ wordDistSq h_reg y x := hsep_W
          _ ≤ wordDiv D_reg x y := Finset.sum_le_sum fun i _ => by
                have h := regClassicalKL_ge_hellingerSq p (hS_ne i) hα_pos hα_lt1.le (hcw_sub y hy i) (hcw_sub x hx i)
                rwa [← classicalHellinger_sq_eq] at h
      have hbin_y : wordDiv D_reg (center x j) y ≤ wordDiv D_reg (center x j) x + 1 := by
        linarith [neg_abs_le (wordDiv D_reg (center x j) x - wordDiv D_reg (center x j) y), hbin_le]
      have hW_ge6 : 6 ≤ W j := by
        have hgt := hR_gt j
        have hL11 : (100 : ℝ) ≤ L ^ 11 := by
          have : (100 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL_ge100 11
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 100) 10]
        have hW_gt : 2 * L ^ 11 * s < W j := by
          simp only [W]
          calc
            2 * L ^ 11 * s = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by
              have : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
              calc
                2 * L ^ 11 * s = 2 * L ^ 11 * (Real.sqrt s * Real.sqrt s) := by rw [this]
                _ = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by ring
            _ < L ^ 3 * Real.sqrt s * treeRadius n s L j.1 := mul_lt_mul_of_pos_left hgt (by positivity)
        nlinarith
      change wordDiv D_reg (center x j) x - W j / 2 ≤ ∑ i : Fin n, g x j i (ω i) at hωj
      show W j / 3 ≤ ∑ i : Fin n, Z i (ω i)
      linarith
    have hmeas_le := ENNReal.toReal_mono
      (measure_ne_top (Measure.pi fun i => preg i (y i)) _) (measure_mono hsub)
    have htail := classical_bernstein_tail (fun i => preg i (y i)) Z hZm
      (by positivity : 0 < 4 * C₁ * L)
      (by positivity : 0 < 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)
      (by positivity : 0 < W j / 3)
      hZ_bd hZ_mean hZ_var
    exact le_trans (le_trans hmeas_le htail) (hbern_le_ε j)
  -- Final numerical bound: `(J : ℝ) * ε * exp (2 * s / m^3) ≤ exp (-s - η)`.
  have hfinal_err : ((1 - α) ^ n)⁻¹ * ((J : ℝ) * ε) ≤ Real.exp (-s - η) := by
    have htr := transfer_factor_le_exp hs_pos hm_ge_e10
    have hJ_le_L : (J : ℝ) ≤ L := by
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : Real.log L / Real.log 2 ≤ 2 * Real.log L := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        nlinarith [Real.log_nonneg (by linarith : 1 ≤ L), hlog2]
      have h2 : Real.log L ≤ L / 4 := by
        have := log_le_two_sqrt (by linarith : 1 ≤ L)
        have hsq : 8 ≤ Real.sqrt L := by
          have h := Real.sqrt_le_sqrt (show (64 : ℝ) ≤ L by linarith)
          rwa [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
        nlinarith [Real.mul_self_sqrt hL_pos.le]
      linarith
    have hJ_exp : (J : ℝ) ≤ Real.exp L := le_trans hJ_le_L (by linarith [Real.add_one_le_exp L])
    have hm3_ge2 : 2 ≤ m ^ 3 := by
      have : (2 : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) hm_ge2 3
      linarith
    have h2sm3 : 2 * s / m ^ 3 ≤ s := by
      rw [div_le_iff₀ (pow_pos hm_pos 3)]; nlinarith
    calc
      ((1 - α) ^ n)⁻¹ * ((J : ℝ) * ε)
        ≤ Real.exp (2 * s / m ^ 3) * (Real.exp L * ε) :=
            mul_le_mul htr (mul_le_mul_of_nonneg_right hJ_exp (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * s / m ^ 3 + L - L ^ 4 * s / (2304 * C₁ ^ 2)) := by
            simp only [ε]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-s - η) := by
            apply Real.exp_le_exp.mpr
            -- Need `2 s + L + η ≤ L^4 * s / (2304 * C₁^2)`.
            -- Since `10000 * C₁^2 ≤ L`, `L^4 / (2304 * C₁^2) ≥ 4 * L^3 ≥ 4 * L` and `s ≥ 1`.
            have hL4 : 4 * L * s ≤ L ^ 4 * s / (2304 * C₁ ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              have h1 : 4 * 2304 * C₁ ^ 2 ≤ L := by linarith
              have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ (by linarith)
              have h2 : 4 * 2304 * C₁ ^ 2 * L ≤ L ^ 4 := by
                calc
                  4 * 2304 * C₁ ^ 2 * L ≤ L * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
                  _ = L ^ 2 := by ring
                  _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
              nlinarith
            nlinarith
  -- Package into a `ClassicalSetIdCode` indexed by `Fin codeWords.card`!
  let e := codeWords.equivFin
  let C : ClassicalSetIdCode p n codeWords.card (Real.exp (-s - η)) (Real.exp (-s - η)) :=
    { code := fun k => (e.symm k).1
      accept := fun k => A (e.symm k).1
      accept_measurable := fun k => hA_meas (e.symm k).1
      err1 := fun k => by
        have htr := classical_pi_transfer p S hS_ne hα_pos.le hα_lt1 (e.symm k).1 (A (e.symm k).1)ᶜ
        have hreg := herr1_reg (e.symm k).1 (e.symm k).2
        exact le_trans htr (le_trans (mul_le_mul_of_nonneg_left hreg (by positivity)) hfinal_err)
      err2 := fun k l hne => by
        have htr := classical_pi_transfer p S hS_ne hα_pos.le hα_lt1 (e.symm l).1 (A (e.symm k).1)
        have hne_w : (e.symm l).1 ≠ (e.symm k).1 := fun heq => hne (e.symm.injective (Subtype.ext heq))
        have hreg := herr2_reg (e.symm k).1 (e.symm k).2 (e.symm l).1 (e.symm l).2 hne_w
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        have hreg' : ((Measure.pi fun i => preg i ((e.symm l).1 i)) (A (e.symm k).1)).toReal ≤ (J : ℝ) * ε :=
          le_trans hreg (le_mul_of_one_le_left (Real.exp_pos _).le hJ1)
        exact le_trans htr (le_trans (mul_le_mul_of_nonneg_left hreg' (by positivity)) hfinal_err) }
  exact ⟨codeWords.card, C, Finset.card_pos.mpr hcw_ne,
    fun k i => hcw_sub (e.symm k).1 (e.symm k).2 i, hlog_ret⟩

end ClassicalAchievability

end InfoTheory.PaperProofs.IdentificationEntropy
