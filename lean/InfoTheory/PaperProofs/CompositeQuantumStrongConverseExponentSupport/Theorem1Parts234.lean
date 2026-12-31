import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem1Polar

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Auxiliary Bounds on `dAlphaN`, `phiN`, and Monotonicity of `measuredRenyiExp` -/

/-- For `1 < α₁ ≤ α₂`, `p ≥ 0`, `q > 0`, and probability distributions `(p_j), (q_j)` (with `∑ p_j = 1`),
`t₁ D_{α₁}^M(ρ ‖ σ) ≤ t₂ D_{α₂}^M(ρ ‖ σ)`, i.e., `(measuredRenyiExp α₁ ρ σ)^(1 / α₁) ≤ (measuredRenyiExp α₂ ρ σ)^(1 / α₂)`.
Even simpler: by `theorem1_part1_polar_saddle`, for any `0 < t₁ < t₂ < 1` and `ω ∈ B^∘`,
`trReal ρ (ω^{t₁}) ≤ trReal ρ (ω^{t₂})`? Wait: `ω` can have eigenvalues `< 1`!
So use Jensen on `(∑ p_j^α q_j^(1-α))^(1/(α-1))`? No! `t = (α - 1)/α` is increasing in `α`, AND
`D_α^M(ρ ‖ σ)` is non-decreasing in `α > 1`, so `t D_α^M` is non-decreasing in `t`!
Let's prove directly: for `1 < α₁ ≤ α₂`, `ρ ∈ DensitySet D`, `σ ∈ SubNormSet D`,
`measuredRenyiExp α₁ ρ σ ≤ (measuredRenyiExp α₂ ρ σ)^((α₁ - 1) / (α₂ - 1))` (using Hölder/Jensen on `∑ p_j (p_j / q_j)^(α - 1)`!). -/
lemma measuredRenyiExp_mono_alpha {D : ℕ} {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₁₂ : α₁ ≤ α₂)
    {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ ∈ DensitySet D) (hσ : σ ∈ SubNormSet D)
    {M : ℝ} (hM_pos : 0 < M) (hM : measuredRenyiExp α₂ ρ σ ≤ (M : EReal)) :
    measuredRenyiExp α₁ ρ σ ≤ ((M ^ ((α₁ - 1) / (α₂ - 1)) : ℝ) : EReal) := by
  have hα₂ : 1 < α₂ := lt_of_lt_of_le hα₁ hα₁₂
  have hα₁1 : 0 < α₁ - 1 := by linarith
  have hα₂1 : 0 < α₂ - 1 := by linarith
  set r : ℝ := (α₁ - 1) / (α₂ - 1)
  have hr0 : 0 < r := div_pos hα₁1 hα₂1
  have hr1 : r ≤ 1 := (div_le_one hα₂1).mpr (by linarith)
  refine iSup_le fun m => iSup_le fun P => iSup_le fun hP => ?_
  have hP2 : ∑ j : Fin m, renyiTerm α₂ (trReal (P j) ρ) (trReal (P j) σ) ≤ (M : EReal) :=
    le_trans (le_measuredRenyiExp hP) hM
  -- Every term with p_j > 0 must have q_j > 0 (else LHS = ⊤ ≤ M, contradiction).
  have hsing : ∀ j : Fin m, 0 < trReal (P j) ρ → 0 < trReal (P j) σ := by
    intro j hp
    by_contra hq
    have htop : renyiTerm α₂ (trReal (P j) ρ) (trReal (P j) σ) = ⊤ := by
      unfold renyiTerm; simp [not_le.mpr hp, not_lt.mp hq]
    have hsum_top : ∑ k : Fin m, renyiTerm α₂ (trReal (P k) ρ) (trReal (P k) σ) = ⊤ := by
      rw [eq_top_iff, ← htop]
      refine Finset.single_le_sum (f := fun k => renyiTerm α₂ (trReal (P k) ρ) (trReal (P k) σ))
        (fun k _ => ?_) (Finset.mem_univ j)
      unfold renyiTerm; split_ifs with h1 h2
      · exact le_rfl
      · exact le_top
      · push Not at h1 h2; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)
    rw [hsum_top] at hP2
    exact absurd hP2 (not_le.mpr (EReal.coe_lt_top M))
  -- Rewrite both sums in ℝ!
  let p : Fin m → ℝ := fun j => trReal (P j) ρ
  let q : Fin m → ℝ := fun j => trReal (P j) σ
  have hp_nn : ∀ j, 0 ≤ p j := fun j => trReal_nonneg (hP.1 j) hρ.1
  have hq_nn : ∀ j, 0 ≤ q j := fun j => trReal_nonneg (hP.1 j) hσ.1
  have hp_sum : ∑ j : Fin m, p j = 1 := by
    simp only [p, trReal, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP.2,
      Matrix.one_mul, hρ.2, Complex.one_re]
  have hsum_eq : ∀ α : ℝ, 1 < α →
      ∑ j : Fin m, renyiTerm α (p j) (q j) =
        ((∑ j : Fin m, if p j ≤ 0 then 0 else (p j) ^ α * (q j) ^ (1 - α) : ℝ) : EReal) := by
    intro α _
    rw [ereal_coe_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold renyiTerm
    by_cases hp0 : p j ≤ 0
    · simp [hp0]
    · push Not at hp0
      have hq0 : 0 < q j := hsing j hp0
      simp [not_le.mpr hp0, not_le.mpr hq0]
  rw [hsum_eq α₁ hα₁]
  rw [hsum_eq α₂ hα₂, EReal.coe_le_coe_iff] at hP2
  rw [EReal.coe_le_coe_iff]
  -- Apply concave Jensen (or Hölder with 1/r and 1/(1-r)) to ∑ p_j * ((p_j / q_j)^(α₂ - 1))^r ≤ (∑ p_j * (p_j / q_j)^(α₂ - 1))^r!
  rcases eq_or_lt_of_le hr1 with hr_eq | hr_lt
  · have hα_eq : α₁ = α₂ := by
      have : (α₁ - 1) / (α₂ - 1) = 1 := hr_eq
      rw [div_eq_one_iff_eq hα₂1.ne'] at this; linarith
    subst hα_eq; simpa [hr_eq] using hP2
  · -- Strict r ∈ (0, 1): by Young's inequality for x = (p_j / q_j)^(α₂ - 1) / M,
    -- x^r ≤ r * x + (1 - r) * 1!
    have hterm : ∀ j : Fin m,
        (if p j ≤ 0 then 0 else (p j) ^ α₁ * (q j) ^ (1 - α₁)) ≤
          M ^ r * (r * ((if p j ≤ 0 then 0 else (p j) ^ α₂ * (q j) ^ (1 - α₂)) / M) + (1 - r) * p j) := by
      intro j
      by_cases hp0 : p j ≤ 0
      · have hpz : p j = 0 := le_antisymm hp0 (hp_nn j)
        simp [hpz]
      · push Not at hp0
        have hq0 : 0 < q j := hsing j hp0
        simp only [not_le.mpr hp0, ↓reduceIte]
        set x : ℝ := ((p j / q j) ^ (α₂ - 1)) / M
        have hx_pos : 0 < x := div_pos (Real.rpow_pos_of_pos (div_pos hp0 hq0) _) hM_pos
        -- Elementary Young: x^r ≤ r * x + (1 - r) for x > 0, r ∈ (0, 1):
        -- Follows from log(x^r) = r * log(x) ≤ log(r * x + (1 - r)) or Real.geom_mean_le_arith_mean2_weighted!
        have hgm := Real.geom_mean_le_arith_mean2_weighted hr0.le (by linarith : 0 ≤ 1 - r)
          hx_pos.le zero_le_one (by ring)
        rw [Real.one_rpow, mul_one, mul_one] at hgm
        have hLHS : (p j) ^ α₁ * (q j) ^ (1 - α₁) = M ^ r * p j * x ^ r := by
          simp only [x]
          rw [Real.div_rpow (Real.rpow_nonneg (div_nonneg hp0.le hq0.le) _) hM_pos.le,
            ← Real.rpow_mul (div_nonneg hp0.le hq0.le),
            show (α₂ - 1) * r = α₁ - 1 by simp only [r]; field_simp [hα₂1.ne'],
            Real.div_rpow hp0.le hq0.le]
          have hM_ne : M ^ r ≠ 0 := (Real.rpow_pos_of_pos hM_pos r).ne'
          field_simp [hM_ne]
          have h1 : p j * (p j) ^ (α₁ - 1) = (p j) ^ α₁ := by
            conv_lhs => arg 1; rw [← Real.rpow_one (p j)]
            rw [← Real.rpow_add hp0]; congr 1; ring
          have h2 : (q j) ^ (1 - α₁) * (q j) ^ (α₁ - 1) = 1 := by
            rw [← Real.rpow_add hq0, show (1 - α₁) + (α₁ - 1) = 0 by ring, Real.rpow_zero]
          have hq_ne : (q j) ^ (α₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
          rw [← h1]
          calc p j * (p j) ^ (α₁ - 1) * (q j) ^ (1 - α₁) * (q j) ^ (α₁ - 1)
              = p j * (p j) ^ (α₁ - 1) * ((q j) ^ (1 - α₁) * (q j) ^ (α₁ - 1)) := by ring
            _ = p j * (p j) ^ (α₁ - 1) := by rw [h2, mul_one]
        have hRHS : p j * x = ((p j) ^ α₂ * (q j) ^ (1 - α₂)) / M := by
          simp only [x]
          rw [← mul_div_assoc]
          congr 1
          rw [Real.div_rpow hp0.le hq0.le, ← mul_div_assoc]
          have h1 : p j * (p j) ^ (α₂ - 1) = (p j) ^ α₂ := by
            conv_lhs => arg 1; rw [← Real.rpow_one (p j)]
            rw [← Real.rpow_add hp0]; congr 1; ring
          rw [h1, div_eq_mul_inv, ← Real.rpow_neg hq0.le, neg_sub]
        have hmul := mul_le_mul_of_nonneg_left hgm (mul_nonneg (Real.rpow_nonneg hM_pos.le r) hp0.le)
        rw [← hLHS] at hmul
        calc (p j) ^ α₁ * (q j) ^ (1 - α₁)
            ≤ M ^ r * p j * (r * x + (1 - r)) := hmul
          _ = M ^ r * (r * (p j * x) + (1 - r) * p j) := by ring
          _ = M ^ r * (r * (((p j) ^ α₂ * (q j) ^ (1 - α₂)) / M) + (1 - r) * p j) := by rw [hRHS]
    calc ∑ j : Fin m, (if p j ≤ 0 then 0 else (p j) ^ α₁ * (q j) ^ (1 - α₁))
        ≤ ∑ j : Fin m, M ^ r * (r * ((if p j ≤ 0 then 0 else (p j) ^ α₂ * (q j) ^ (1 - α₂)) / M) + (1 - r) * p j) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = M ^ r * (r * ((∑ j : Fin m, if p j ≤ 0 then 0 else (p j) ^ α₂ * (q j) ^ (1 - α₂)) / M) +
            (1 - r) * ∑ j : Fin m, p j) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
            ← Finset.mul_sum]
      _ ≤ M ^ r * (r * (M / M) + (1 - r) * 1) := by
          rw [hp_sum]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM_pos.le r)
          have hdiv : (∑ j : Fin m, if p j ≤ 0 then 0 else (p j) ^ α₂ * (q j) ^ (1 - α₂)) / M ≤ M / M :=
            div_le_div_of_nonneg_right hP2 hM_pos.le
          nlinarith
      _ = M ^ r := by rw [div_self hM_pos.ne']; ring

/-- Helper: the `EReal` infimum `⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ` lies in
`[1, exp(n c₀ (α - 1))]`, so it is finite and positive! -/
lemma sandwichedRenyiExp_inf_bounds {D n : ℕ} {c₀ α : ℝ}
    (h : BlockHypothesis D n c₀) (hα : 1 < α) :
    (1 : EReal) ≤ (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ) ∧
    (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ) ≤
      ((Real.exp ((n : ℝ) * c₀ * (α - 1)) : ℝ) : EReal) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set t := (α - 1) / α
  have ht0 : 0 < t := div_pos hα1 hα0
  have ht1 : t < 1 := by simp only [t]; rw [div_lt_one hα0]; linarith
  constructor
  · -- Lower bound ≥ 1 via measuredRenyiExp ≥ 1 (testing trivial 1-outcome POVM ![1]).
    refine le_iInf₂ fun ρ hρ => le_iInf₂ fun σ hσ => ?_
    refine le_trans ?_ (measuredRenyiExp_le_sandwichedRenyiExp hα (h.hA_sub hρ) (h.hB_sub hσ))
    let M1 : Fin 1 → Matrix (Fin D) (Fin D) ℂ := fun _ => 1
    have hM1 : IsPOVM M1 := ⟨fun _ => Matrix.PosSemidef.one, by simp [M1]⟩
    refine le_trans ?_ (le_measuredRenyiExp hM1)
    rw [Fin.sum_univ_one]
    have hp1 : trReal (M1 0) ρ = 1 := by simp [M1, trReal, (h.hA_sub hρ).2]
    have hq_le1 : trReal (M1 0) σ ≤ 1 := by
      simp only [M1, trReal, Matrix.one_mul]; exact (h.hB_sub hσ).2
    have hq_nn : 0 ≤ trReal (M1 0) σ := trReal_nonneg Matrix.PosSemidef.one (h.hB_sub hσ).1
    unfold renyiTerm
    rw [hp1]
    simp only [not_le.mpr zero_lt_one, ↓reduceIte]
    split_ifs with hq0
    · exact le_top
    · push Not at hq0
      rw [← EReal.coe_one, EReal.coe_le_coe_iff, Real.one_rpow, one_mul]
      have h1 := Real.rpow_le_rpow_of_nonpos hq0 hq_le1 (by linarith : 1 - α ≤ 0)
      rwa [Real.one_rpow] at h1
  · -- Upper bound ≤ exp(n c₀ (α - 1)) by testing σ = h.σ_ref ≥ exp(-n c₀) • 1!
    obtain ⟨ρ₀, hρ₀⟩ := h.hA_ne
    refine iInf₂_le_of_le ρ₀ hρ₀ (iInf₂_le_of_le h.σ_ref h.hσ_mem ?_)
    have hsupp := suppIncluded_of_posDef h.hD ρ₀ h.σ_ref_posDef
    have hsand : sandwichedRenyiExp α ρ₀ h.σ_ref =
        (((matRpow (matRpow h.σ_ref (-t / 2) * ρ₀ * matRpow h.σ_ref (-t / 2)) α).trace.re : ℝ) : EReal) := by
      simp [sandwichedRenyiExp, hsupp, t]
    rw [hsand, EReal.coe_le_coe_iff]
    -- Since exp(-n c₀) • 1 ≤ σ_ref, σ_ref^{-1} ≤ exp(n c₀) • 1, so σ_ref^{-t} ≤ exp(n c₀ t) • 1!
    set c : ℝ := Real.exp (-(n : ℝ) * c₀)
    have hc_pos : 0 < c := Real.exp_pos _
    have hinv : matRpow h.σ_ref (-1) ≤ ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have h1 := matRpow_neg_one_anti (posDef_smul_one hc_pos) h.σ_ref_posDef h.hσ_lb
      have hsm : matRpow ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) (-1) = ((c⁻¹ : ℝ) : ℂ) • 1 := by
        have hpd := posDef_smul_one (d := D) hc_pos
        have hmul : (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) * ((c : ℂ) • 1) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul, Matrix.one_mul]
        have hmul2 : ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) * matRpow ((c : ℂ) • 1) (-1) = 1 := by
          conv_lhs => arg 1; rw [← matRpow_one hpd.posSemidef]
          rw [matRpow_add hpd.isHermitian, add_neg_cancel, matRpow_zero_mul hpd]
        calc matRpow ((c : ℂ) • 1) (-1) = 1 * matRpow ((c : ℂ) • 1) (-1) := (Matrix.one_mul _).symm
          _ = ((((c⁻¹ : ℝ) : ℂ) • 1) * ((c : ℂ) • 1)) * matRpow ((c : ℂ) • 1) (-1) := by rw [hmul]
          _ = ((c⁻¹ : ℝ) : ℂ) • 1 := by rw [Matrix.mul_assoc, hmul2, Matrix.mul_one]
      rwa [hsm] at h1
    have hpow : matRpow h.σ_ref (-t) ≤ (((c⁻¹) ^ t : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have h1 := loewner_heinz (matRpow_posSemidef h.σ_ref (-1))
        (posSemidef_smul_real Matrix.PosSemidef.one (inv_nonneg.mpr hc_pos.le)) hinv ht0 ht1
      rw [matRpow_neg_one_rpow h.σ_ref_posDef ht0 ht1,
        matRpow_smul Matrix.PosSemidef.one (inv_pos.mpr hc_pos) ht0 ht1, matRpow_one_matrix t] at h1
      exact h1
    -- Cycle to ρ₀^{1/2} σ_ref^{-t} ρ₀^{1/2} ≤ (c⁻¹)^t • ρ₀!
    have hρ12 := matRpow_isHermitian ρ₀ (1 / 2)
    have hρ12_sq : matRpow ρ₀ (1 / 2) * matRpow ρ₀ (1 / 2) = ρ₀ := by
      rw [matRpow_add (h.hA_sub hρ₀).1.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        matRpow_one (h.hA_sub hρ₀).1]
    set M := matRpow h.σ_ref (-t / 2) * matRpow ρ₀ (1 / 2)
    have hM1 : M * Mᴴ = matRpow h.σ_ref (-t / 2) * ρ₀ * matRpow h.σ_ref (-t / 2) := by
      simp only [M, Matrix.conjTranspose_mul, hρ12.eq, (matRpow_isHermitian h.σ_ref (-t / 2)).eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matRpow ρ₀ (1 / 2)) (matRpow ρ₀ (1 / 2)), hρ12_sq]
    have hM2 : Mᴴ * M = matRpow ρ₀ (1 / 2) * matRpow h.σ_ref (-t) * matRpow ρ₀ (1 / 2) := by
      simp only [M, Matrix.conjTranspose_mul, hρ12.eq, (matRpow_isHermitian h.σ_ref (-t / 2)).eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matRpow h.σ_ref (-t / 2)) (matRpow h.σ_ref (-t / 2)),
        matRpow_add h.σ_ref_posDef.isHermitian, show -t / 2 + -t / 2 = -t by ring]
    rw [← hM1, ← trace_matRpow_conjTranspose_mul_self M hα0, hM2]
    have hconj : matRpow ρ₀ (1 / 2) * matRpow h.σ_ref (-t) * matRpow ρ₀ (1 / 2) ≤
        (((c⁻¹) ^ t : ℝ) : ℂ) • ρ₀ := by
      rw [Matrix.le_iff]
      have hdiff : (((c⁻¹) ^ t : ℝ) : ℂ) • ρ₀ - matRpow ρ₀ (1 / 2) * matRpow h.σ_ref (-t) * matRpow ρ₀ (1 / 2) =
          (matRpow ρ₀ (1 / 2))ᴴ * ((((c⁻¹) ^ t : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) -
            matRpow h.σ_ref (-t)) * matRpow ρ₀ (1 / 2) := by
        rw [hρ12.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hρ12_sq]
      rw [hdiff]
      exact (Matrix.le_iff.mp hpow).conjTranspose_mul_mul_same (matRpow ρ₀ (1 / 2))
    have hA1 : (matRpow ρ₀ (1 / 2) * matRpow h.σ_ref (-t) * matRpow ρ₀ (1 / 2)).PosSemidef := by
      have h1 := (matRpow_posSemidef h.σ_ref (-t)).conjTranspose_mul_mul_same (matRpow ρ₀ (1 / 2))
      rwa [hρ12.eq] at h1
    have hmono := trace_matRpow_mono hA1 (posSemidef_smul_real (h.hA_sub hρ₀).1 (Real.rpow_nonneg (inv_nonneg.mpr hc_pos.le) t)) hconj hα0
    -- And Tr((d • ρ₀)^α) = d^α * Tr(ρ₀^α) ≤ d^α * Tr(ρ₀) = d^α = exp(n c₀ (α - 1))!
    have hρ₀_le : (matRpow ((((c⁻¹) ^ t : ℝ) : ℂ) • ρ₀) α).trace.re ≤ Real.exp ((n : ℝ) * c₀ * (α - 1)) := by
      set d_sc : ℝ := (c⁻¹) ^ t
      have hd_pos : 0 < d_sc := Real.rpow_pos_of_pos (inv_pos.mpr hc_pos) t
      have hd_pow : d_sc ^ α = Real.exp ((n : ℝ) * c₀ * (α - 1)) := by
        simp only [d_sc, c]
        rw [← Real.rpow_mul (inv_nonneg.mpr (Real.exp_pos _).le),
          show t * α = α - 1 by simp only [t]; field_simp [hα0.ne'],
          ← Real.exp_neg, neg_mul, neg_neg, ← Real.exp_mul]
      set W : Matrix (Fin D) (Fin D) ℂ := ↑(h.hA_sub hρ₀).1.isHermitian.eigenvectorUnitary
      have hWW : W * star W = 1 := Unitary.coe_mul_star_self (h.hA_sub hρ₀).1.isHermitian.eigenvectorUnitary
      have hWstarW : star W * W = 1 := Unitary.coe_star_mul_self (h.hA_sub hρ₀).1.isHermitian.eigenvectorUnitary
      have hρs : ((d_sc : ℝ) : ℂ) • ρ₀ =
          W * Matrix.diagonal (fun i => ((d_sc * (h.hA_sub hρ₀).1.isHermitian.eigenvalues i : ℝ) : ℂ)) * star W := by
        have h1 : ρ₀ = W * Matrix.diagonal (fun i => ((h.hA_sub hρ₀).1.isHermitian.eigenvalues i : ℂ)) * star W := by
          simpa [W, Unitary.conjStarAlgAut_apply, Function.comp_def] using (h.hA_sub hρ₀).1.isHermitian.spectral_theorem
        conv_lhs => rw [h1]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [matRpow_eq_of_unitary_diag hWW hWstarW _ hρs α, Matrix.trace_mul_cycle, hWstarW,
        Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      have hsum_eig : ∑ i : Fin D, (h.hA_sub hρ₀).1.isHermitian.eigenvalues i = 1 := by
        have ht := (h.hA_sub hρ₀).1.isHermitian.trace_eq_sum_eigenvalues
        have hre := congrArg Complex.re ht
        have htr1 : ρ₀.trace.re = 1 := by rw [(h.hA_sub hρ₀).2]; simp
        rw [htr1, Complex.re_sum] at hre
        simpa using hre.symm
      have hle_sum : ∑ i : Fin D,
          (if d_sc * (h.hA_sub hρ₀).1.isHermitian.eigenvalues i ≤ 0 then 0
           else (d_sc * (h.hA_sub hρ₀).1.isHermitian.eigenvalues i) ^ α) ≤
          d_sc ^ α * ∑ i : Fin D, (h.hA_sub hρ₀).1.isHermitian.eigenvalues i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have he_nn := (h.hA_sub hρ₀).1.eigenvalues_nonneg i
        have he_le1 : (h.hA_sub hρ₀).1.isHermitian.eigenvalues i ≤ 1 := by
          rw [← hsum_eig]
          exact Finset.single_le_sum (fun j _ => (h.hA_sub hρ₀).1.eigenvalues_nonneg j) (Finset.mem_univ i)
        split_ifs with hle
        · exact mul_nonneg (Real.rpow_nonneg hd_pos.le α) he_nn
        · push Not at hle
          have he_pos : 0 < (h.hA_sub hρ₀).1.isHermitian.eigenvalues i := by
            by_contra h0; push Not at h0; nlinarith
          rw [Real.mul_rpow hd_pos.le he_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd_pos.le α)
          have h1 := Real.rpow_le_rpow_of_exponent_ge he_pos he_le1 hα.le
          rwa [Real.rpow_one] at h1
      simpa [hsum_eig, hd_pow] using hle_sum
    exact le_trans hmono hρ₀_le

/-! ### 2. Theorem 1(2): Uniform Sandwiched–Measured Equivalence and Lipschitzness -/

/-- **Theorem 1(2) (Uniform sandwiched–measured equivalence and Lipschitzness)**:
for every `t ∈ (0, 1)`,
`Φ_n(t) ≤ t * d_{1/(1-t), n} ≤ Φ_n(t) + log(4 * v_n) / n`,
and `Φ_n` is non-decreasing and `c₀`-Lipschitz on `(0, 1)`. -/
theorem theorem1_part2_sand_meas_lip {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      phiN h t ≤ t * dAlphaN h (1 / (1 - t)) ∧
      t * dAlphaN h (1 / (1 - t)) ≤ phiN h t + Real.log (4 * (v_n n c₀ : ℝ)) / (n : ℝ)) ∧
    (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, t₁ < t₂ →
      0 ≤ phiN h t₂ - phiN h t₁ ∧ phiN h t₂ - phiN h t₁ ≤ c₀ * (t₂ - t₁)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.hn
  constructor
  · intro t ht
    set α : ℝ := 1 / (1 - t)
    have hα : 1 < α := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    have ht_eq : (α - 1) / α = t := by
      simp only [α]; field_simp [(by linarith [ht.2] : 1 - t ≠ 0)]; ring
    set S : ℝ := sSup ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B)
    obtain ⟨hS_ge1, _, _⟩ := polarObj_bounds h ht.1 ht.2
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
    set Q : EReal := ⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ
    obtain ⟨hQ_ge1, hQ_le_exp⟩ := sandwichedRenyiExp_inf_bounds h hα
    have hQ_ne_top : Q ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hQ_le_exp (EReal.coe_lt_top _))
    have hQ_ne_bot : Q ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ_ge1)
    have hQ_coe : (Q.toReal : EReal) = Q := EReal.coe_toReal hQ_ne_top hQ_ne_bot
    have hQ_ge1_real : 1 ≤ Q.toReal := by
      rw [← EReal.coe_le_coe_iff, hQ_coe]; exact hQ_ge1
    have hQ_pos : 0 < Q.toReal := lt_of_lt_of_le zero_lt_one hQ_ge1_real
    have htd : t * dAlphaN h α = (1 / ((n : ℝ) * α)) * Real.log Q.toReal := by
      simp only [dAlphaN, Q]
      have : t * (1 / ((n : ℝ) * (α - 1))) = 1 / ((n : ℝ) * α) := by
        rw [← ht_eq]; field_simp [hn_pos.ne', hα0.ne', hα1.ne']
      rw [← mul_assoc, this]
    -- Part (a): Φ_n(t) ≤ t * dAlphaN h α
    have hpart_a : phiN h t ≤ t * dAlphaN h α := by
      have h1 : ((S ^ α : ℝ) : EReal) ≤ Q := by
        dsimp only [S]
        rw [← ht_eq, ← theorem1_part1_polar_saddle h hα]
        refine le_iInf₂ fun ρ hρ => le_iInf₂ fun σ hσ => ?_
        exact iInf₂_le_of_le ρ hρ (iInf₂_le_of_le σ hσ
          (measuredRenyiExp_le_sandwichedRenyiExp hα (h.hA_sub hρ) (h.hB_sub hσ)))
      rw [← hQ_coe, EReal.coe_le_coe_iff] at h1
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hS_pos α) h1
      rw [Real.log_rpow hS_pos] at hlog
      rw [htd, phiN]
      have hdiv := div_le_div_of_nonneg_right hlog (mul_pos hn_pos hα0).le
      have hL : α * Real.log S / ((n : ℝ) * α) = 1 / (n : ℝ) * Real.log S := by
        field_simp [hn_pos.ne', hα0.ne']
      have hR : Real.log Q.toReal / ((n : ℝ) * α) = 1 / ((n : ℝ) * α) * Real.log Q.toReal := by ring
      linarith
    -- Part (b): t * dAlphaN h α ≤ Φ_n(t) + log(4 * v_n) / n
    have hpart_b : t * dAlphaN h α ≤ phiN h t + Real.log (4 * (v_n n c₀ : ℝ)) / (n : ℝ) := by
      have h2 : Q ≤ ((((4 : ℝ) ^ t * (v_n n c₀ : ℝ)) ^ α : ℝ) : EReal) * ((S ^ α : ℝ) : EReal) := by
        have hS_eq : ((S ^ α : ℝ) : EReal) = ⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, measuredRenyiExp α ρ σ := by
          dsimp only [S]; rw [← ht_eq, ← theorem1_part1_polar_saddle h hα]
        rw [hS_eq]
        have hcoef_nn : (0 : EReal) ≤ ((((4 : ℝ) ^ t * (v_n n c₀ : ℝ)) ^ α : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (by positivity)
        -- For every ρ ∈ A, σ ∈ B, Q ≤ sandwichedRenyiExp α ρ σ' ≤ C * measuredRenyiExp α ρ σ!
        suffices hpair : ∀ ρ ∈ h.A, ∀ σ ∈ h.B,
            Q ≤ ((((4 : ℝ) ^ t * (v_n n c₀ : ℝ)) ^ α : ℝ) : EReal) * measuredRenyiExp α ρ σ by
          set c_fac : ℝ := ((4 : ℝ) ^ t * (v_n n c₀ : ℝ)) ^ α
          have hpos_c : 0 < c_fac := by
            have hv_pos : (0 : ℝ) < v_n n c₀ := by simp only [v_n]; positivity
            positivity
          have hc_inv : (c_fac : EReal) * ((c_fac⁻¹ : ℝ) : EReal) = 1 := by
            rw [← EReal.coe_mul, mul_inv_cancel₀ hpos_c.ne', EReal.coe_one]
          have hinv_le : Q * ((c_fac⁻¹ : ℝ) : EReal) ≤
              ⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, measuredRenyiExp α ρ σ := by
            refine le_iInf₂ fun ρ hρ => le_iInf₂ fun σ hσ => ?_
            have hp := hpair ρ hρ σ hσ
            have hinv_pos : (0 : EReal) ≤ ((c_fac⁻¹ : ℝ) : EReal) :=
              EReal.coe_nonneg.mpr (inv_nonneg.mpr hpos_c.le)
            calc Q * ((c_fac⁻¹ : ℝ) : EReal)
                ≤ ((c_fac : EReal) * measuredRenyiExp α ρ σ) * ((c_fac⁻¹ : ℝ) : EReal) :=
                  mul_le_mul_of_nonneg_right hp hinv_pos
              _ = ((c_fac : EReal) * ((c_fac⁻¹ : ℝ) : EReal)) * measuredRenyiExp α ρ σ := by
                  rw [mul_assoc, mul_comm (measuredRenyiExp α ρ σ), ← mul_assoc]
              _ = measuredRenyiExp α ρ σ := by rw [hc_inv, one_mul]
          calc Q = (c_fac : EReal) * (Q * ((c_fac⁻¹ : ℝ) : EReal)) := by
                rw [mul_comm Q, ← mul_assoc, hc_inv, one_mul]
            _ ≤ (c_fac : EReal) * (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, measuredRenyiExp α ρ σ) :=
                mul_le_mul_of_nonneg_left hinv_le hcoef_nn
        intro ρ hρ σ hσ
        set σ' : Matrix (Fin D) (Fin D) ℂ := ((1 / 2 : ℝ) : ℂ) • σ + ((1 / 2 : ℝ) : ℂ) • h.σ_ref
        have hσ'_mem : σ' ∈ h.B := by
          have hsm : σ' = (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • h.σ_ref := by
            ext i j; simp [σ', Complex.real_smul]
          rw [hsm]; exact h.hB_conv hσ h.hσ_mem (by norm_num) (by norm_num) (by norm_num)
        have hpinch := appendixA_pinching_bound h hα hρ hσ
        rw [ht_eq] at hpinch
        exact le_trans (iInf₂_le_of_le ρ hρ (iInf₂_le_of_le σ' hσ'_mem le_rfl)) hpinch
      rw [← hQ_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h2
      have hv_pos : (0 : ℝ) < v_n n c₀ := by simp only [v_n]; positivity
      have h4_le : (4 : ℝ) ^ t ≤ 4 := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) ht.2.le
        rwa [Real.rpow_one] at h1
      have h2' : Q.toReal ≤ (4 * (v_n n c₀ : ℝ) * S) ^ α := by
        rw [Real.mul_rpow (by positivity) hS_pos.le]
        refine le_trans h2 (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hS_pos.le α))
        exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right h4_le hv_pos.le) hα0.le
      have hlog := Real.log_le_log hQ_pos h2'
      rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hS_pos.ne'] at hlog
      rw [htd, phiN]
      have hdiv := div_le_div_of_nonneg_right hlog (mul_pos hn_pos hα0).le
      have hR : α * (Real.log (4 * (v_n n c₀ : ℝ)) + Real.log S) / ((n : ℝ) * α) =
          1 / (n : ℝ) * Real.log S + Real.log (4 * (v_n n c₀ : ℝ)) / (n : ℝ) := by
        field_simp [hn_pos.ne', hα0.ne']; ring
      have hL : Real.log Q.toReal / ((n : ℝ) * α) = 1 / ((n : ℝ) * α) * Real.log Q.toReal := by ring
      linarith
    exact ⟨hpart_a, hpart_b⟩
  · -- Monotonicity & c₀-Lipschitzness of Φ_n on (0, 1).
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    set S₁ : ℝ := sSup ((fun ω => minAccept h.A (matRpow ω t₁)) '' posPolar h.B)
    set S₂ : ℝ := sSup ((fun ω => minAccept h.A (matRpow ω t₂)) '' posPolar h.B)
    obtain ⟨hS₁_ge1, _, hS₁_bdd⟩ := polarObj_bounds h ht₁.1 ht₁.2
    obtain ⟨hS₂_ge1, _, hS₂_bdd⟩ := polarObj_bounds h ht₂.1 ht₂.2
    have hS₁_pos : 0 < S₁ := lt_of_lt_of_le zero_lt_one hS₁_ge1
    have hS₂_pos : 0 < S₂ := lt_of_lt_of_le zero_lt_one hS₂_ge1
    constructor
    · -- 0 ≤ Φ_n(t₂) - Φ_n(t₁): prove S₁ ≤ S₂ using measuredRenyiExp_mono_alpha + Theorem 1(1)!
      set α₁ : ℝ := 1 / (1 - t₁)
      set α₂ : ℝ := 1 / (1 - t₂)
      have hα₁ : 1 < α₁ := one_lt_one_div (by linarith [ht₁.2]) (by linarith [ht₁.1])
      have hα₂ : 1 < α₂ := one_lt_one_div (by linarith [ht₂.2]) (by linarith [ht₂.1])
      have hα₁₂ : α₁ ≤ α₂ := one_div_le_one_div_of_le (by linarith [ht₂.2]) (by linarith)
      have ht₁_eq : (α₁ - 1) / α₁ = t₁ := by simp only [α₁]; field_simp [(by linarith [ht₁.2] : 1 - t₁ ≠ 0)]; ring
      have ht₂_eq : (α₂ - 1) / α₂ = t₂ := by simp only [α₂]; field_simp [(by linarith [ht₂.2] : 1 - t₂ ≠ 0)]; ring
      -- For every ε > 0, there exist ρ ∈ A, σ ∈ B with measuredRenyiExp α₂ ρ σ ≤ S₂^α₂ + ε.
      -- Then measuredRenyiExp α₁ ρ σ ≤ (S₂^α₂ + ε)^((α₁ - 1)/(α₂ - 1)).
      -- Since (α₁ - 1)/(α₂ - 1) = (α₁ t₁) / (α₂ t₂) ≤ α₁ / α₂, and S₂ ≥ 1:
      -- (S₂^α₂)^((α₁ - 1)/(α₂ - 1)) = S₂^(α₁ t₁ / t₂) ≤ S₂^α₁!
      have hS₁_le_S₂ : S₁ ≤ S₂ := by
        by_contra hlt; push Not at hlt
        have hS₁_pow : S₂ ^ α₁ < S₁ ^ α₁ := Real.rpow_lt_rpow hS₂_pos.le hlt (by linarith)
        -- Clean direct proof: for any M > S₂^α₂, exists (ρ, σ) with measuredRenyiExp α₂ ρ σ ≤ M,
        -- hence S₁^α₁ ≤ M^((α₁ - 1)/(α₂ - 1)). Taking M → S₂^α₂ gives S₁^α₁ ≤ (S₂^α₂)^((α₁ - 1)/(α₂ - 1)) ≤ S₂^α₁!
        have hfor : ∀ M : ℝ, S₂ ^ α₂ < M → S₁ ^ α₁ ≤ M ^ ((α₁ - 1) / (α₂ - 1)) := by
          intro M hM
          have hM_pos : 0 < M := lt_trans (Real.rpow_pos_of_pos hS₂_pos α₂) hM
          have hlt_inf : (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, measuredRenyiExp α₂ ρ σ) < (M : EReal) := by
            rw [theorem1_part1_polar_saddle h hα₂, ht₂_eq, EReal.coe_lt_coe_iff]; exact hM
          rw [iInf_lt_iff] at hlt_inf; obtain ⟨ρ, hlt_inf⟩ := hlt_inf
          rw [iInf_lt_iff] at hlt_inf; obtain ⟨hρ, hlt_inf⟩ := hlt_inf
          rw [iInf_lt_iff] at hlt_inf; obtain ⟨σ, hlt_inf⟩ := hlt_inf
          rw [iInf_lt_iff] at hlt_inf; obtain ⟨hσ, hmeas⟩ := hlt_inf
          have hmono := measuredRenyiExp_mono_alpha hα₁ hα₁₂ (h.hA_sub hρ) (h.hB_sub hσ) hM_pos hmeas.le
          have hle1 : ((S₁ ^ α₁ : ℝ) : EReal) ≤ measuredRenyiExp α₁ ρ σ := by
            dsimp only [S₁]
            rw [← ht₁_eq, ← theorem1_part1_polar_saddle h hα₁]
            exact iInf₂_le_of_le ρ hρ (iInf₂_le_of_le σ hσ le_rfl)
          exact EReal.coe_le_coe_iff.mp (le_trans hle1 hmono)
        -- By continuity of M ↦ M^r at M = S₂^α₂, S₁^α₁ ≤ (S₂^α₂)^((α₁-1)/(α₂-1)) ≤ S₂^α₁!
        have hcont : ContinuousAt (fun M : ℝ => M ^ ((α₁ - 1) / (α₂ - 1))) (S₂ ^ α₂) :=
          Real.continuousAt_rpow_const _ _ (Or.inl (Real.rpow_pos_of_pos hS₂_pos α₂).ne')
        have hle_lim : S₁ ^ α₁ ≤ (S₂ ^ α₂) ^ ((α₁ - 1) / (α₂ - 1)) := by
          refine le_of_forall_pos_le_add fun ε hε => ?_
          rw [Metric.continuousAt_iff] at hcont
          obtain ⟨δ', hδ', hball⟩ := hcont ε hε
          have hM := hfor (S₂ ^ α₂ + δ' / 2) (by linarith)
          have hdist := hball (show dist (S₂ ^ α₂ + δ' / 2) (S₂ ^ α₂) < δ' by
            rw [Real.dist_eq]; simp [abs_of_pos (half_pos hδ')]; linarith)
          rw [Real.dist_eq] at hdist
          linarith [(abs_lt.mp hdist).2]
        have hexp_le : α₂ * ((α₁ - 1) / (α₂ - 1)) ≤ α₁ := by
          have h1 : α₂ * ((α₁ - 1) / (α₂ - 1)) = α₁ * (t₁ / t₂) := by
            rw [← ht₁_eq, ← ht₂_eq]; field_simp [(by linarith : α₁ ≠ 0), (by linarith : α₂ ≠ 0),
              (by linarith : α₁ - 1 ≠ 0), (by linarith : α₂ - 1 ≠ 0)]
          rw [h1]
          have : t₁ / t₂ ≤ 1 := (div_le_one ht₂.1).mpr ht₁₂.le
          nlinarith
        have hS2_le : (S₂ ^ α₂) ^ ((α₁ - 1) / (α₂ - 1)) ≤ S₂ ^ α₁ := by
          rw [← Real.rpow_mul hS₂_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hS₂_ge1 hexp_le
        linarith
      simp only [phiN, sub_nonneg]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hS₁_pos hS₁_le_S₂) (one_div_nonneg.mpr hn_pos.le)
    · -- Φ_n(t₂) - Φ_n(t₁) ≤ c₀ * (t₂ - t₁): for every ω ∈ B^∘, ω^{t₂} ≤ exp(n c₀ (t₂ - t₁)) • ω^{t₁}!
      have hS₂_le : S₂ ≤ Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) * S₁ := by
        refine csSup_le ⟨minAccept h.A (matRpow 1 t₂), 1, one_mem_posPolar h, rfl⟩ ?_
        rintro _ ⟨ω, hω, rfl⟩
        have hω_le := le_exp_c0_of_mem_posPolar h hω
        have heig_ub : ∀ i, hω.1.isHermitian.eigenvalues i ≤ Real.exp ((n : ℝ) * c₀) :=
          (isHermitian_le_smul_one_iff hω.1.isHermitian (Real.exp ((n : ℝ) * c₀))).mp hω_le
        have hmat_le : matRpow ω t₂ ≤ ((Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) : ℝ) : ℂ) • matRpow ω t₁ := by
          set U : Matrix (Fin D) (Fin D) ℂ := ↑hω.1.isHermitian.eigenvectorUnitary
          have h1 : matRpow ω t₁ = U * Matrix.diagonal (fun i =>
              ((if hω.1.isHermitian.eigenvalues i ≤ 0 then 0 else (hω.1.isHermitian.eigenvalues i) ^ t₁ : ℝ) : ℂ)) * star U := by
            simp only [matRpow, hω.1.isHermitian, ↓reduceDIte, U]
          have h2 : matRpow ω t₂ = U * Matrix.diagonal (fun i =>
              ((if hω.1.isHermitian.eigenvalues i ≤ 0 then 0 else (hω.1.isHermitian.eigenvalues i) ^ t₂ : ℝ) : ℂ)) * star U := by
            simp only [matRpow, hω.1.isHermitian, ↓reduceDIte, U]
          rw [Matrix.le_iff]
          have hdiff : ((Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) : ℝ) : ℂ) • matRpow ω t₁ - matRpow ω t₂ =
              U * Matrix.diagonal (fun i =>
                ((Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) *
                  (if hω.1.isHermitian.eigenvalues i ≤ 0 then 0 else (hω.1.isHermitian.eigenvalues i) ^ t₁) -
                  (if hω.1.isHermitian.eigenvalues i ≤ 0 then 0 else (hω.1.isHermitian.eigenvalues i) ^ t₂) : ℝ) : ℂ)) * star U := by
            rw [h1, h2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext a b; by_cases hab : a = b
            · subst hab
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
                Complex.ofReal_sub, Complex.ofReal_mul]
            · simp [hab]
          rw [hdiff]
          refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
          refine Complex.nonneg_iff.mpr ⟨?_, by simp⟩
          rw [Complex.ofReal_re, sub_nonneg]
          split_ifs with hle
          · simp
          · push Not at hle
            have hpow : (hω.1.isHermitian.eigenvalues i) ^ (t₂ - t₁) ≤ Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) := by
              calc (hω.1.isHermitian.eigenvalues i) ^ (t₂ - t₁)
                  ≤ (Real.exp ((n : ℝ) * c₀)) ^ (t₂ - t₁) :=
                    Real.rpow_le_rpow hle.le (heig_ub i) (by linarith)
                _ = Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) := (Real.exp_mul _ _).symm
            calc (hω.1.isHermitian.eigenvalues i) ^ t₂
                = (hω.1.isHermitian.eigenvalues i) ^ (t₂ - t₁) * (hω.1.isHermitian.eigenvalues i) ^ t₁ := by
                  rw [← Real.rpow_add hle]; congr 1; ring
              _ ≤ Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) * (hω.1.isHermitian.eigenvalues i) ^ t₁ :=
                  mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hle.le t₁)
        have hmin_le : minAccept h.A (matRpow ω t₂) ≤ Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) * minAccept h.A (matRpow ω t₁) := by
          obtain ⟨ρ₁, hρ₁A, hρ₁eq, _⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω t₁)
          obtain ⟨ρ₂, hρ₂A, hρ₂eq, hρ₂min⟩ := minAccept_attained h.hA_ne h.hA_comp (matRpow ω t₂)
          rw [hρ₁eq, hρ₂eq]
          calc trReal (matRpow ω t₂) ρ₂ ≤ trReal (matRpow ω t₂) ρ₁ := hρ₂min ρ₁ hρ₁A
            _ ≤ trReal (((Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) : ℝ) : ℂ) • matRpow ω t₁) ρ₁ :=
                trReal_mono_left (h.hA_sub hρ₁A).1 hmat_le
            _ = Real.exp ((n : ℝ) * c₀ * (t₂ - t₁)) * trReal (matRpow ω t₁) ρ₁ := trReal_smul_left _ _ _
        exact le_trans hmin_le (mul_le_mul_of_nonneg_left (le_csSup hS₁_bdd ⟨ω, hω, rfl⟩) (Real.exp_pos _).le)
      have hlog := Real.log_le_log hS₂_pos hS₂_le
      rw [Real.log_mul (Real.exp_pos _).ne' hS₁_pos.ne', Real.log_exp] at hlog
      simp only [phiN]
      have hdiv := div_le_div_of_nonneg_right (show Real.log S₂ - Real.log S₁ ≤ (n : ℝ) * c₀ * (t₂ - t₁) by linarith) hn_pos.le
      have hR : (n : ℝ) * c₀ * (t₂ - t₁) / (n : ℝ) = c₀ * (t₂ - t₁) := by field_simp [hn_pos.ne']
      have hL : 1 / (n : ℝ) * Real.log S₂ - 1 / (n : ℝ) * Real.log S₁ = (Real.log S₂ - Real.log S₁) / (n : ℝ) := by ring
      linarith

/-! ### 3. Theorem 1(3): Binary-Test Conjugate and Two-Stage Gap Decomposition -/

/-- Helper: `K_n h t` is bounded above by `exp(n * t * dAlphaN h (1 / (1 - t)))` and `≥ 1`. -/
lemma K_n_bounds {D n : ℕ} {c₀ t : ℝ} (h : BlockHypothesis D n c₀) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ K_n h t ∧
    K_n h t ≤ Real.exp ((n : ℝ) * t * dAlphaN h (1 / (1 - t))) ∧
    BddAbove ((fun T => minAccept h.A T / (supportFunc h.B T) ^ t) '' (EffectSet D \ {0})) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.hn
  set α : ℝ := 1 / (1 - t)
  have hα : 1 < α := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have ht_eq : (α - 1) / α = t := by simp only [α]; field_simp [(by linarith [ht.2] : 1 - t ≠ 0)]; ring
  set Q : EReal := ⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ
  obtain ⟨hQ_ge1, hQ_le_exp⟩ := sandwichedRenyiExp_inf_bounds h hα
  have hQ_coe : (Q.toReal : EReal) = Q :=
    EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hQ_le_exp (EReal.coe_lt_top _)))
      (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ_ge1))
  have hQ_pos : 0 < Q.toReal := by
    have : 1 ≤ Q.toReal := by rw [← EReal.coe_le_coe_iff, hQ_coe]; exact hQ_ge1
    linarith
  have hexp_eq : Real.exp ((n : ℝ) * t * dAlphaN h α) = (Q.toReal) ^ (1 / α) := by
    simp only [dAlphaN, Q]
    have h1 : (n : ℝ) * t * (1 / ((n : ℝ) * (α - 1)) * Real.log Q.toReal) = (1 / α) * Real.log Q.toReal := by
      rw [← ht_eq]; field_simp [hn_pos.ne', hα0.ne', hα1.ne']
    rw [h1, Real.rpow_def_of_pos hQ_pos, mul_comm]
  have hub : ∀ T ∈ EffectSet D \ {0}, minAccept h.A T / (supportFunc h.B T) ^ t ≤ (Q.toReal) ^ (1 / α) := by
    intro T ⟨hTeff, hTne⟩
    have hμ_pos : 0 < supportFunc h.B T := h.supportFunc_pos hTeff.1 hTne
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hμ_pos t)]
    -- Show minAccept h.A T ≤ (supportFunc h.B T)^t * (Q.toReal)^(1/α):
    -- For every M > Q.toReal, there exist ρ ∈ A, σ ∈ B with sandwichedRenyiExp α ρ σ < M, hence SuppIncluded ρ σ!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcont : ContinuousAt (fun M : ℝ => (supportFunc h.B T) ^ t * M ^ (1 / α)) Q.toReal :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hQ_pos.ne'))
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont ε hε
    have hlt : Q < ((Q.toReal + δ / 2 : ℝ) : EReal) := by
      conv_lhs => rw [← hQ_coe]
      rw [EReal.coe_lt_coe_iff]; linarith
    rw [iInf_lt_iff] at hlt; obtain ⟨ρ, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hρ, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨σ, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hσ, hsand⟩ := hlt
    have hsupp : SuppIncluded ρ σ := by
      by_contra hns
      have : sandwichedRenyiExp α ρ σ = ⊤ := by simp [sandwichedRenyiExp, hns]
      rw [this] at hsand; exact absurd hsand (not_lt.mpr le_top)
    have hbdp := binary_data_processing hα (h.hA_sub hρ) (h.hB_sub hσ) hTeff hsupp
    rw [ht_eq] at hbdp
    have hS_lt : (matRpow (matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2)) α).trace.re < Q.toReal + δ / 2 := by
      have : sandwichedRenyiExp α ρ σ =
          (((matRpow (matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2)) α).trace.re : ℝ) : EReal) := by
        simp [sandwichedRenyiExp, hsupp, ht_eq]
      rw [this, EReal.coe_lt_coe_iff] at hsand; exact hsand
    have hS_nn : 0 ≤ (matRpow (matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2)) α).trace.re :=
      (Complex.nonneg_iff.mp (matRpow_posSemidef _ α).trace_nonneg).1
    have hmin_le : minAccept h.A T ≤ trReal T ρ := by
      obtain ⟨ρ', _, hρ'eq, hρ'min⟩ := minAccept_attained h.hA_ne h.hA_comp T
      rw [hρ'eq]; exact hρ'min ρ hρ
    have htr_σ_le : trReal T σ ≤ supportFunc h.B T := by
      obtain ⟨σ', _, hσ'eq, hσ'max⟩ := supportFunc_attained h.hB_ne h.hB_comp T
      rw [hσ'eq]; exact hσ'max σ hσ
    have htr_σ_nn : 0 ≤ trReal T σ := trReal_nonneg hTeff.1 (h.hB_sub hσ).1
    have h1 : minAccept h.A T ≤ (supportFunc h.B T) ^ t * (Q.toReal + δ / 2) ^ (1 / α) := by
      calc minAccept h.A T ≤ trReal T ρ := hmin_le
        _ ≤ (trReal T σ) ^ t * ((matRpow (matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2)) α).trace.re) ^ (1 / α) := hbdp
        _ ≤ (supportFunc h.B T) ^ t * (Q.toReal + δ / 2) ^ (1 / α) :=
            mul_le_mul (Real.rpow_le_rpow htr_σ_nn htr_σ_le ht.1.le)
              (Real.rpow_le_rpow hS_nn hS_lt.le (one_div_nonneg.mpr hα0.le))
              (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg hμ_pos.le t)
    have hdist := hball (show dist (Q.toReal + δ / 2) Q.toReal < δ by
      rw [Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have h1_mem : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ EffectSet D \ {0} := by
    refine ⟨⟨Matrix.PosSemidef.one, le_rfl⟩, ?_⟩
    intro h0
    have : (1 : Matrix (Fin D) (Fin D) ℂ) ⟨0, h.hD⟩ ⟨0, h.hD⟩ = 0 := congrFun (congrFun h0 _) _
    simp at this
  have h1_val : 1 ≤ minAccept h.A 1 / (supportFunc h.B 1) ^ t := by
    rw [h.minAccept_one]
    have hμ_pos : 0 < supportFunc h.B 1 := h.supportFunc_pos Matrix.PosSemidef.one h1_mem.2
    rw [one_le_div (Real.rpow_pos_of_pos hμ_pos t)]
    exact Real.rpow_le_one hμ_pos.le h.supportFunc_one_le ht.1.le
  have hbdd : BddAbove ((fun T => minAccept h.A T / (supportFunc h.B T) ^ t) '' (EffectSet D \ {0})) :=
    ⟨(Q.toReal) ^ (1 / α), by rintro _ ⟨T, hT, rfl⟩; exact hub T hT⟩
  refine ⟨le_trans h1_val (le_csSup hbdd ⟨1, h1_mem, rfl⟩), ?_, hbdd⟩
  rw [hexp_eq]
  exact csSup_le ⟨_, 1, h1_mem, rfl⟩ (by rintro _ ⟨T, hT, rfl⟩; exact hub T hT)

/-- **Theorem 1(3) (Binary-test conjugate and two-stage gap decomposition)**:
1. For every `t ∈ (0, 1)`, `s_n^*(t) = n⁻¹ log K_n(t) ≤ t * d_{1/(1-t), n}`.
2. For any sequence of `BlockHypothesis` whose `d_{α, n} → d(α)` for all `α > 1`,
   `H(r) ≤ s̲^{**}(r) ≤ s̲(r) ≤ s̄(r)` for every `r ∈ ℝ`. -/
theorem theorem1_part3_conjugate_and_gaps {D n : ℕ} {c₀ : ℝ} (h : BlockHypothesis D n c₀)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    fenchelConj (finiteExp h.A h.B n) t = (1 / (n : ℝ)) * Real.log (K_n h t) ∧
    fenchelConj (finiteExp h.A h.B n) t ≤ t * dAlphaN h (1 / (1 - t)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.hn
  obtain ⟨hK_ge1, hK_le, hK_bdd⟩ := K_n_bounds h ht
  have hK_pos : 0 < K_n h t := lt_of_lt_of_le zero_lt_one hK_ge1
  have hconj_eq : fenchelConj (finiteExp h.A h.B n) t = (1 / (n : ℝ)) * Real.log (K_n h t) := by
    apply le_antisymm
    · -- s_n^*(t) ≤ (1/n) log K_n(t): for every r ∈ ℝ, t r - s_n(r) ≤ (1/n) log K_n(t).
      have hne : (Set.range fun r : ℝ => t * r - finiteExp h.A h.B n r).Nonempty := ⟨_, 0, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨r, rfl⟩
      obtain ⟨T, hTeff, hTμ, hpeq, hppos, _⟩ := h.optDetectProb_attained r
      have hTne : T ≠ 0 := h.ne_zero_of_minAccept_pos (hpeq ▸ hppos)
      have hμ_pos : 0 < supportFunc h.B T := h.supportFunc_pos hTeff.1 hTne
      have h1 : Real.exp ((n : ℝ) * t * r) * optDetectProb h.A h.B n r ≤ K_n h t := by
        rw [hpeq]
        have hbt : (supportFunc h.B T) ^ t ≤ Real.exp (-(n : ℝ) * t * r) := by
          calc (supportFunc h.B T) ^ t ≤ (Real.exp (-(n : ℝ) * r)) ^ t :=
                Real.rpow_le_rpow hμ_pos.le hTμ ht.1.le
            _ = Real.exp (-(n : ℝ) * t * r) := by rw [← Real.exp_mul]; congr 1; ring
        have hle_div : Real.exp ((n : ℝ) * t * r) ≤ 1 / (supportFunc h.B T) ^ t := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hμ_pos t)]
          calc Real.exp ((n : ℝ) * t * r) * (supportFunc h.B T) ^ t
              ≤ Real.exp ((n : ℝ) * t * r) * Real.exp (-(n : ℝ) * t * r) :=
                mul_le_mul_of_nonneg_left hbt (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp ((n : ℝ) * t * r) * minAccept h.A T
            ≤ (1 / (supportFunc h.B T) ^ t) * minAccept h.A T :=
              mul_le_mul_of_nonneg_right hle_div (hpeq ▸ hppos).le
          _ = minAccept h.A T / (supportFunc h.B T) ^ t := by ring
          _ ≤ K_n h t := le_csSup hK_bdd ⟨T, ⟨hTeff, hTne⟩, rfl⟩
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hppos) h1
      rw [Real.log_mul (Real.exp_pos _).ne' hppos.ne', Real.log_exp] at hlog
      simp only [finiteExp]
      have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
      have hL : ((n : ℝ) * t * r + Real.log (optDetectProb h.A h.B n r)) / (n : ℝ) =
          t * r - -(Real.log (optDetectProb h.A h.B n r)) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      have hR : Real.log (K_n h t) / (n : ℝ) = 1 / (n : ℝ) * Real.log (K_n h t) := by ring
      linarith
    · -- (1/n) log K_n(t) ≤ s_n^*(t): for every T ∈ EffectSet D \ {0}, set r = -(1/n) log μ_B(T).
      have hbdd_conj : BddAbove (Set.range fun r : ℝ => t * r - finiteExp h.A h.B n r) := by
        obtain ⟨hzero, hbounds, _, _, hsat, _, _⟩ := h.lemma1_basic_sn
        refine ⟨c₀, ?_⟩
        rintro _ ⟨r, rfl⟩
        dsimp only
        by_cases hr0 : r ≤ 0
        · rw [hzero r hr0, sub_zero]; nlinarith [ht.1, h.hc₀]
        · push Not at hr0
          by_cases hrc : r ≤ c₀
          · nlinarith [ht.2, (hbounds r).1]
          · push Not at hrc
            rw [hsat r hrc.le]; nlinarith [ht.2, h.hc₀, (hbounds c₀).1]
      have hK_le_exp : K_n h t ≤ Real.exp ((n : ℝ) * fenchelConj (finiteExp h.A h.B n) t) := by
        have h1_mem : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ EffectSet D \ {0} := by
          refine ⟨⟨Matrix.PosSemidef.one, le_rfl⟩, ?_⟩
          intro h0; have := congrFun (congrFun h0 ⟨0, h.hD⟩) ⟨0, h.hD⟩; simp at this
        refine csSup_le ⟨_, 1, h1_mem, rfl⟩ ?_
        rintro _ ⟨T, ⟨hTeff, hTne⟩, rfl⟩
        dsimp only
        have hμ_pos : 0 < supportFunc h.B T := h.supportFunc_pos hTeff.1 hTne
        have hmin_nn : 0 ≤ minAccept h.A T := by
          obtain ⟨ρ, hρ, hρeq, _⟩ := minAccept_attained h.hA_ne h.hA_comp T
          rw [hρeq]; exact trReal_nonneg hTeff.1 (h.hA_sub hρ).1
        rcases eq_or_lt_of_le hmin_nn with hmin0 | hmin_pos
        · rw [← hmin0, zero_div]; exact (Real.exp_pos _).le
        · set r : ℝ := -(Real.log (supportFunc h.B T) / (n : ℝ))
          have hT_feas : supportFunc h.B T ≤ Real.exp (-(n : ℝ) * r) := by
            have : -(n : ℝ) * r = Real.log (supportFunc h.B T) := by
              simp only [r]; field_simp [hn_pos.ne']
            rw [this, Real.exp_log hμ_pos]
          obtain ⟨Tstar, _, _, hpeq, hppos, hmax'⟩ := h.optDetectProb_attained r
          have hopt_ge : minAccept h.A T ≤ optDetectProb h.A h.B n r := by
            rw [hpeq]; exact hmax' T hTeff hT_feas
          have hconj_ge : t * r - finiteExp h.A h.B n r ≤ fenchelConj (finiteExp h.A h.B n) t :=
            le_csSup hbdd_conj ⟨r, rfl⟩
          have hlog_le : Real.log (minAccept h.A T / (supportFunc h.B T) ^ t) ≤
              (n : ℝ) * fenchelConj (finiteExp h.A h.B n) t := by
            rw [Real.log_div hmin_pos.ne' (Real.rpow_pos_of_pos hμ_pos t).ne', Real.log_rpow hμ_pos]
            have hlog_m : Real.log (minAccept h.A T) ≤ Real.log (optDetectProb h.A h.B n r) :=
              Real.log_le_log hmin_pos hopt_ge
            have hmul := mul_le_mul_of_nonneg_left hconj_ge hn_pos.le
            have hLHS : (n : ℝ) * (t * r - finiteExp h.A h.B n r) =
                Real.log (optDetectProb h.A h.B n r) - t * Real.log (supportFunc h.B T) := by
              simp only [r, finiteExp]; field_simp [hn_pos.ne']; ring
            linarith
          exact le_trans (by rw [Real.exp_log (div_pos hmin_pos (Real.rpow_pos_of_pos hμ_pos t))])
            (Real.exp_le_exp.mpr hlog_le)
      have hlog := Real.log_le_log hK_pos hK_le_exp
      rw [Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
      have hR : (n : ℝ) * fenchelConj (finiteExp h.A h.B n) t / (n : ℝ) = fenchelConj (finiteExp h.A h.B n) t := by
        field_simp [hn_pos.ne']
      have hL : Real.log (K_n h t) / (n : ℝ) = 1 / (n : ℝ) * Real.log (K_n h t) := by ring
      linarith
  refine ⟨hconj_eq, ?_⟩
  rw [hconj_eq]
  have hlog := Real.log_le_log hK_pos hK_le
  rw [Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
  have hR : (n : ℝ) * t * dAlphaN h (1 / (1 - t)) / (n : ℝ) = t * dAlphaN h (1 / (1 - t)) := by
    field_simp [hn_pos.ne']
  have hL : Real.log (K_n h t) / (n : ℝ) = 1 / (n : ℝ) * Real.log (K_n h t) := by ring
  linarith

/-- **Theorem 1(3) (Two-stage gap decomposition)**:
for any sequence `H n : BlockHypothesis (D n) (n + 1) c₀` with `d_{α, n} → d(α)` for all `α > 1`,
setting `s n r := finiteExp (H n).A (H n).B (n + 1) r`, we have
`H(r) ≤ s̲^{**}(r) ≤ s̲(r) ≤ s̄(r)` for every `r ∈ ℝ`. -/
theorem theorem1_part3_two_stage_gaps {D : ℕ → ℕ} {c₀ : ℝ}
    (H : ∀ n : ℕ, BlockHypothesis (D n) (n + 1) c₀)
    {d : ℝ → ℝ}
    (hd : ∀ α : ℝ, 1 < α → Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds (d α)))
    (r : ℝ) :
    let s : ℕ → ℝ → ℝ := fun n => finiteExp (H n).A (H n).B (n + 1)
    hoeffdingAntiDiv d r ≤ fenchelBiconj (lowerExp s) r ∧
    fenchelBiconj (lowerExp s) r ≤ lowerExp s r ∧
    lowerExp s r ≤ upperExp s r := by
  intro s
  -- Bounds on s n r: 0 ≤ s n r ≤ max r 0 for all n, r!
  have hs_nn : ∀ n x, 0 ≤ s n x := fun n x => ((H n).lemma1_basic_sn.2.1 x).1
  have hs_ub : ∀ n x, s n x ≤ max x 0 := fun n x => ((H n).lemma1_basic_sn.2.1 x).2
  have hbdd_below : ∀ x, Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => s n x) := fun x =>
    Filter.isBoundedUnder_of ⟨0, fun n => hs_nn n x⟩
  have hbdd_above : ∀ x, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => s n x) := fun x =>
    Filter.isBoundedUnder_of ⟨max x 0, fun n => hs_ub n x⟩
  -- First prove lowerExp s x ≥ hoeffdingAntiDiv d x for all x : ℝ!
  have hlow_ge_H : ∀ x : ℝ, hoeffdingAntiDiv d x ≤ lowerExp s x := by
    intro x
    refine csSup_le ⟨(1 / 2) * x - (1 / 2) * d (1 / (1 - 1 / 2)), 1 / 2, by norm_num, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    set α : ℝ := 1 / (1 - t)
    have hα : 1 < α := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
    have hle_n : ∀ n : ℕ, t * x - t * dAlphaN (H n) α ≤ s n x := by
      intro n
      have hconj := (theorem1_part3_conjugate_and_gaps (H n) ht).2
      have hbdd_c : BddAbove (Set.range fun y : ℝ => t * y - s n y) := by
        obtain ⟨hzero, hbounds, _, _, hsat, _, _⟩ := (H n).lemma1_basic_sn
        refine ⟨c₀, ?_⟩
        rintro _ ⟨y, rfl⟩
        dsimp only [s]
        by_cases hy0 : y ≤ 0
        · rw [hzero y hy0, sub_zero]; nlinarith [ht.1, (H n).hc₀]
        · push Not at hy0
          by_cases hyc : y ≤ c₀
          · nlinarith [ht.2, (hbounds y).1]
          · push Not at hyc
            rw [hsat y hyc.le]
            nlinarith [ht.2, (H n).hc₀, (hbounds c₀).1]
      have htx : t * x - s n x ≤ fenchelConj (s n) t := le_csSup hbdd_c ⟨x, rfl⟩
      linarith
    have htend : Filter.Tendsto (fun n => t * x - t * dAlphaN (H n) α) Filter.atTop (nhds (t * x - t * d α)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (hd α hα))
    have hliminf_eq : Filter.liminf (fun n => t * x - t * dAlphaN (H n) α) Filter.atTop = t * x - t * d α :=
      htend.liminf_eq
    change t * x - t * d α ≤ lowerExp s x
    rw [← hliminf_eq]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hle_n)
      htend.isBoundedUnder_ge (hbdd_above x).isCoboundedUnder_ge
  -- For any t ∈ (0, 1), (lowerExp s)^*(t) ≤ t * d(1 / (1 - t)):
  have hconj_low_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      fenchelConj (lowerExp s) t ≤ t * d (1 / (1 - t)) := by
    intro t ht
    refine csSup_le ⟨t * 0 - lowerExp s 0, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    have h1 := hlow_ge_H x
    have hbdd_H : BddAbove ((fun u => u * x - u * d (1 / (1 - u))) '' Set.Ioo (0 : ℝ) 1) := by
      refine ⟨max x 0, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hd_nn : 0 ≤ d (1 / (1 - u)) := by
        have hαu : 1 < 1 / (1 - u) := one_lt_one_div (by linarith [hu.2]) (by linarith [hu.1])
        have hge0 : ∀ n, 0 ≤ dAlphaN (H n) (1 / (1 - u)) := fun n => by
          obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H n) hαu
          have hQc : 1 ≤ (⨅ ρ ∈ (H n).A, ⨅ σ ∈ (H n).B, sandwichedRenyiExp (1 / (1 - u)) ρ σ).toReal := by
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
              (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
              (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
            exact hQ1
          exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
            (Real.log_nonneg hQc)
        exact ge_of_tendsto (hd (1 / (1 - u)) hαu) (Filter.Eventually.of_forall hge0)
      nlinarith [hu.1, hu.2, le_max_left x 0, le_max_right x 0]
    have hle_H : t * x - t * d (1 / (1 - t)) ≤ hoeffdingAntiDiv d x :=
      le_csSup hbdd_H ⟨t, ht, rfl⟩
    linarith
  have hlow_zero : ∀ x ≤ 0, lowerExp s x = 0 := fun x hx => by
    have hconst : (fun n => s n x) = fun _ => (0 : ℝ) := funext fun n => (H n).lemma1_basic_sn.1 x hx
    rw [lowerExp, hconst]; exact tendsto_const_nhds.liminf_eq
  have hlow_sat : ∀ x ≥ c₀, lowerExp s x = lowerExp s c₀ + (x - c₀) := fun x hx => by
    have hshift : (fun n => s n x) = fun n => s n c₀ + (x - c₀) :=
      funext fun n => (H n).lemma1_basic_sn.2.2.2.2.1 x hx
    simp only [lowerExp, hshift]
    have hcont : ContinuousAt (fun y : ℝ => y + (x - c₀)) (Filter.liminf (fun n => s n c₀) Filter.atTop) :=
      continuousAt_id.add continuousAt_const
    have hmono : Monotone (fun y : ℝ => y + (x - c₀)) := fun a b hab => by linarith
    exact (hmono.map_liminf_of_continuousAt (F := Filter.atTop) (a := fun n => s n c₀) hcont
      (hbdd_above c₀).isCoboundedUnder_ge (hbdd_below c₀)).symm
  have hlow_nn : ∀ x, 0 ≤ lowerExp s x := fun x =>
    Filter.le_liminf_of_le (hbdd_above x).isCoboundedUnder_ge (Filter.Eventually.of_forall fun n => hs_nn n x)
  have hlow_conj_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      BddAbove (Set.range fun x : ℝ => t * x - lowerExp s x) := by
    intro t ht
    refine ⟨c₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hx0 : x ≤ 0
    · rw [hlow_zero x hx0, sub_zero]; nlinarith [ht.1, (H 0).hc₀]
    · push Not at hx0
      by_cases hxc : x ≤ c₀
      · nlinarith [ht.2, hlow_nn x]
      · push Not at hxc
        rw [hlow_sat x hxc.le]; nlinarith [ht.2, (H 0).hc₀, hlow_nn c₀]
  have hbiconj_le : fenchelBiconj (lowerExp s) r ≤ lowerExp s r := by
    refine csSup_le ⟨0 * r - fenchelConj (lowerExp s) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle : t * r - lowerExp s r ≤ fenchelConj (lowerExp s) t :=
      le_csSup (hlow_conj_bdd t ht) ⟨r, rfl⟩
    linarith
  refine ⟨?_, hbiconj_le, Filter.liminf_le_limsup (hbdd_above r) (hbdd_below r)⟩
  -- hoeffdingAntiDiv d r ≤ fenchelBiconj (lowerExp s) r:
  have hbdd_bi : BddAbove ((fun t : ℝ => t * r - fenchelConj (lowerExp s) t) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨lowerExp s r, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hle : t * r - lowerExp s r ≤ fenchelConj (lowerExp s) t :=
      le_csSup (hlow_conj_bdd t ht) ⟨r, rfl⟩
    linarith
  refine csSup_le ⟨(1 / 2) * r - (1 / 2) * d (1 / (1 - 1 / 2)), 1 / 2, by norm_num, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have h1 : t * r - t * d (1 / (1 - t)) ≤ t * r - fenchelConj (lowerExp s) t := by
    linarith [hconj_low_le t ht]
  exact le_trans h1 (le_csSup hbdd_bi ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)

/-! ### 4. Theorem 1(4): Unconditional Singleton Gap 1 Collapse -/

/-- **Theorem 1(4) (Unconditional singleton Gap 1 collapse)**:
whenever `h.A = {ρ_n}` is a singleton, for every `t ∈ (0, 1)`,
`t * d_{1/(1-t), n} - log(4 * v_n * (1 + 2 * ⌈n c₀ / log 2⌉)) / n ≤ s_n^*(t) ≤ t * d_{1/(1-t), n}`. -/
theorem theorem1_part4_singleton_collapse {D n : ℕ} {c₀ : ℝ}
    (h : BlockHypothesis D n c₀) {ρ_n : Matrix (Fin D) (Fin D) ℂ} (hA : h.A = {ρ_n})
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let Kmax := Nat.ceil ((n : ℝ) * c₀ / Real.log 2)
    t * dAlphaN h (1 / (1 - t)) -
      Real.log (4 * (v_n n c₀ : ℝ) * (1 + 2 * (Kmax : ℝ))) / (n : ℝ) ≤
      fenchelConj (finiteExp h.A h.B n) t ∧
    fenchelConj (finiteExp h.A h.B n) t ≤ t * dAlphaN h (1 / (1 - t)) := by
  intro Kmax
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.hn
  obtain ⟨hconj_eq, hconj_le⟩ := theorem1_part3_conjugate_and_gaps h ht
  refine ⟨?_, hconj_le⟩
  obtain ⟨hK_ge1, _, hK_bdd⟩ := K_n_bounds h ht
  have hK_pos : 0 < K_n h t := lt_of_lt_of_le zero_lt_one hK_ge1
  -- Show for every ω ∈ posPolar h.B, trReal ρ_n (matRpow ω t) ≤ (1 + 2 * Kmax) * K_n h t!
  have hω_ub : ∀ ω ∈ posPolar h.B, minAccept h.A (matRpow ω t) ≤ (1 + 2 * (Kmax : ℝ)) * K_n h t := by
    intro ω hω
    have hmin_eq : minAccept h.A (matRpow ω t) = trReal ρ_n (matRpow ω t) := by
      simp only [minAccept, hA, Set.image_singleton, csInf_singleton, trReal_comm]
    rw [hmin_eq]
    have hρ_mem : ρ_n ∈ h.A := by rw [hA]; exact Set.mem_singleton ρ_n
    have hρ_den := h.hA_sub hρ_mem
    have hω_le := le_exp_c0_of_mem_posPolar h hω
    have heig_ub : ∀ i, hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ Kmax := by
      intro i
      have h1 := (isHermitian_le_smul_one_iff hω.1.isHermitian (Real.exp ((n : ℝ) * c₀))).mp hω_le i
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h2 : (n : ℝ) * c₀ ≤ (Kmax : ℝ) * Real.log 2 := by
        have hceil := Nat.le_ceil ((n : ℝ) * c₀ / Real.log 2)
        rwa [div_le_iff₀ hlog2] at hceil
      calc hω.1.isHermitian.eigenvalues i ≤ Real.exp ((n : ℝ) * c₀) := h1
        _ ≤ Real.exp ((Kmax : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2
        _ = (2 : ℝ) ^ (Kmax : ℝ) := by rw [Real.rpow_def_of_pos two_pos, mul_comm]
        _ = (2 : ℝ) ^ Kmax := Real.rpow_natCast 2 Kmax
    set U : Matrix (Fin D) (Fin D) ℂ := ↑hω.1.isHermitian.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hω.1.isHermitian.eigenvectorUnitary
    -- Define spectral projections P_le1 (on [0, 1]) and P_k (on (2^{k}, 2^{k+1}] for k : Fin Kmax).
    let P_le1 : Matrix (Fin D) (Fin D) ℂ :=
      U * Matrix.diagonal (fun i => if hω.1.isHermitian.eigenvalues i ≤ 1 then (1 : ℂ) else 0) * star U
    let P_k : Fin Kmax → Matrix (Fin D) (Fin D) ℂ := fun k =>
      U * Matrix.diagonal (fun i =>
        if (2 : ℝ) ^ k.val < hω.1.isHermitian.eigenvalues i ∧
           hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ (k.val + 1) then (1 : ℂ) else 0) * star U
    have hPle1_eff : P_le1 ∈ EffectSet D := by
      refine ⟨(Matrix.posSemidef_diagonal_iff.mpr fun i => by split_ifs <;> simp).mul_mul_conjTranspose_same U, ?_⟩
      rw [Matrix.le_iff]
      have h1s : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
        have : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) = 1 := by
          ext a b; by_cases hab : a = b
          · subst hab; simp [Matrix.one_apply_eq]
          · simp [hab, Matrix.one_apply_ne hab]
        rw [this, Matrix.mul_one, hUU]
      have hdiff : (1 : Matrix (Fin D) (Fin D) ℂ) - P_le1 =
          U * Matrix.diagonal (fun i => if hω.1.isHermitian.eigenvalues i ≤ 1 then (0 : ℂ) else 1) * star U := by
        conv_lhs => arg 1; rw [h1s]
        simp only [P_le1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b; by_cases hab : a = b
        · subst hab; simp; split_ifs <;> simp
        · simp [hab]
      rw [hdiff]
      exact (Matrix.posSemidef_diagonal_iff.mpr fun i => by split_ifs <;> simp).mul_mul_conjTranspose_same U
    have hPk_eff : ∀ k : Fin Kmax, P_k k ∈ EffectSet D := fun k => by
      refine ⟨(Matrix.posSemidef_diagonal_iff.mpr fun i => by split_ifs <;> simp).mul_mul_conjTranspose_same U, ?_⟩
      rw [Matrix.le_iff]
      have h1s : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
        have : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) = 1 := by
          ext a b; by_cases hab : a = b
          · subst hab; simp [Matrix.one_apply_eq]
          · simp [hab, Matrix.one_apply_ne hab]
        rw [this, Matrix.mul_one, hUU]
      have hdiff : (1 : Matrix (Fin D) (Fin D) ℂ) - P_k k =
          U * Matrix.diagonal (fun i =>
            if (2 : ℝ) ^ k.val < hω.1.isHermitian.eigenvalues i ∧
               hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ (k.val + 1) then (0 : ℂ) else 1) * star U := by
        conv_lhs => arg 1; rw [h1s]
        simp only [P_k, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b; by_cases hab : a = b
        · subst hab; simp; split_ifs <;> simp
        · simp [hab]
      rw [hdiff]
      exact (Matrix.posSemidef_diagonal_iff.mpr fun i => by split_ifs <;> simp).mul_mul_conjTranspose_same U
    -- Show matRpow ω t ≤ P_le1 + ∑ k : Fin Kmax, ((2^(k+1))^t) • P_k k!
    have hωt_le : matRpow ω t ≤ P_le1 + ∑ k : Fin Kmax, ((((2 : ℝ) ^ (k.val + 1)) ^ t : ℝ) : ℂ) • P_k k := by
      rw [Matrix.le_iff]
      have hωts : matRpow ω t = U * Matrix.diagonal (fun i =>
          ((if hω.1.isHermitian.eigenvalues i ≤ 0 then 0 else (hω.1.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) * star U := by
        simp only [matRpow, hω.1.isHermitian, ↓reduceDIte, U]
      have hRHS : P_le1 + ∑ k : Fin Kmax, ((((2 : ℝ) ^ (k.val + 1)) ^ t : ℝ) : ℂ) • P_k k =
          U * Matrix.diagonal (fun i =>
            (((if hω.1.isHermitian.eigenvalues i ≤ 1 then (1 : ℝ) else 0) +
              ∑ k : Fin Kmax, if (2 : ℝ) ^ k.val < hω.1.isHermitian.eigenvalues i ∧
                hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ (k.val + 1) then ((2 : ℝ) ^ (k.val + 1)) ^ t else 0 : ℝ) : ℂ)) * star U := by
        have hsum_P : ∑ k : Fin Kmax, ((((2 : ℝ) ^ (k.val + 1)) ^ t : ℝ) : ℂ) • P_k k =
            U * (∑ k : Fin Kmax, ((((2 : ℝ) ^ (k.val + 1)) ^ t : ℝ) : ℂ) •
              Matrix.diagonal (fun i =>
                if (2 : ℝ) ^ k.val < hω.1.isHermitian.eigenvalues i ∧
                   hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ (k.val + 1) then (1 : ℂ) else 0)) * star U := by
          simp only [P_k, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [hsum_P]
        simp only [P_le1, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext a b
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte, Complex.ofReal_add, Complex.ofReal_sum]
          congr 1
          · split_ifs <;> simp
          · refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> simp
        · simp [hab]
      have hdiff : P_le1 + ∑ k : Fin Kmax, ((((2 : ℝ) ^ (k.val + 1)) ^ t : ℝ) : ℂ) • P_k k - matRpow ω t =
          U * Matrix.diagonal (fun i =>
            ((((if hω.1.isHermitian.eigenvalues i ≤ 1 then (1 : ℝ) else 0) +
              ∑ k : Fin Kmax, if (2 : ℝ) ^ k.val < hω.1.isHermitian.eigenvalues i ∧
                hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ (k.val + 1) then ((2 : ℝ) ^ (k.val + 1)) ^ t else 0) -
              (if hω.1.isHermitian.eigenvalues i ≤ 0 then 0 else (hω.1.isHermitian.eigenvalues i) ^ t) : ℝ) : ℂ)) * star U := by
        rw [hRHS, hωts, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hdiff]
      refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
      refine Complex.nonneg_iff.mpr ⟨?_, by simp⟩
      rw [Complex.ofReal_re, sub_nonneg]
      set lam := hω.1.isHermitian.eigenvalues i
      by_cases hle0 : lam ≤ 0
      · simp only [hle0, ↓reduceIte]
        have hsum_nn : 0 ≤ ∑ k : Fin Kmax, if (2 : ℝ) ^ k.val < lam ∧ lam ≤ (2 : ℝ) ^ (k.val + 1)
            then ((2 : ℝ) ^ (k.val + 1)) ^ t else 0 :=
          Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
        have h1_nn : 0 ≤ if lam ≤ 1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · push Not at hle0
        simp only [not_le.mpr hle0, ↓reduceIte]
        by_cases hle1 : lam ≤ 1
        · simp only [hle1, ↓reduceIte]
          have hsum_nn : 0 ≤ ∑ k : Fin Kmax, if (2 : ℝ) ^ k.val < lam ∧ lam ≤ (2 : ℝ) ^ (k.val + 1)
              then ((2 : ℝ) ^ (k.val + 1)) ^ t else 0 :=
            Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
          have hpow1 : lam ^ t ≤ 1 := Real.rpow_le_one hle0.le hle1 ht.1.le
          linarith
        · push Not at hle1
          simp only [not_le.mpr hle1, ↓reduceIte, zero_add]
          -- Find k : Fin Kmax with 2^k < lam ≤ 2^(k+1)!
          have hex : ∃ k : Fin Kmax, (2 : ℝ) ^ k.val < lam ∧ lam ≤ (2 : ℝ) ^ (k.val + 1) := by
            have hKpos : 0 < Kmax := by
              by_contra h0; push Not at h0
              have hK0 : Kmax = 0 := Nat.le_zero.mp h0
              have := heig_ub i; rw [hK0, pow_zero] at this; linarith
            -- Pick the smallest m ≥ 1 with lam ≤ 2^m; since lam > 1 = 2^0 and lam ≤ 2^Kmax, 1 ≤ m ≤ Kmax!
            let S_nat : Set ℕ := {m | lam ≤ (2 : ℝ) ^ m}
            have hSne : S_nat.Nonempty := ⟨Kmax, heig_ub i⟩
            set m := Nat.find hSne
            have hm_spec : lam ≤ (2 : ℝ) ^ m := Nat.find_spec hSne
            have hm_le : m ≤ Kmax := Nat.find_min' hSne (heig_ub i)
            have hm_pos : 0 < m := by
              by_contra h0; push Not at h0
              have hm0 : m = 0 := Nat.le_zero.mp h0
              rw [hm0, pow_zero] at hm_spec; linarith
            have hm_prev : (2 : ℝ) ^ (m - 1) < lam :=
              not_le.mp (Nat.find_min hSne (Nat.sub_lt hm_pos zero_lt_one))
            refine ⟨⟨m - 1, by omega⟩, hm_prev, ?_⟩
            rwa [Nat.sub_add_cancel hm_pos]
          obtain ⟨k₀, hk₀⟩ := hex
          calc lam ^ t ≤ ((2 : ℝ) ^ (k₀.val + 1)) ^ t := Real.rpow_le_rpow hle0.le hk₀.2 ht.1.le
            _ = (if (2 : ℝ) ^ k₀.val < lam ∧ lam ≤ (2 : ℝ) ^ (k₀.val + 1)
                  then ((2 : ℝ) ^ (k₀.val + 1)) ^ t else 0) := by simp [hk₀]
            _ ≤ ∑ k : Fin Kmax, if (2 : ℝ) ^ k.val < lam ∧ lam ≤ (2 : ℝ) ^ (k.val + 1)
                  then ((2 : ℝ) ^ (k.val + 1)) ^ t else 0 :=
                Finset.single_le_sum (f := fun k : Fin Kmax =>
                  if (2 : ℝ) ^ k.val < lam ∧ lam ≤ (2 : ℝ) ^ (k.val + 1)
                  then ((2 : ℝ) ^ (k.val + 1)) ^ t else 0)
                  (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ k₀)
    -- Bound Tr(ρ_n P_le1) ≤ 1 ≤ K_n and ((2^(k+1))^t) * Tr(ρ_n P_k) ≤ 2^t * K_n ≤ 2 * K_n!
    have htr_le1 : trReal ρ_n P_le1 ≤ K_n h t := by
      have h1 := trReal_mono_right hρ_den.1 hPle1_eff.2
      rw [trReal_one_right, hρ_den.2, Complex.one_re] at h1
      exact le_trans h1 hK_ge1
    have htr_k : ∀ k : Fin Kmax, ((2 : ℝ) ^ (k.val + 1)) ^ t * trReal ρ_n (P_k k) ≤ 2 * K_n h t := by
      intro k
      by_cases hPk0 : P_k k = 0
      · rw [hPk0, trReal_comm]; simp [trReal]; positivity
      · -- 2^k • P_k k ≤ ω, so μ_B(P_k k) ≤ 2^{-k}!
        have hPk_le : (((2 : ℝ) ^ k.val : ℝ) : ℂ) • P_k k ≤ ω := by
          rw [Matrix.le_iff]
          have hωs : ω = U * Matrix.diagonal (fun i => (hω.1.isHermitian.eigenvalues i : ℂ)) * star U := by
            simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hω.1.isHermitian.spectral_theorem
          have hsm : (((2 : ℝ) ^ k.val : ℝ) : ℂ) • P_k k =
              U * Matrix.diagonal (fun i =>
                ((if (2 : ℝ) ^ k.val < hω.1.isHermitian.eigenvalues i ∧
                     hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ (k.val + 1)
                  then (2 : ℝ) ^ k.val else 0 : ℝ) : ℂ)) * star U := by
            simp only [P_k]
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
            congr 2; ext a b; by_cases hab : a = b
            · subst hab
              simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
              split_ifs <;> simp
            · simp [hab]
          have hdiff : ω - (((2 : ℝ) ^ k.val : ℝ) : ℂ) • P_k k =
              U * Matrix.diagonal (fun i =>
                ((hω.1.isHermitian.eigenvalues i -
                  (if (2 : ℝ) ^ k.val < hω.1.isHermitian.eigenvalues i ∧
                      hω.1.isHermitian.eigenvalues i ≤ (2 : ℝ) ^ (k.val + 1)
                   then (2 : ℝ) ^ k.val else 0) : ℝ) : ℂ)) * star U := by
            conv_lhs => arg 1; rw [hωs]
            rw [hsm, ← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext a b; by_cases hab : a = b
            · subst hab
              simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.ofReal_sub]
            · simp [hab]
          rw [hdiff]
          refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
          refine Complex.nonneg_iff.mpr ⟨?_, by simp⟩
          rw [Complex.ofReal_re, sub_nonneg]
          split_ifs with hc
          · exact hc.1.le
          · exact hω.1.eigenvalues_nonneg i
        have hμ_le : (2 : ℝ) ^ k.val * supportFunc h.B (P_k k) ≤ 1 := by
          obtain ⟨σ, hσB, hσeq, _⟩ := supportFunc_attained h.hB_ne h.hB_comp (P_k k)
          obtain ⟨σ', _, hσ'eq, hσ'max⟩ := supportFunc_attained h.hB_ne h.hB_comp ω
          rw [hσeq]
          calc (2 : ℝ) ^ k.val * trReal (P_k k) σ
              = trReal ((((2 : ℝ) ^ k.val : ℝ) : ℂ) • P_k k) σ := (trReal_smul_left _ _ _).symm
            _ ≤ trReal ω σ := trReal_mono_left (h.hB_sub hσB).1 hPk_le
            _ ≤ supportFunc h.B ω := hσ'eq ▸ hσ'max σ hσB
            _ ≤ 1 := hω.2
        have hμ_pos : 0 < supportFunc h.B (P_k k) := h.supportFunc_pos (hPk_eff k).1 hPk0
        have hpow_le : ((2 : ℝ) ^ (k.val + 1)) ^ t ≤ 2 * (supportFunc h.B (P_k k)) ^ (-t) := by
          have h1 : (2 : ℝ) ^ k.val ≤ (supportFunc h.B (P_k k))⁻¹ := by
            rw [← one_div, le_div_iff₀ hμ_pos]; linarith
          have h2 := Real.rpow_le_rpow (by positivity) h1 ht.1.le
          rw [Real.inv_rpow hμ_pos.le, ← Real.rpow_neg hμ_pos.le] at h2
          rw [pow_succ', Real.mul_rpow two_pos.le (by positivity)]
          have h2t : (2 : ℝ) ^ t ≤ 2 := by
            have := Real.rpow_le_rpow_of_exponent_le one_le_two ht.2.le; rwa [Real.rpow_one] at this
          exact mul_le_mul h2t h2 (Real.rpow_nonneg (by positivity) t) two_pos.le
        have hK_ge_ratio : trReal ρ_n (P_k k) / (supportFunc h.B (P_k k)) ^ t ≤ K_n h t := by
          have hmin_k : minAccept h.A (P_k k) = trReal ρ_n (P_k k) := by
            simp only [minAccept, hA, Set.image_singleton, csInf_singleton, trReal_comm]
          rw [← hmin_k]
          exact le_csSup hK_bdd ⟨P_k k, ⟨hPk_eff k, hPk0⟩, rfl⟩
        have htr_nn : 0 ≤ trReal ρ_n (P_k k) := trReal_nonneg hρ_den.1 (hPk_eff k).1
        calc ((2 : ℝ) ^ (k.val + 1)) ^ t * trReal ρ_n (P_k k)
            ≤ (2 * (supportFunc h.B (P_k k)) ^ (-t)) * trReal ρ_n (P_k k) :=
              mul_le_mul_of_nonneg_right hpow_le htr_nn
          _ = 2 * (trReal ρ_n (P_k k) / (supportFunc h.B (P_k k)) ^ t) := by
              rw [Real.rpow_neg hμ_pos.le, div_eq_mul_inv]; ring
          _ ≤ 2 * K_n h t := mul_le_mul_of_nonneg_left hK_ge_ratio two_pos.le
    -- Sum everything!
    have htr_sum : trReal ρ_n (P_le1 + ∑ k : Fin Kmax, ((((2 : ℝ) ^ (k.val + 1)) ^ t : ℝ) : ℂ) • P_k k) =
        trReal ρ_n P_le1 + ∑ k : Fin Kmax, ((2 : ℝ) ^ (k.val + 1)) ^ t * trReal ρ_n (P_k k) := by
      unfold trReal
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc trReal ρ_n (matRpow ω t)
        ≤ trReal ρ_n (P_le1 + ∑ k : Fin Kmax, ((((2 : ℝ) ^ (k.val + 1)) ^ t : ℝ) : ℂ) • P_k k) :=
          trReal_mono_right hρ_den.1 hωt_le
      _ = trReal ρ_n P_le1 + ∑ k : Fin Kmax, ((2 : ℝ) ^ (k.val + 1)) ^ t * trReal ρ_n (P_k k) := htr_sum
      _ ≤ K_n h t + ∑ _k : Fin Kmax, (2 * K_n h t) :=
          add_le_add htr_le1 (Finset.sum_le_sum fun k _ => htr_k k)
      _ = (1 + 2 * (Kmax : ℝ)) * K_n h t := by simp [Finset.sum_const]; ring
  -- Take sup over ω ∈ posPolar h.B and combine with Theorem 1(2)!
  set S : ℝ := sSup ((fun ω => minAccept h.A (matRpow ω t)) '' posPolar h.B)
  obtain ⟨hS_ge1, _, _⟩ := polarObj_bounds h ht.1 ht.2
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hS_le : S ≤ (1 + 2 * (Kmax : ℝ)) * K_n h t :=
    csSup_le ⟨minAccept h.A (matRpow 1 t), 1, one_mem_posPolar h, rfl⟩
      (by rintro _ ⟨ω, hω, rfl⟩; exact hω_ub ω hω)
  have hlog := Real.log_le_log hS_pos hS_le
  rw [Real.log_mul (by positivity) hK_pos.ne'] at hlog
  have hphi_le : phiN h t ≤ fenchelConj (finiteExp h.A h.B n) t + Real.log (1 + 2 * (Kmax : ℝ)) / (n : ℝ) := by
    rw [phiN, hconj_eq]
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    have hL : Real.log S / (n : ℝ) = 1 / (n : ℝ) * Real.log S := by ring
    have hR : (Real.log (1 + 2 * (Kmax : ℝ)) + Real.log (K_n h t)) / (n : ℝ) =
        1 / (n : ℝ) * Real.log (K_n h t) + Real.log (1 + 2 * (Kmax : ℝ)) / (n : ℝ) := by ring
    linarith
  have hpart2 := ((theorem1_part2_sand_meas_lip h).1 t ht).2
  have hv_pos : (0 : ℝ) < v_n n c₀ := by simp only [v_n]; positivity
  have hlog_mul : Real.log (4 * (v_n n c₀ : ℝ) * (1 + 2 * (Kmax : ℝ))) =
      Real.log (4 * (v_n n c₀ : ℝ)) + Real.log (1 + 2 * (Kmax : ℝ)) :=
    Real.log_mul (by positivity) (by positivity)
  rw [hlog_mul, add_div]
  linarith

/-- **Theorem 1(4) (Singleton biconjugate limit)**:
whenever `H n` has singleton null `(H n).A = {ρ n}` and `d_{α, n} → d(α)` for all `α > 1`,
`s_n^{**}(r) → H(r)` for every `r ∈ ℝ`. -/
theorem theorem1_part4_singleton_limit {D : ℕ → ℕ} {c₀ : ℝ}
    (H : ∀ n : ℕ, BlockHypothesis (D n) (n + 1) c₀)
    (ρ : ∀ n : ℕ, Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (hA : ∀ n : ℕ, (H n).A = {ρ n})
    {d : ℝ → ℝ}
    (hd : ∀ α : ℝ, 1 < α → Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds (d α)))
    (r : ℝ) :
    let s : ℕ → ℝ → ℝ := fun n => finiteExp (H n).A (H n).B (n + 1)
    Filter.Tendsto (fun n => fenchelBiconj (s n) r) Filter.atTop (nhds (hoeffdingAntiDiv d r)) := by
  intro s
  have hc₀ : 0 ≤ c₀ := (H 0).hc₀
  -- Step 1: On (0, 1), s_n^*(t) = fenchelConj (s n) t is c₀-Lipschitz and converges pointwise to Φ(t) = t * d(1/(1-t)),
  -- hence uniformly on (0, 1)!
  set Φ : ℝ → ℝ := fun t => t * d (1 / (1 - t))
  -- Pointwise convergence s_n^*(t) → Φ(t) for every t ∈ (0, 1):
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n => fenchelConj (s n) t) Filter.atTop (nhds (Φ t)) := by
    intro t ht
    set α : ℝ := 1 / (1 - t)
    have hα : 1 < α := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
    have htd : Filter.Tendsto (fun n => t * dAlphaN (H n) α) Filter.atTop (nhds (Φ t)) :=
      tendsto_const_nhds.mul (hd α hα)
    have herr : Filter.Tendsto (fun n : ℕ =>
        Real.log (4 * (v_n (n + 1) c₀ : ℝ) * (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ))) /
          ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      -- Bound the argument of log by C * (n + 1)^2, so log(...) / (n + 1) ≤ (log C + 2 log(n+1)) / (n+1) → 0!
      have hlog_div : Filter.Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
          simpa using h1
        exact h2.comp (Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨Nat.ceil (max b 0), fun n hn => by
            have : max b 0 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
            have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            linarith [le_max_left b 0]⟩)
      set C : ℝ := 4 * (c₀ / Real.log 2 + 3) * (1 + 2 * (c₀ / Real.log 2 + 1))
      have hC_pos : 0 < C := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have : 0 ≤ c₀ / Real.log 2 := div_nonneg hc₀ hlog2.le
        positivity
      have hupper : Filter.Tendsto (fun n : ℕ => (Real.log C + 2 * Real.log ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => Real.log C / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        have h2 : Filter.Tendsto (fun n : ℕ => 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
            Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hlog_div
        have h3 := h1.add h2
        simp only [add_zero] at h3
        refine h3.congr fun n => ?_; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n => ?_) (fun n => ?_)
      · have hv_ge1 : (1 : ℝ) ≤ v_n (n + 1) c₀ := by simp only [v_n]; push_cast; linarith
        have harg_ge1 : 1 ≤ 4 * (v_n (n + 1) c₀ : ℝ) *
            (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ)) := by
          have : (0 : ℝ) ≤ Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) := Nat.cast_nonneg _
          nlinarith
        exact div_nonneg (Real.log_nonneg harg_ge1) (Nat.cast_nonneg _)
      · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hceil_ub : (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ) ≤
            (c₀ / Real.log 2 + 1) * ((n + 1 : ℕ) : ℝ) := by
          have h1 : (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ) <
              ((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2 + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hn1_pos.le hc₀) hlog2.le)
          have h2 : ((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2 = (c₀ / Real.log 2) * ((n + 1 : ℕ) : ℝ) := by ring
          nlinarith
        have hv_ub : (v_n (n + 1) c₀ : ℝ) ≤ (c₀ / Real.log 2 + 3) * ((n + 1 : ℕ) : ℝ) := by
          simp only [v_n]
          push_cast at hceil_ub hn1 ⊢
          nlinarith
        have harg_ub : 4 * (v_n (n + 1) c₀ : ℝ) *
            (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ)) ≤
            C * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : 1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ) ≤
              (1 + 2 * (c₀ / Real.log 2 + 1)) * ((n + 1 : ℕ) : ℝ) := by nlinarith
          have h2 : 0 ≤ 4 * (v_n (n + 1) c₀ : ℝ) := by positivity
          have h3 : 0 ≤ 1 + 2 * (c₀ / Real.log 2 + 1) := by
            have : 0 ≤ c₀ / Real.log 2 := div_nonneg hc₀ hlog2.le; positivity
          have h4 : 0 ≤ (c₀ / Real.log 2 + 3) * ((n + 1 : ℕ) : ℝ) := by
            have : 0 ≤ c₀ / Real.log 2 := div_nonneg hc₀ hlog2.le; positivity
          calc 4 * (v_n (n + 1) c₀ : ℝ) * (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ))
              ≤ 4 * ((c₀ / Real.log 2 + 3) * ((n + 1 : ℕ) : ℝ)) *
                  ((1 + 2 * (c₀ / Real.log 2 + 1)) * ((n + 1 : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hv_ub (by norm_num)) h1 (by positivity) (by positivity)
            _ = C * ((n + 1 : ℕ) : ℝ) ^ 2 := by simp only [C]; ring
        have harg_pos : 0 < 4 * (v_n (n + 1) c₀ : ℝ) *
            (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ)) := by
          have : (0 : ℝ) < v_n (n + 1) c₀ := by simp only [v_n]; positivity
          positivity
        have hlog := Real.log_le_log harg_pos harg_ub
        have hlog_rhs : Real.log (C * ((n + 1 : ℕ) : ℝ) ^ 2) =
            Real.log C + 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
          rw [Real.log_mul hC_pos.ne' (pow_pos hn1_pos 2).ne', Real.log_pow]; norm_num
        linarith
    have hsub : Filter.Tendsto (fun n : ℕ =>
        t * dAlphaN (H n) (1 / (1 - t)) -
        Real.log (4 * (v_n (n + 1) c₀ : ℝ) * (1 + 2 * (Nat.ceil (((n + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ))) /
          ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds (Φ t)) := by
      simpa only [sub_zero] using htd.sub herr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub htd
      (fun n => (theorem1_part4_singleton_collapse (H n) (hA n) ht).1)
      (fun n => (theorem1_part4_singleton_collapse (H n) (hA n) ht).2)
  -- Step 2: Uniform c₀-Lipschitzness of s_n^* and Φ on (0, 1) implies uniform convergence on (0, 1)!
  have hsn_lip : ∀ n, ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1,
      |fenchelConj (s n) t₁ - fenchelConj (s n) t₂| ≤ c₀ * |t₁ - t₂| := fun n t₁ ht₁ t₂ ht₂ => by
    have hdual_inc := (H n).lemma1_basic_sn.2.2.2.2.2.2
    rcases le_total t₁ t₂ with hle | hle
    · have := hdual_inc t₁ ht₁ t₂ ht₂ hle
      rw [abs_of_nonpos (by linarith [this.1]), abs_of_nonpos (by linarith), neg_sub, neg_sub]
      exact this.2
    · have := hdual_inc t₂ ht₂ t₁ ht₁ hle
      rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith)]
      exact this.2
  have hΦ_lip : ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1,
      |Φ t₁ - Φ t₂| ≤ c₀ * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    have htend : Filter.Tendsto (fun n => |fenchelConj (s n) t₁ - fenchelConj (s n) t₂|)
        Filter.atTop (nhds |Φ t₁ - Φ t₂|) :=
      ((hpt t₁ ht₁).sub (hpt t₂ ht₂)).abs
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => hsn_lip n t₁ ht₁ t₂ ht₂)
  -- Uniform convergence on (0, 1) via a finite grid of mesh δ = ε / (4 * (c₀ + 1))!
  have hunif : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |fenchelConj (s n) t - Φ t| < ε := by
    intro ε hε
    set M : ℕ := Nat.ceil (4 * (c₀ + 1) / ε) + 2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by simp only [M]; positivity
    have hmesh : c₀ / (M : ℝ) < ε / 4 := by
      have h1 : 4 * (c₀ + 1) / ε ≤ (M : ℝ) := by
        simp only [M]; push_cast; linarith [Nat.le_ceil (4 * (c₀ + 1) / ε)]
      have h2 : 4 * (c₀ + 1) ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp h1
      rw [div_lt_iff₀ hM_pos]; nlinarith
    -- Finite grid points g k = (k + 1) / M for k : Fin (M - 1), all in (0, 1)!
    have hgrid_mem : ∀ k : Fin (M - 1), ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro k
      refine ⟨by positivity, (div_lt_one hM_pos).mpr ?_⟩
      exact_mod_cast (show k.val + 1 < M by omega)
    have hfin : ∀ᶠ n in Filter.atTop, ∀ k : Fin (M - 1),
        |fenchelConj (s n) (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) - Φ (((k.val + 1 : ℕ) : ℝ) / (M : ℝ))| < ε / 2 := by
      rw [Filter.eventually_all]
      intro k
      have ht := hpt _ (hgrid_mem k)
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨N, hN⟩ := ht (ε / 2) (half_pos hε)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      simpa [Real.dist_eq] using hN n hn
    filter_upwards [hfin] with n hn t ht
    -- Find k : Fin (M - 1) with |t - (k + 1)/M| ≤ 1/M!
    have hex_k : ∃ k : Fin (M - 1), |t - ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
      set j : ℕ := Nat.floor (t * (M : ℝ))
      by_cases hj0 : j = 0
      · refine ⟨⟨0, by simp only [M]; omega⟩, ?_⟩
        have hlt1 : t * (M : ℝ) < 1 := by
          have h1 : t * (M : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one (t * (M : ℝ))
          rw [hj0] at h1; simpa using h1
        have ht_le : t ≤ 1 / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hlt1.le
        rw [abs_le]; constructor <;> push_cast <;> linarith [ht.1]
      · by_cases hjM : j ≤ M - 1
        · refine ⟨⟨j - 1, by omega⟩, ?_⟩
          have hj_le : (j : ℝ) ≤ t * (M : ℝ) := Nat.floor_le (mul_nonneg ht.1.le hM_pos.le)
          have hj_lt : t * (M : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          have hsub : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by
            have : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
            exact_mod_cast this
          rw [hsub, abs_le]
          constructor
          · have : (j : ℝ) / (M : ℝ) ≤ t := (div_le_iff₀ hM_pos).mpr hj_le
            linarith [div_nonneg one_pos.le hM_pos.le]
          · have : t - (j : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM_pos]; linarith
            linarith
        · -- j ≥ M impossible since t < 1 => t * M < M!
          exfalso
          have hj_le : (j : ℝ) ≤ t * (M : ℝ) := Nat.floor_le (mul_nonneg ht.1.le hM_pos.le)
          have hlt : t * (M : ℝ) < (M : ℝ) := by nlinarith [ht.2]
          have : (M : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show M ≤ j by omega)
          linarith
    obtain ⟨k, hk⟩ := hex_k
    set g := ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)
    have h1 := hsn_lip n t ht g (hgrid_mem k)
    have h2 := hΦ_lip t ht g (hgrid_mem k)
    have h3 := hn k
    have h4 : c₀ * |t - g| ≤ c₀ / (M : ℝ) := by
      calc c₀ * |t - g| ≤ c₀ * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hk hc₀
        _ = c₀ / (M : ℝ) := by ring
    have htri : |fenchelConj (s n) t - Φ t| ≤
        |fenchelConj (s n) t - fenchelConj (s n) g| + |fenchelConj (s n) g - Φ g| + |Φ g - Φ t| := by
      calc |fenchelConj (s n) t - Φ t|
          = |(fenchelConj (s n) t - fenchelConj (s n) g) + ((fenchelConj (s n) g - Φ g) + (Φ g - Φ t))| := by ring_nf
        _ ≤ |fenchelConj (s n) t - fenchelConj (s n) g| + |(fenchelConj (s n) g - Φ g) + (Φ g - Φ t)| := abs_add_le _ _
        _ ≤ |fenchelConj (s n) t - fenchelConj (s n) g| + (|fenchelConj (s n) g - Φ g| + |Φ g - Φ t|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = _ := by ring
    rw [abs_sub_comm (Φ g) (Φ t)] at htri
    linarith
  -- Step 3: Show s_n^{**}(r) = sSup_{t ∈ (0, 1)} (t r - s_n^*(t))!
  have hbiconj_Ioo : ∀ n, fenchelBiconj (s n) r =
      sSup ((fun t : ℝ => t * r - fenchelConj (s n) t) '' Set.Ioo (0 : ℝ) 1) := by
    intro n
    have hconj_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove (Set.range fun x : ℝ => t * x - s n x) := by
      intro t ht
      obtain ⟨hzero, hbounds, _, _, hsat, _, _⟩ := (H n).lemma1_basic_sn
      refine ⟨c₀, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only [s]
      by_cases hx0 : x ≤ 0
      · rw [hzero x hx0, sub_zero]; nlinarith [ht.1, hc₀]
      · push Not at hx0
        by_cases hxc : x ≤ c₀
        · nlinarith [ht.2, (hbounds x).1]
        · push Not at hxc
          rw [hsat x hxc.le]; nlinarith [ht.2, hc₀, (hbounds c₀).1]
    have hconj_0 : fenchelConj (s n) 0 = 0 := by
      obtain ⟨hzero, hbounds, _, _, _, _, _⟩ := (H n).lemma1_basic_sn
      apply le_antisymm
      · refine csSup_le ⟨0 * 0 - s n 0, 0, rfl⟩ ?_
        rintro _ ⟨x, rfl⟩; dsimp only [s]; simp [(hbounds x).1]
      · have h0 := le_csSup (hconj_bdd 0 ⟨le_rfl, zero_le_one⟩) ⟨0, rfl⟩
        dsimp only [s] at h0; rw [hzero 0 le_rfl] at h0
        unfold fenchelConj; simpa [s] using h0
    have hconj_le_conv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, fenchelConj (s n) t ≤ t * fenchelConj (s n) 1 := by
      intro t ht
      refine csSup_le ⟨t * 0 - s n 0, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩; dsimp only [s]
      have h1 : 1 * x - s n x ≤ fenchelConj (s n) 1 := le_csSup (hconj_bdd 1 ⟨zero_le_one, le_rfl⟩) ⟨x, rfl⟩
      have hx_nn := ((H n).lemma1_basic_sn.2.1 x).1
      nlinarith [ht.1, ht.2]
    have hconj_t_ub : ∀ t ∈ Set.Ioo (0 : ℝ) 1, fenchelConj (s n) t ≤ t * c₀ := by
      intro t ht
      obtain ⟨hzero, hbounds, _, _, hsat, _, _⟩ := (H n).lemma1_basic_sn
      refine csSup_le ⟨t * 0 - s n 0, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩; dsimp only [s]
      by_cases hx0 : x ≤ 0
      · rw [hzero x hx0, sub_zero]; nlinarith [ht.1, hc₀]
      · push Not at hx0
        by_cases hxc : x ≤ c₀
        · nlinarith [ht.1, (hbounds x).1]
        · push Not at hxc
          rw [hsat x hxc.le]; nlinarith [ht.1, ht.2, hc₀, (hbounds c₀).1]
    have hbdd_Icc : BddAbove ((fun t : ℝ => t * r - fenchelConj (s n) t) '' Set.Icc (0 : ℝ) 1) := by
      refine ⟨s n r, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only
      have hle : t * r - s n r ≤ fenchelConj (s n) t := le_csSup (hconj_bdd t ht) ⟨r, rfl⟩
      linarith
    have hbdd_Ioo : BddAbove ((fun t : ℝ => t * r - fenchelConj (s n) t) '' Set.Ioo (0 : ℝ) 1) :=
      hbdd_Icc.mono (Set.image_mono Set.Ioo_subset_Icc_self)
    apply le_antisymm
    · refine csSup_le ⟨0 * r - fenchelConj (s n) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; dsimp only
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · -- t = 0: limit as u ↓ 0 of u * r - s_n^*(u) ≥ u * (r - c₀) → 0!
        rw [zero_mul, hconj_0, sub_zero]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        set u : ℝ := min (1 / 2) (ε / (|r| + c₀ + 1))
        have hu0 : 0 < u := lt_min (by norm_num) (div_pos hε (by positivity))
        have hu1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hle := le_csSup hbdd_Ioo ⟨u, ⟨hu0, hu1⟩, rfl⟩
        have hcu := hconj_t_ub u ⟨hu0, hu1⟩
        have hu_le : u * (|r| + c₀ + 1) ≤ ε := by
          have := min_le_right (1 / 2 : ℝ) (ε / (|r| + c₀ + 1))
          exact (le_div_iff₀ (by positivity)).mp this
        have hneg : -u * |r| ≤ u * r := by
          have := neg_abs_le r; nlinarith [hu0]
        nlinarith [hu0]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · -- t = 1: limit as u ↑ 1 of u * r - s_n^*(u) ≥ u * (r - s_n^*(1)) → r - s_n^*(1)!
          rw [one_mul]
          refine le_of_forall_pos_le_add fun ε hε => ?_
          set δ : ℝ := min (1 / 2) (ε / (|r - fenchelConj (s n) 1| + 1))
          have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
          have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
          set u : ℝ := 1 - δ
          have hu0 : 0 < u := by linarith
          have hu1 : u < 1 := by linarith
          have hle := le_csSup hbdd_Ioo ⟨u, ⟨hu0, hu1⟩, rfl⟩
          have hcu := hconj_le_conv u ⟨hu0, hu1⟩
          have hδ_le : δ * (|r - fenchelConj (s n) 1| + 1) ≤ ε := by
            have := min_le_right (1 / 2 : ℝ) (ε / (|r - fenchelConj (s n) 1| + 1))
            exact (le_div_iff₀ (by positivity)).mp this
          have h1 : (r - fenchelConj (s n) 1) - (u * r - fenchelConj (s n) u) ≤ δ * |r - fenchelConj (s n) 1| := by
            have hsub : (r - fenchelConj (s n) 1) - u * (r - fenchelConj (s n) 1) = δ * (r - fenchelConj (s n) 1) := by
              simp only [u]; ring
            have habs := le_abs_self (r - fenchelConj (s n) 1)
            nlinarith [hδ0]
          nlinarith [hδ0]
        · exact le_csSup hbdd_Ioo ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · exact csSup_le_csSup hbdd_Icc ⟨_, 1 / 2, by norm_num, rfl⟩ (Set.image_mono Set.Ioo_subset_Icc_self)
  -- Step 4: Uniform convergence of f_n(t) = t r - s_n^*(t) to g(t) = t r - Φ(t) on (0, 1) implies sSup f_n → sSup g!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := hunif (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, hbiconj_Ioo n]
  have hbdd_H : BddAbove ((fun t : ℝ => t * r - Φ t) '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨max r 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hΦ_nn : 0 ≤ Φ t := by
      have hge0 : ∀ k, 0 ≤ fenchelConj (s k) t := fun k => by
        obtain ⟨hzero, hbounds, _, _, hsat, _, _⟩ := (H k).lemma1_basic_sn
        have hbdd : BddAbove (Set.range fun x : ℝ => t * x - s k x) := by
          refine ⟨c₀, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only [s]
          by_cases hx0 : x ≤ 0
          · rw [hzero x hx0, sub_zero]; nlinarith [ht.1, hc₀]
          · push Not at hx0
            by_cases hxc : x ≤ c₀
            · nlinarith [ht.2, (hbounds x).1]
            · push Not at hxc
              rw [hsat x hxc.le]; nlinarith [ht.2, hc₀, (hbounds c₀).1]
        have h0 := le_csSup hbdd ⟨0, rfl⟩
        dsimp only [s] at h0; rw [hzero 0 le_rfl] at h0
        unfold fenchelConj; simpa [s] using h0
      exact ge_of_tendsto (hpt t ht) (Filter.Eventually.of_forall hge0)
    nlinarith [ht.1, ht.2, le_max_left r 0, le_max_right r 0]
  have hbdd_sn : BddAbove ((fun t : ℝ => t * r - fenchelConj (s n) t) '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨hoeffdingAntiDiv d r + ε / 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h2 := (abs_lt.mp (hN n hn t ht)).1
    have h3 : t * r - Φ t ≤ hoeffdingAntiDiv d r := le_csSup hbdd_H ⟨t, ht, rfl⟩
    linarith
  have hle1 : sSup ((fun t : ℝ => t * r - fenchelConj (s n) t) '' Set.Ioo (0 : ℝ) 1) ≤
      hoeffdingAntiDiv d r + ε / 2 := by
    refine csSup_le ⟨_, 1 / 2, by norm_num, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have h2 := (abs_lt.mp (hN n hn t ht)).1
    have h3 : t * r - Φ t ≤ hoeffdingAntiDiv d r := le_csSup hbdd_H ⟨t, ht, rfl⟩
    linarith
  have hle2 : hoeffdingAntiDiv d r ≤
      sSup ((fun t : ℝ => t * r - fenchelConj (s n) t) '' Set.Ioo (0 : ℝ) 1) + ε / 2 := by
    refine csSup_le ⟨_, 1 / 2, by norm_num, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have h2 := (abs_lt.mp (hN n hn t ht)).2
    have h3 : t * r - fenchelConj (s n) t ≤
        sSup ((fun u : ℝ => u * r - fenchelConj (s n) u) '' Set.Ioo (0 : ℝ) 1) :=
      le_csSup hbdd_sn ⟨t, ht, rfl⟩
    linarith
  rw [abs_lt]; constructor <;> linarith

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end