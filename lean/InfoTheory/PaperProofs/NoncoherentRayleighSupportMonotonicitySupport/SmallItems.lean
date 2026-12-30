import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.OptimalKKT
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.LogMeanSurvival

/-!
# Item 9: Proposition 2 for Actual Optimal Laws and Exact Zero Count in Lemma 3

Closes Handover Item 9:
- **Proposition 2 (`monotone_weighted_rate_transform_actual`):** For every `a ∈ ℝ`,
  `P ↦ (1 / c(P)) ∫ (r² + a²)⁻¹ dμ_P` is strictly increasing on `(0, ∞)` for the actual
  optimal laws `μ_P` and scales `c(P) = exp(-h - J(C'(P)))`.
- **Lemma 3 (`saturated_eventual_sign_exact`):** Under the hypotheses of Lemma 3, `N` has
  exact zero count `M_max = 2m - 2 + d_last` on `(0, ∞)` (all simple, and no other positive
  zeros) together with the saturated eventual-sign rule.
-/

open Filter MeasureTheory Set Polynomial
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Proposition 2 for Actual Optimal Laws -/

/-- Weighted rate transform `T_a(P) = c(P)⁻¹ ∑_i p_i(P) / (r_i(P)² + a²)` for the actual
optimal law `μ_P` at power `P > 0`. -/
noncomputable def optWeightedRateTransform (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    (a : ℝ) : ℝ :=
  weightedRateTransform (opt.law P hP).toFiniteRateInput (optScaleM opt P)⁻¹ a

/-- **Proposition 2 (Strict Monotonicity of Weighted Rate Transforms, actual optimal laws):**
For every `a ∈ ℝ` and `0 < P₁ < P₂`, `T_a(P₁) < T_a(P₂)`. -/
theorem monotone_weighted_rate_transform_actual (opt : CitedOptimalLaw)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hlt : P₁ < P₂) (a : ℝ) :
    optWeightedRateTransform opt hP₁ a < optWeightedRateTransform opt hP₂ a := by
  have : NeZero (opt.card P₁) := ⟨(opt.card_pos hP₁).ne'⟩
  have : NeZero (opt.card P₂) := ⟨(opt.card_pos hP₂).ne'⟩
  let μ₁ := (opt.law P₁ hP₁).toFiniteRateInput
  let μ₂ := (opt.law P₂ hP₂).toFiniteRateInput
  let M₁ := optScaleM opt P₁
  let M₂ := optScaleM opt P₂
  let c₁ := M₁⁻¹
  let c₂ := M₂⁻¹
  let lam₁ := deriv rayleighCapacity P₁
  let lam₂ := deriv rayleighCapacity P₂
  have hc₁ : 0 < c₁ := inv_pos.mpr (Real.exp_pos _)
  have hc₂ : 0 < c₂ := inv_pos.mpr (Real.exp_pos _)
  have hlam : lam₂ < lam₁ := deriv_rayleighCapacity_strictAntiOn opt hP₁ hP₂ hlt
  have hkkt1 := optimal_contactLaplace_kkt opt hP₁
  have hkkt2 := optimal_contactLaplace_kkt opt hP₂
  -- Helper identity: ∫ p_z(t) (log((f₂/c₂)/(f₁/c₁)) + (lam₂ - lam₁) t) dt = z L₂(z) - z L₁(z)
  have hpair : ∀ {z : ℝ} (hz : 0 < z),
      ∫ t in Ioi (0 : ℝ), expChannelPdf z t *
        (Real.log ((finiteOutputPdf μ₂ t / c₂) / (finiteOutputPdf μ₁ t / c₁)) +
          (lam₂ - lam₁) * t) =
      z * contactLaplace (optCoeffs opt hP₂) (opt.law P₂ hP₂).r lam₂ z -
      z * contactLaplace (optCoeffs opt hP₁) (opt.law P₁ hP₁).r lam₁ z := by
    intro z hz
    have hid1 := (kkt_laplace_identity μ₁ (optDualJ opt P₁) lam₁ hz).2
    have hid2 := (kkt_laplace_identity μ₂ (optDualJ opt P₂) lam₂ hz).2
    change _ = z * contactLaplace (fun i => Real.exp (rayleighH + optDualJ opt P₂) * (μ₂.p i * μ₂.r i))
        μ₂.r lam₂ z -
      z * contactLaplace (fun i => Real.exp (rayleighH + optDualJ opt P₁) * (μ₁.p i * μ₁.r i))
        μ₁.r lam₁ z
    rw [hid2, hid1]
    have hint : ∀ {k : ℕ} [NeZero k] (μ : FiniteRateInput k) {c lam : ℝ} (hc : 0 < c),
        IntegrableOn (fun t => expChannelPdf z t *
          Real.log (finiteOutputPdf μ t / kktRefDensity c lam t)) (Ioi (0 : ℝ)) := by
      intro k _ μ c lam hc
      have hcongr : (fun t => expChannelPdf z t * Real.log (finiteOutputPdf μ t / kktRefDensity c lam t))
          =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => (expChannelPdf z t * Real.log (finiteOutputPdf μ t) -
            Real.log c * expChannelPdf z t) +
            (lam * (expChannelPdf z t * t) + expChannelPdf z t * Real.log t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hg : 0 < kktRefDensity c lam t := div_pos (mul_pos hc (Real.exp_pos _)) ht
        rw [Real.log_div (finiteOutputPdf_pos μ t).ne' hg.ne']
        unfold kktRefDensity
        rw [Real.log_div (mul_pos hc (Real.exp_pos _)).ne' ht.ne',
          Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have h1 := integrable_expChannelPdf_mul_log_finiteOutputPdf μ hz
      have h2 : IntegrableOn (fun t => Real.log c * expChannelPdf z t) (Ioi (0 : ℝ)) := by
        have : (fun t => Real.log c * expChannelPdf z t) = fun t => (Real.log c * z) * Real.exp (-z * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_exp_rate hz).const_mul _
      have h3 : IntegrableOn (fun t => lam * (expChannelPdf z t * t)) (Ioi (0 : ℝ)) := by
        have : (fun t => lam * (expChannelPdf z t * t)) = fun t => (lam * z) * (Real.exp (-z * t) * t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_time_exp_rate hz).const_mul _
      have h4 : IntegrableOn (fun t => expChannelPdf z t * Real.log t) (Ioi (0 : ℝ)) := by
        have : (fun t => expChannelPdf z t * Real.log t) = fun t => z * (Real.exp (-z * t) * Real.log t) := by
          ext t; unfold expChannelPdf; ring
        rw [this]; exact (integrable_log_exp_rate hz).const_mul _
      exact ((h1.sub h2).add (h3.add h4)).congr hcongr.symm
    change _ = (∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (finiteOutputPdf μ₂ t / kktRefDensity c₂ lam₂ t)) -
      (∫ t in Ioi (0 : ℝ), expChannelPdf z t * Real.log (finiteOutputPdf μ₁ t / kktRefDensity c₁ lam₁ t))
    rw [← integral_sub (hint μ₂ hc₂) (hint μ₁ hc₁)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hf1 := finiteOutputPdf_pos μ₁ t
    have hf2 := finiteOutputPdf_pos μ₂ t
    have hg1 : 0 < kktRefDensity c₁ lam₁ t := div_pos (mul_pos hc₁ (Real.exp_pos _)) ht
    have hg2 : 0 < kktRefDensity c₂ lam₂ t := div_pos (mul_pos hc₂ (Real.exp_pos _)) ht
    rw [Real.log_div (div_pos hf2 hc₂).ne' (div_pos hf1 hc₁).ne',
      Real.log_div hf2.ne' hc₂.ne', Real.log_div hf1.ne' hc₁.ne',
      Real.log_div hf2.ne' hg2.ne', Real.log_div hf1.ne' hg1.ne']
    unfold kktRefDensity
    rw [Real.log_div (mul_pos hc₂ (Real.exp_pos _)).ne' ht.ne',
      Real.log_div (mul_pos hc₁ (Real.exp_pos _)).ne' ht.ne',
      Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_mul hc₁.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    ring
  -- Check hne: f₂ / c₂ ≠ f₁ / c₁ at some t₀ > 0
  have hne : ∃ t₀ > 0, finiteOutputPdf μ₂ t₀ / c₂ ≠ finiteOutputPdf μ₁ t₀ / c₁ := by
    by_contra hall; push Not at hall
    have hc_eq : c₂⁻¹ = c₁⁻¹ := by
      have h1 : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ₂ t / c₂ = c₂⁻¹ := by
        simp_rw [div_eq_mul_inv]; rw [integral_mul_const, integral_finiteOutputPdf μ₂, one_mul]
      have h2 : ∫ t in Ioi (0 : ℝ), finiteOutputPdf μ₁ t / c₁ = c₁⁻¹ := by
        simp_rw [div_eq_mul_inv]; rw [integral_mul_const, integral_finiteOutputPdf μ₁, one_mul]
      rw [← h1, ← h2]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hall t ht
    have hc12 : c₂ = c₁ := inv_injective hc_eq
    have hpdf_eq : ∀ t > 0, finiteOutputPdf μ₂ t = finiteOutputPdf μ₁ t := fun t ht => by
      have h := hall t ht; rw [hc12, div_eq_mul_inv, div_eq_mul_inv] at h
      exact mul_right_cancel₀ (inv_ne_zero hc₁.ne') h
    have hmean : finiteMeanPower μ₂ = finiteMeanPower μ₁ := by
      rw [← integral_t_mul_finiteOutputPdf μ₂, ← integral_t_mul_finiteOutputPdf μ₁]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hpdf_eq t ht]
    rw [optimal_meanPower_eq opt hP₂, optimal_meanPower_eq opt hP₁] at hmean
    linarith
  exact monotone_weighted_rate_transform μ₁ μ₂ hc₁ hc₂ hlam
    (fun i => by
      rw [hpair (μ₂.hr_pos i), hkkt2.2.1 i, mul_zero, zero_sub, neg_nonpos]
      exact mul_nonneg (μ₂.hr_pos i).le (hkkt1.1 (μ₂.r i) ⟨μ₂.hr_pos i, μ₂.hr_le_one i⟩))
    (fun j => by
      rw [hpair (μ₁.hr_pos j), hkkt1.2.1 j, mul_zero, sub_zero]
      exact mul_nonneg (μ₁.hr_pos j).le (hkkt2.1 (μ₁.r j) ⟨μ₁.hr_pos j, μ₁.hr_le_one j⟩))
    hne a

/-! ### Lemma 3: Exact Zero Count `M_max` + Eventual Sign Rule -/

/-- **Lemma 3 (Saturated Eventual-Sign Propagation with Exact Zero Count):**
Under the hypotheses of `saturated_eventual_sign`, `expPoly P r` has **exact** zero count
`M_max = 2m - 2 + d_last` on `(0, ∞)` (all simple positive zeros, and no other positive zeros),
and satisfies the eventual-sign rule as `t → ∞`. -/
theorem saturated_eventual_sign_exact {m : ℕ} (hm : 2 ≤ m)
    (P : Fin m → Polynomial ℝ) (r : Fin m → ℝ) (d_last : ℕ)
    (hr_anti : StrictAnti r)
    (hd_last : d_last = 0 ∨ d_last = 1)
    (hdeg_init : ∀ i : Fin m, i.1 < m - 1 → (P i).natDegree ≤ 1)
    (hdeg_last : (P ⟨m - 1, by omega⟩).natDegree ≤ d_last)
    (j : Fin m) (hj : j.1 < m - 1)
    (hβ : (P j).coeff 1 ≠ 0)
    (hsign : HasAtLeastSignChanges (expPoly P r) (2 * m - 2 + d_last)) :
    (∃ t : Fin (2 * m - 2 + d_last) → ℝ,
      StrictMono t ∧
      (∀ i, 0 < t i) ∧
      (∀ i, expPoly P r (t i) = 0) ∧
      (∀ i, deriv (expPoly P r) (t i) ≠ 0) ∧
      (∀ x > 0, expPoly P r x = 0 → ∃ i, x = t i)) ∧
    (∀ᶠ t in atTop,
      0 < (if d_last = 1 then (P j).coeff 1 else -(P j).coeff 1) * expPoly P r t) := by
  classical
  refine ⟨?_, saturated_eventual_sign hm P r d_last hr_anti hd_last hdeg_init hdeg_last j hj hβ hsign⟩
  let d : Fin m → ℕ := fun i => if i.1 < m - 1 then 1 else d_last
  let Mmax := 2 * m - 2 + d_last
  have hMmax_eq : (∑ i : Fin m, (d i + 1)) - 1 = Mmax := by
    have hsum : ∑ i : Fin m, (d i + 1) = 2 * (m - 1) + (d_last + 1) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), (d i + 1) = 2 * (m - 1) := by
        calc ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), (d i + 1)
            = ∑ _i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), 2 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
                have hlt : i.1 < m - 1 := by
                  have := i.2; have : i.1 ≠ m - 1 := fun h => hne (Fin.ext h); omega
                simp [d, hlt]
          _ = 2 * (m - 1) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
                simp [mul_comm]
      rw [hrest]; simp [d]
    omega
  have hdeg_all : ∀ i, (P i).natDegree ≤ d i := fun i => by
    dsimp [d]; split_ifs with h
    · exact hdeg_init i h
    · have heq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
      rw [heq]; exact hdeg_last
  have hPj_ne : P j ≠ 0 := fun h0 => hβ (by rw [h0, Polynomial.coeff_zero])
  have hN_bound : HasAtMostPosZerosWithMult (expPoly P r) Mmax := by
    rw [← hMmax_eq]
    exact expPoly_zero_count_le P r d hr_anti.injective hdeg_all ⟨j, hPj_ne⟩
  -- IVT gives Mmax distinct positive roots t_0 < ... < t_{Mmax-1}
  obtain ⟨pts, hpts_sm, hpts_pos, hpts_alt⟩ := hsign
  have hroots : ∀ i : Fin Mmax, ∃ t₀ ∈ Ioo (pts i.castSucc) (pts i.succ), expPoly P r t₀ = 0 := by
    intro i
    have hlt : pts i.castSucc < pts i.succ := hpts_sm (by simp [Fin.lt_def])
    have hcont : ContinuousOn (expPoly P r) (Icc (pts i.castSucc) (pts i.succ)) :=
      (contDiff_expPoly P r).continuous.continuousOn
    rcases mul_neg_iff.mp (hpts_alt i) with ⟨hpos1, hneg2⟩ | ⟨hneg1, hpos2⟩
    · obtain ⟨t₀, ht₀, ht₀0⟩ := intermediate_value_Icc' hlt.le hcont ⟨hneg2.le, hpos1.le⟩
      exact ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 (by rintro rfl; linarith),
        lt_of_le_of_ne ht₀.2 (by rintro rfl; linarith)⟩, ht₀0⟩
    · obtain ⟨t₀, ht₀, ht₀0⟩ := intermediate_value_Icc hlt.le hcont ⟨hneg1.le, hpos2.le⟩
      exact ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 (by rintro rfl; linarith),
        lt_of_le_of_ne ht₀.2 (by rintro rfl; linarith)⟩, ht₀0⟩
  choose t ht_mem ht_zero using hroots
  have ht_sm : StrictMono t := fun a b hab => by
    have h1 : t a < pts a.succ := (ht_mem a).2
    have h2 : pts a.succ ≤ pts b.castSucc := hpts_sm.monotone (by simp [Fin.le_def]; omega)
    have h3 : pts b.castSucc < t b := (ht_mem b).1
    linarith
  have ht_pos : ∀ i, 0 < t i := fun i => lt_trans (hpts_pos i.castSucc) (ht_mem i).1
  refine ⟨t, ht_sm, ht_pos, ht_zero, ?_, ?_⟩
  · -- Every t i is a simple zero (deriv ≠ 0)
    intro i₀ hder0
    let mult : Fin Mmax → ℕ := fun i => if i = i₀ then 2 else 1
    have hvan : ∀ i : Fin Mmax, VanishesToOrder (expPoly P r) (t i) (mult i) := by
      intro i
      dsimp [mult]; split_ifs with h
      · subst h
        intro k hk
        interval_cases k
        · simpa [iteratedDeriv_zero] using ht_zero i
        · simpa [iteratedDeriv_one] using hder0
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; simpa [iteratedDeriv_zero] using ht_zero i
    have hle := hN_bound Mmax t mult ht_sm ht_pos
      (fun i => by dsimp [mult]; split_ifs <;> omega) hvan
    have hsum : ∑ i : Fin Mmax, mult i = Mmax + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, mult i = Mmax - 1 := by
        calc ∑ i ∈ Finset.univ.erase i₀, mult i
            = ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_congr rfl fun i hi => by
                simp [mult, (Finset.mem_erase.mp hi).1]
          _ = Mmax - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀), Mmax]
      simp only [mult, ↓reduceIte] at hrest ⊢
      have hMpos : 0 < Mmax := by dsimp [Mmax]; omega
      omega
    omega
  · -- No other positive zero exists
    intro x hx hx0
    by_contra hnot; push Not at hnot
    let S : Finset ℝ := insert x (Finset.univ.image t)
    have hx_not_mem : x ∉ Finset.univ.image t := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi => hnot i hi.symm
    have hS_card : S.card = Mmax + 1 := by
      rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_image_of_injective _ ht_sm.injective,
        Finset.card_univ, Fintype.card_fin]
    let t' : Fin (Mmax + 1) → ℝ := fun i => S.orderEmbOfFin hS_card i
    have ht'_sm : StrictMono t' := (S.orderEmbOfFin hS_card).strictMono
    have ht'_mem : ∀ i, t' i ∈ S := fun i => S.orderEmbOfFin_mem hS_card i
    have ht'_pos : ∀ i : Fin (Mmax + 1), 0 < t' i := fun i => by
      rcases Finset.mem_insert.mp (ht'_mem i) with heq | himg
      · rw [heq]; exact hx
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
        rw [← hj]; exact ht_pos j
    have hvan : ∀ i : Fin (Mmax + 1), VanishesToOrder (expPoly P r) (t' i) 1 := fun i k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      rw [iteratedDeriv_zero]
      rcases Finset.mem_insert.mp (ht'_mem i) with heq | himg
      · rw [heq]; exact hx0
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
        rw [← hj]; exact ht_zero j
    have hle := hN_bound (Mmax + 1) t' (fun _ => 1) ht'_sm ht'_pos (fun _ => le_rfl) hvan
    simp at hle

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
