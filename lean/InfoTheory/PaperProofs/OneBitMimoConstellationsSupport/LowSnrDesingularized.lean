import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianExpansion
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrJointAnalytic
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianUniformOutput

/-! Desingularized jointly analytic radial-squared payoffs for the low-SNR regime (Theorem 5). -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology
open InfoTheory.External.AnalyticEstimates
  (analyticAt_even_exists_eventually_eq_add_sq_mul analyticAt_odd_exists_eventually_eq_mul_sq
    even_finiteProduct_eq_sum_sq)

variable {n r : ℕ}

private theorem gaussianDivergence_zero : gaussianDivergence 0 = 0 := by
  have h0 : gaussianPlus 0 = (2 : ℝ)⁻¹ := by
    have h := gaussianPlus_neg 0
    rw [neg_zero] at h
    linarith
  simp [gaussianDivergence, h0, binEntropy_two_inv]

private theorem gaussianDivergence_even : Function.Even gaussianDivergence := by
  intro t
  unfold gaussianDivergence
  rw [neg_neg, gaussianPlus_neg t, binEntropy_one_sub]

/-- Desingularized scalar Gaussian divergence: `gaussianDivergence t = t ^ 2 * g₁ (t ^ 2)` near `0`,
with `g₁ 0 = 1 / π` and `deriv g₁ 0 = -((π - 1) / (3 * π ^ 2))`. -/
theorem gaussianDivergence_desing :
    ∃ g₁ : ℝ → ℝ, AnalyticAt ℝ g₁ 0 ∧
      g₁ 0 = 1 / π ∧
      deriv g₁ 0 = -((π - 1) / (3 * π ^ 2)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, gaussianDivergence t = t ^ 2 * g₁ (t ^ 2) := by
  obtain ⟨g₁, hg₁, heq⟩ := analyticAt_even_exists_eventually_eq_add_sq_mul
    (analyticAt_gaussianDivergence 0) gaussianDivergence_even
  rw [gaussianDivergence_zero] at heq
  simp only [zero_add] at heq
  have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 2
    exact h0.mono_left nhdsWithin_le_nhds
  have hsq_ne : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero 2 ht
  obtain ⟨C, hC⟩ := gaussianDivergence_quartic_order.bound
  have hlim_g0 : Tendsto (fun t : ℝ => g₁ (t ^ 2)) (𝓝[≠] 0) (𝓝 (1 / π)) := by
    have hdiff : Tendsto (fun t : ℝ => g₁ (t ^ 2) - 1 / π) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (show Tendsto (fun t : ℝ => ((π - 1) / (3 * π ^ 2)) * t ^ 2 + C * t ^ 4) (𝓝[≠] 0) (𝓝 0) by
          have h1 : Tendsto (fun t : ℝ => ((π - 1) / (3 * π ^ 2)) * t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
            simpa using hsq.const_mul ((π - 1) / (3 * π ^ 2))
          have h2 : Tendsto (fun t : ℝ => C * t ^ 4) (𝓝[≠] 0) (𝓝 0) := by
            have h4 : Tendsto (fun t : ℝ => t ^ 4) (𝓝[≠] 0) (𝓝 0) := by
              have h22 : Tendsto (fun t : ℝ => (t ^ 2) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
                simpa using hsq.pow 2
              exact h22.congr fun t => by ring
            simpa using h4.const_mul C
          simpa using h1.add h2)
      filter_upwards [nhdsWithin_le_nhds heq, nhdsWithin_le_nhds hC, self_mem_nhdsWithin]
        with t ht hCt ht0
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      rw [ht, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 6)] at hCt
      rw [Real.norm_eq_abs]
      have htri : |t ^ 2 * (g₁ (t ^ 2) - 1 / π)| ≤
          |t ^ 2 * g₁ (t ^ 2) - (t ^ 2 / π - (π - 1) / (3 * π ^ 2) * t ^ 4)| +
            |(π - 1) / (3 * π ^ 2) * t ^ 4| := by
        calc |t ^ 2 * (g₁ (t ^ 2) - 1 / π)|
            = |(t ^ 2 * g₁ (t ^ 2) - (t ^ 2 / π - (π - 1) / (3 * π ^ 2) * t ^ 4)) -
                (π - 1) / (3 * π ^ 2) * t ^ 4| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have hpi : 0 ≤ (π - 1) / (3 * π ^ 2) := by
        have h3 : (1 : ℝ) < π := by linarith [Real.two_le_pi]
        positivity
      rw [abs_mul, abs_of_pos ht2_pos,
        abs_of_nonneg (mul_nonneg hpi (by positivity : 0 ≤ t ^ 4))] at htri
      have hle : t ^ 2 * |g₁ (t ^ 2) - 1 / π| ≤
          t ^ 2 * (((π - 1) / (3 * π ^ 2)) * t ^ 2 + C * t ^ 4) := by
        nlinarith [hCt, htri, show t ^ 6 = t ^ 2 * t ^ 4 by ring, show t ^ 4 = t ^ 2 * t ^ 2 by ring]
      exact le_of_mul_le_mul_left hle ht2_pos
    simpa using hdiff.add_const (1 / π)
  have hg0 : g₁ 0 = 1 / π :=
    tendsto_nhds_unique (hg₁.continuousAt.tendsto.comp hsq) hlim_g0
  have hlim_d0 : Tendsto (fun t : ℝ => (g₁ (t ^ 2) - g₁ 0) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (-((π - 1) / (3 * π ^ 2)))) := by
    have hdiff : Tendsto (fun t : ℝ => (g₁ (t ^ 2) - g₁ 0) / t ^ 2 + (π - 1) / (3 * π ^ 2))
        (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hsq.const_mul C)
      filter_upwards [nhdsWithin_le_nhds heq, nhdsWithin_le_nhds hC, self_mem_nhdsWithin]
        with t ht hCt ht0
      have ht4_pos : 0 < t ^ 4 := by
        rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
        exact sq_pos_of_pos (sq_pos_of_ne_zero ht0)
      have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      rw [ht, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 6)] at hCt
      rw [Real.norm_eq_abs, hg0]
      have hid : t ^ 2 * g₁ (t ^ 2) - (t ^ 2 / π - (π - 1) / (3 * π ^ 2) * t ^ 4) =
          t ^ 4 * ((g₁ (t ^ 2) - 1 / π) / t ^ 2 + (π - 1) / (3 * π ^ 2)) := by
        have ht0' : t ≠ 0 := ht0
        field_simp [ht0', ht2_ne, Real.pi_ne_zero]
        ring
      rw [hid, abs_mul, abs_of_pos ht4_pos] at hCt
      exact le_of_mul_le_mul_left (by nlinarith [hCt, show t ^ 6 = t ^ 4 * t ^ 2 by ring]) ht4_pos
    have hsub : Tendsto (fun t : ℝ => (g₁ (t ^ 2) - g₁ 0) / t ^ 2) (𝓝[≠] 0)
        (𝓝 (0 - (π - 1) / (3 * π ^ 2))) :=
      (hdiff.sub_const ((π - 1) / (3 * π ^ 2))).congr (fun t => by ring)
    simpa only [zero_sub] using hsub
  have hderiv : deriv g₁ 0 = -((π - 1) / (3 * π ^ 2)) := by
    have hd : Tendsto (fun t : ℝ => slope g₁ 0 (t ^ 2)) (𝓝[≠] 0) (𝓝 (deriv g₁ 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hg₁.differentiableAt.hasDerivAt).comp hsq_ne
    have hslope : (fun t : ℝ => slope g₁ 0 (t ^ 2)) = fun t => (g₁ (t ^ 2) - g₁ 0) / t ^ 2 := by
      ext t; simp [slope, div_eq_inv_mul]
    rw [hslope] at hd
    exact tendsto_nhds_unique hd hlim_d0
  exact ⟨g₁, hg₁, hg0, hderiv, heq⟩

private theorem sum_prod_outputSign_eq_zero {a : Finset (Fin r)} (ha : a.Nonempty) :
    ∑ y : Fin r → Bool, ∏ i ∈ a, outputSign (y i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := ha
  let flip : (Fin r → Bool) → (Fin r → Bool) := fun y i => if i = i₀ then !(y i) else y i
  have hinv : Function.Involutive flip := by
    intro y; ext i; dsimp [flip]; split_ifs <;> simp
  have hsum : ∑ y : Fin r → Bool, ∏ i ∈ a, outputSign (flip y i) =
      ∑ y : Fin r → Bool, ∏ i ∈ a, outputSign (y i) :=
    Equiv.sum_comp hinv.toPerm (fun y => ∏ i ∈ a, outputSign (y i))
  have hneg : ∀ y : Fin r → Bool,
      ∏ i ∈ a, outputSign (flip y i) = -(∏ i ∈ a, outputSign (y i)) := by
    intro y
    rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀]
    have hhead : outputSign (flip y i₀) = -outputSign (y i₀) := by
      dsimp [flip]; simp only [ite_true]; cases y i₀ <;> simp [outputSign]
    have htail : ∏ i ∈ a.erase i₀, outputSign (flip y i) =
        ∏ i ∈ a.erase i₀, outputSign (y i) := by
      apply Finset.prod_congr rfl
      intro i hi
      dsimp [flip]
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [hhead, htail, neg_mul]
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linarith

private noncomputable def radialFactorAbs (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) (i : Fin r) : ℝ :=
  rowReadout (H i) p.2 * m (p.1 * (rowReadout (H i) p.2) ^ 2) / 2

private theorem analyticAt_radialFactorAbs {m : ℝ → ℝ} (hm : AnalyticAt ℝ m 0)
    (H : Fin r → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin r) :
    AnalyticAt ℝ (fun p => radialFactorAbs m H p i) (0, u) := by
  let ℓ := fun p : ℝ × (Fin n → ℝ) => rowReadout (H i) p.2
  have hℓ : AnalyticAt ℝ ℓ (0, u) := by
    unfold ℓ rowReadout
    apply Finset.analyticAt_fun_sum
    intro j _
    let eval : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have heval : AnalyticAt ℝ (fun p : ℝ × (Fin n → ℝ) => p.2 j) (0, u) :=
      (eval.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).analyticAt (0, u)
    exact analyticAt_const.fun_mul heval
  have harg : AnalyticAt ℝ (fun p => p.1 * ℓ p ^ 2) (0, u) := analyticAt_fst.mul (hℓ.pow 2)
  have hma : AnalyticAt ℝ (fun p => m (p.1 * ℓ p ^ 2)) (0, u) := by
    apply AnalyticAt.comp _ harg
    simpa using hm
  exact (hℓ.fun_mul hma).div_const

private noncomputable def radialMassDev (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin r)).powerset,
    if a.card % 2 = 0 ∧ a.Nonempty then
      p.1 ^ (a.card / 2 - 1) *
        (∏ i ∈ a, outputSign (y i)) *
        (∏ i ∈ a, radialFactorAbs m H p i) *
        ∏ _i ∈ Finset.univ \ a, (1 / 2 : ℝ)
    else 0

private theorem analyticAt_radialMassDev {m : ℝ → ℝ} (hm : AnalyticAt ℝ m 0)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (u : Fin n → ℝ) :
    AnalyticAt ℝ (radialMassDev m H y) (0, u) := by
  unfold radialMassDev
  apply Finset.analyticAt_fun_sum
  intro a _
  by_cases ha : a.card % 2 = 0 ∧ a.Nonempty
  · simp only [ite_eq_left ha]
    exact (((analyticAt_fst.pow _).fun_mul analyticAt_const).fun_mul
      (Finset.analyticAt_fun_prod a (fun i _ => analyticAt_radialFactorAbs hm H u i))).fun_mul
      analyticAt_const
  · simp only [ite_eq_right ha]
    exact analyticAt_const

private theorem radialMassDev_sum_zero (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) :
    ∑ y : Fin r → Bool, radialMassDev m H y p = 0 := by
  unfold radialMassDev
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a.card % 2 = 0 ∧ a.Nonempty
  · simp only [ite_eq_left ha]
    have hfac : ∑ y : Fin r → Bool,
        p.1 ^ (a.card / 2 - 1) * (∏ i ∈ a, outputSign (y i)) *
          (∏ i ∈ a, radialFactorAbs m H p i) * ∏ _i ∈ Finset.univ \ a, (1 / 2 : ℝ) =
        (p.1 ^ (a.card / 2 - 1) * (∏ i ∈ a, radialFactorAbs m H p i) *
          ∏ _i ∈ Finset.univ \ a, (1 / 2 : ℝ)) *
          ∑ y : Fin r → Bool, ∏ i ∈ a, outputSign (y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hfac, sum_prod_outputSign_eq_zero ha.2, mul_zero]
  · simp [ha]

private theorem radialMassDev_neg_dir (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (s : ℝ) (u : Fin n → ℝ) :
    radialMassDev m H y (s, -u) = radialMassDev m H y (s, u) := by
  unfold radialMassDev
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.card % 2 = 0 ∧ a.Nonempty
  · simp only [ite_eq_left ha]
    have hprod : ∏ i ∈ a, radialFactorAbs m H (s, -u) i =
        ∏ i ∈ a, radialFactorAbs m H (s, u) i := by
      have hneg : ∀ i ∈ a, radialFactorAbs m H (s, -u) i = -radialFactorAbs m H (s, u) i := by
        intro i _
        simp only [radialFactorAbs, rowReadout_neg, neg_sq]
        ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_neg]
      have heven : Even a.card := Nat.even_iff.mpr ha.1
      rw [heven.neg_one_pow, one_mul]
    rw [hprod]
  · simp [ha]

private theorem gaussianMimoOutputMass_antipodal_eq_dev (m : ℝ → ℝ)
    (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) (t : ℝ) (u : Fin n → ℝ)
    (h : ∀ i, gaussianSignMean (t * rowReadout (H i) u) =
      (t * rowReadout (H i) u) * m ((t * rowReadout (H i) u) ^ 2)) :
    gaussianMimoOutputMass H (gaussianAntipodalInput (t • u)) y =
      ((2 : ℝ) ^ r)⁻¹ + t ^ 2 * radialMassDev m H y (t ^ 2, u) := by
  have hplus (z : ℝ) : gaussianPlus z = gaussianSignMean z / 2 + 1 / 2 := by
    unfold gaussianSignMean; ring
  have hpos : gaussianMimoMass H (t • u) y =
      ∏ i, (t * (outputSign (y i) * radialFactorAbs m H (t ^ 2, u) i) + 1 / 2) := by
    simp only [gaussianMimoMass, rowReadout_smul]
    apply Finset.prod_congr rfl
    intro i _
    cases hy : y i
    · simp only [Bool.false_eq_true, ite_false, hplus, gaussianSignMean_odd, h, mul_pow,
        radialFactorAbs, outputSign]
      ring
    · simp only [ite_true, hplus, h, mul_pow, radialFactorAbs, outputSign]
      ring
  have hneg : gaussianMimoMass H (-(t • u)) y =
      ∏ i, ((-t) * (outputSign (y i) * radialFactorAbs m H (t ^ 2, u) i) + 1 / 2) := by
    rw [← neg_smul]
    simp only [gaussianMimoMass, rowReadout_smul]
    apply Finset.prod_congr rfl
    intro i _
    have hi : gaussianSignMean ((-t) * rowReadout (H i) u) =
        ((-t) * rowReadout (H i) u) * m (((-t) * rowReadout (H i) u) ^ 2) := by
      rw [neg_mul, gaussianSignMean_odd, h i, neg_sq, neg_mul]
    cases hy : y i
    · simp only [Bool.false_eq_true, ite_false, hplus, gaussianSignMean_odd, hi, mul_pow,
        neg_sq, radialFactorAbs, outputSign]
      ring
    · simp only [ite_true, hplus, hi, mul_pow, neg_sq, radialFactorAbs, outputSign]
      ring
  rw [gaussianMimoOutputMass_antipodal, hpos, hneg,
    even_finiteProduct_eq_sum_sq Finset.univ (fun _ => 1 / 2)
      (fun i => outputSign (y i) * radialFactorAbs m H (t ^ 2, u) i) t]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  have hzero : (if (∅ : Finset (Fin r)).card % 2 = 0 then
      (t ^ 2) ^ ((∅ : Finset (Fin r)).card / 2) *
        (∏ i ∈ (∅ : Finset (Fin r)), outputSign (y i) * radialFactorAbs m H (t ^ 2, u) i) *
        ∏ _i ∈ Finset.univ \ (∅ : Finset (Fin r)), (1 / 2 : ℝ) else 0) = ((2 : ℝ) ^ r)⁻¹ := by
    simp [Finset.prod_const, Fintype.card_fin]
  rw [hzero]
  congr 1
  unfold radialMassDev
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.not_nonempty_empty, and_false, ite_false, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hne : a.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ha)
  by_cases he : a.card % 2 = 0
  · simp only [he, hne, and_self, ite_true]
    have hpos_half : 1 ≤ a.card / 2 := by
      have h1 : 1 ≤ a.card := Finset.card_pos.mpr hne
      omega
    have hpow : (t ^ 2) ^ (a.card / 2) = t ^ 2 * (t ^ 2) ^ (a.card / 2 - 1) := by
      conv_lhs => rw [show a.card / 2 = (a.card / 2 - 1) + 1 by omega, pow_succ']
    rw [hpow, Finset.prod_mul_distrib]
    ring
  · simp [he]

private noncomputable def logRatioQuadAux (z : ℝ) : ℝ :=
  dslope (dslope (fun w : ℝ => (1 + w) * log (1 + w) - w) 0) 0 z

private theorem analyticAt_logRatioQuadAux : AnalyticAt ℝ logRatioQuadAux 0 := by
  have h1 : AnalyticAt ℝ (fun w : ℝ => 1 + w) 0 := analyticAt_const.add analyticAt_id
  have hφ : AnalyticAt ℝ (fun w : ℝ => (1 + w) * log (1 + w) - w) 0 :=
    (h1.mul (h1.log (by norm_num))).sub analyticAt_id
  exact (hφ.dslope 0).dslope 0

private theorem logRatioQuadAux_identity (z : ℝ) :
    (1 + z) * log (1 + z) - z = z ^ 2 * logRatioQuadAux z := by
  let φ : ℝ → ℝ := fun w => (1 + w) * log (1 + w) - w
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hd0 : deriv φ 0 = 0 := by
    have h1 : HasDerivAt (fun w : ℝ => 1 + w) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hlog : HasDerivAt (fun w : ℝ => log (1 + w)) 1 0 := by
      simpa using h1.log (by norm_num)
    have hmul : HasDerivAt (fun w : ℝ => (1 + w) * log (1 + w)) 1 0 := by
      simpa using h1.fun_mul hlog
    have hsub : HasDerivAt φ 0 0 := by
      simpa [φ] using hmul.fun_sub (hasDerivAt_id (0 : ℝ))
    exact hsub.deriv
  have h1 : z * dslope φ 0 z = φ z - φ 0 := by
    simpa [sub_zero, smul_eq_mul] using sub_smul_dslope φ 0 z
  have h2 : z * logRatioQuadAux z = dslope φ 0 z - dslope φ 0 0 := by
    simpa [sub_zero, smul_eq_mul, logRatioQuadAux] using sub_smul_dslope (dslope φ 0) 0 z
  have hdslope0 : dslope φ 0 0 = 0 := by rw [dslope_same, hd0]
  rw [hφ0, sub_zero] at h1
  rw [hdslope0, sub_zero] at h2
  dsimp only [φ] at h1 h2
  rw [← h1, ← h2]
  ring

private theorem gaussianMimoMass_neg (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin r → Bool) :
    gaussianMimoMass H (-x) y = gaussianMimoMass H x (fun i => !(y i)) := by
  simp only [gaussianMimoMass, rowReadout_neg]
  apply Finset.prod_congr rfl
  intro i _
  rcases Bool.eq_false_or_eq_true (y i) with h | h <;> simp [h]

private theorem sum_gaussianMimoMass_mul_symm (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ)
    (f : (Fin r → Bool) → ℝ) (hf : ∀ y, f (fun i => !(y i)) = f y) :
    ∑ y, gaussianMimoMass H x y * f y =
      ∑ y, gaussianMimoOutputMass H (gaussianAntipodalInput x) y * f y := by
  let flipAll : (Fin r → Bool) → (Fin r → Bool) := fun y i => !(y i)
  have hinv : Function.Involutive flipAll := fun y => by ext i; simp [flipAll]
  have hneg : ∑ y, gaussianMimoMass H (-x) y * f y = ∑ y, gaussianMimoMass H x y * f y := by
    calc ∑ y, gaussianMimoMass H (-x) y * f y
        = ∑ y, gaussianMimoMass H x (flipAll y) * f (flipAll y) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [gaussianMimoMass_neg, hf y]
      _ = ∑ y, gaussianMimoMass H x y * f y :=
            Equiv.sum_comp hinv.toPerm (fun y => gaussianMimoMass H x y * f y)
  simp_rw [gaussianMimoOutputMass_antipodal]
  have hsplit : ∑ y, ((gaussianMimoMass H x y + gaussianMimoMass H (-x) y) / 2) * f y =
      ((∑ y, gaussianMimoMass H x y * f y) + ∑ y, gaussianMimoMass H (-x) y * f y) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsplit, hneg]
  ring

/-- Uniform binary sign distribution `U y = 2^{-r}`. -/
noncomputable def uniformSignDist (r : ℕ) : (Fin r → Bool) → ℝ :=
  fun _ => ((2 : ℝ) ^ r)⁻¹

private noncomputable def lowSnrDesingB (g₁ m : ℝ → ℝ) (H : Fin r → Fin n → ℝ)
    (q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ)) : ℝ :=
  (∑ i, rowReadout (H i) q.2 ^ 2 * g₁ (q.1.1 * rowReadout (H i) q.2 ^ 2)) -
    ∑ y, radialMassDev m H y (q.1.1, q.2) * log (q.1.2 y * (2 : ℝ) ^ r)

private noncomputable def lowSnrDesingBpair (g₁ m : ℝ → ℝ) (H : Fin r → Fin n → ℝ)
    (q : ℝ × (Fin n → ℝ)) : ℝ :=
  (∑ i, rowReadout (H i) q.2 ^ 2 * g₁ (q.1 * rowReadout (H i) q.2 ^ 2)) -
    q.1 * (2 : ℝ) ^ r *
      ∑ y, radialMassDev m H y q ^ 2 *
        logRatioQuadAux (q.1 * (2 : ℝ) ^ r * radialMassDev m H y q)

private theorem lowSnrDesingB_deriv_zero {g₁ m : ℝ → ℝ} (hg₁ : AnalyticAt ℝ g₁ 0)
    (hg₁d0 : deriv g₁ 0 = -((π - 1) / (3 * π ^ 2))) (H : Fin r → Fin n → ℝ) (u : Fin n → ℝ) :
    deriv (fun s => lowSnrDesingB g₁ m H ((s, uniformSignDist r), u)) 0 =
      -((π - 1) / (3 * π ^ 2)) * ∑ i, rowReadout (H i) u ^ 4 := by
  have hfun : (fun s => lowSnrDesingB g₁ m H ((s, uniformSignDist r), u)) =
      fun s => ∑ i, rowReadout (H i) u ^ 2 * g₁ (s * rowReadout (H i) u ^ 2) := by
    ext s
    simp [lowSnrDesingB, uniformSignDist]
  rw [hfun]
  have hd : HasDerivAt
      (fun s => ∑ i, rowReadout (H i) u ^ 2 * g₁ (s * rowReadout (H i) u ^ 2))
      (∑ i, rowReadout (H i) u ^ 2 * (deriv g₁ 0 * rowReadout (H i) u ^ 2)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    let c := rowReadout (H i) u ^ 2
    have hin : HasDerivAt (fun s : ℝ => s * c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
    have hout : HasDerivAt g₁ (deriv g₁ 0) ((fun s : ℝ => s * c) 0) := by
      simpa using hg₁.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => g₁ (s * c)) (deriv g₁ 0 * c) 0 :=
      HasDerivAt.comp (0 : ℝ) hout hin
    exact hcomp.const_mul c
  rw [hd.deriv, hg₁d0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Jointly analytic desingularized dual payoff `B(s, u, R)` and antipodal pair payoff `B̃(s, u)`
for low-SNR analysis of a general `r × n` one-bit MIMO channel. -/
theorem lowSnr_desingularized_payoffs (H : Fin r → Fin n → ℝ) :
    ∃ (B : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) → ℝ)
      (Bpair : ℝ × (Fin n → ℝ) → ℝ),
      (∀ u : Fin n → ℝ, AnalyticAt ℝ B ((0, uniformSignDist r), u)) ∧
      (∀ u : Fin n → ℝ, AnalyticAt ℝ Bpair (0, u)) ∧
      (∀ p u, B (p, -u) = B (p, u)) ∧
      (∀ s u, Bpair (s, -u) = Bpair (s, u)) ∧
      (∀ u, B ((0, uniformSignDist r), u) = (∑ i, rowReadout (H i) u ^ 2) / π) ∧
      (∀ u, Bpair (0, u) = (∑ i, rowReadout (H i) u ^ 2) / π) ∧
      (∀ u, deriv (fun s => B ((s, uniformSignDist r), u)) 0 =
        -((π - 1) / (3 * π ^ 2)) * ∑ i, rowReadout (H i) u ^ 4) ∧
      (∀ u₀ : Fin n → ℝ, ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (0, u₀),
        (∀ (R : (Fin r → Bool) → ℝ), (∀ y, 0 < R y) →
          (∀ y, R (fun i => !(y i)) = R y) →
          gaussianSignAmplitude H (p.1 • p.2) -
            ∑ y, gaussianMimoMass H (p.1 • p.2) y * log (R y * (2 : ℝ) ^ r) =
            -(∑ y, ((2 : ℝ) ^ r)⁻¹ * log (R y * (2 : ℝ) ^ r)) +
              p.1 ^ 2 * B ((p.1 ^ 2, R), p.2)) ∧
        gaussianMimoInformation H (gaussianAntipodalInput (p.1 • p.2)) =
          p.1 ^ 2 * Bpair (p.1 ^ 2, p.2)) := by
  obtain ⟨g₁, hg₁, hg₁0, hg₁d0, hg₁eq⟩ := gaussianDivergence_desing
  obtain ⟨m, hm, hmeq⟩ := analyticAt_odd_exists_eventually_eq_mul_sq
    (analyticAt_gaussianSignMean 0) gaussianSignMean_odd
  have hrow_B (u : Fin n → ℝ) (i : Fin r) :
      AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) =>
        rowReadout (H i) q.2) ((0, uniformSignDist r), u) := by
    unfold rowReadout
    apply Finset.analyticAt_fun_sum
    intro j _
    let eval : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hev : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) => q.2 j)
        ((0, uniformSignDist r), u) :=
      (eval.comp (ContinuousLinearMap.snd ℝ (ℝ × ((Fin r → Bool) → ℝ)) (Fin n → ℝ))).analyticAt _
    exact analyticAt_const.fun_mul hev
  have hrow_P (u : Fin n → ℝ) (i : Fin r) :
      AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) => rowReadout (H i) q.2) (0, u) := by
    unfold rowReadout
    apply Finset.analyticAt_fun_sum
    intro j _
    let eval : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hev : AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) => q.2 j) (0, u) :=
      (eval.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).analyticAt _
    exact analyticAt_const.fun_mul hev
  have hB_ana (u : Fin n → ℝ) : AnalyticAt ℝ (lowSnrDesingB g₁ m H) ((0, uniformSignDist r), u) := by
    unfold lowSnrDesingB
    apply AnalyticAt.sub
    · apply Finset.analyticAt_fun_sum
      intro i _
      have hℓ := hrow_B u i
      have hs : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) => q.1.1)
          ((0, uniformSignDist r), u) := analyticAt_fst.comp analyticAt_fst
      have harg : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) =>
          q.1.1 * rowReadout (H i) q.2 ^ 2) ((0, uniformSignDist r), u) :=
        hs.fun_mul (hℓ.pow 2)
      have hg : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) =>
          g₁ (q.1.1 * rowReadout (H i) q.2 ^ 2)) ((0, uniformSignDist r), u) := by
        apply AnalyticAt.comp _ harg
        simpa using hg₁
      exact (hℓ.pow 2).fun_mul hg
    · apply Finset.analyticAt_fun_sum
      intro y _
      have hproj : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) =>
          (q.1.1, q.2)) ((0, uniformSignDist r), u) :=
        (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
      have hdev : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) =>
          radialMassDev m H y (q.1.1, q.2)) ((0, uniformSignDist r), u) :=
        (analyticAt_radialMassDev hm H y u).comp_of_eq hproj rfl
      let evalR : ((Fin r → Bool) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj y
      have hR : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) =>
          q.1.2 y * (2 : ℝ) ^ r) ((0, uniformSignDist r), u) :=
        ((evalR.comp ((ContinuousLinearMap.snd ℝ ℝ ((Fin r → Bool) → ℝ)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ((Fin r → Bool) → ℝ)) (Fin n → ℝ)))).analyticAt _).mul
          analyticAt_const
      have hlog1 : AnalyticAt ℝ Real.log 1 := analyticAt_id.log zero_lt_one
      have hRlog : AnalyticAt ℝ (fun q : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) =>
          log (q.1.2 y * (2 : ℝ) ^ r)) ((0, uniformSignDist r), u) :=
        hlog1.comp_of_eq hR (by simp [uniformSignDist])
      exact hdev.fun_mul hRlog
  have hP_ana (u : Fin n → ℝ) : AnalyticAt ℝ (lowSnrDesingBpair g₁ m H) (0, u) := by
    unfold lowSnrDesingBpair
    apply AnalyticAt.sub
    · apply Finset.analyticAt_fun_sum
      intro i _
      have hℓ := hrow_P u i
      have harg : AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) =>
          q.1 * rowReadout (H i) q.2 ^ 2) (0, u) :=
        analyticAt_fst.fun_mul (hℓ.pow 2)
      have hg : AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) =>
          g₁ (q.1 * rowReadout (H i) q.2 ^ 2)) (0, u) := by
        apply AnalyticAt.comp _ harg
        simpa using hg₁
      exact (hℓ.pow 2).fun_mul hg
    · refine (analyticAt_fst.fun_mul analyticAt_const).fun_mul ?_
      apply Finset.analyticAt_fun_sum
      intro y _
      have hdev := analyticAt_radialMassDev hm H y u
      have harg : AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) =>
          q.1 * (2 : ℝ) ^ r * radialMassDev m H y q) (0, u) :=
        (analyticAt_fst.fun_mul analyticAt_const).fun_mul hdev
      have haux : AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) =>
          logRatioQuadAux (q.1 * (2 : ℝ) ^ r * radialMassDev m H y q)) (0, u) := by
        apply AnalyticAt.comp _ harg
        rw [zero_mul, zero_mul]
        exact analyticAt_logRatioQuadAux
      exact (hdev.pow 2).fun_mul haux
  refine ⟨lowSnrDesingB g₁ m H, lowSnrDesingBpair g₁ m H, hB_ana, hP_ana, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p u
    simp only [lowSnrDesingB, rowReadout_neg, neg_sq, radialMassDev_neg_dir]
  · intro s u
    simp only [lowSnrDesingBpair, rowReadout_neg, neg_sq, radialMassDev_neg_dir]
  · intro u
    simp only [lowSnrDesingB, zero_mul, hg₁0, uniformSignDist,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ r ≠ 0),
      log_one, mul_zero, Finset.sum_const_zero, sub_zero, div_eq_mul_inv, one_mul, Finset.sum_mul]
  · intro u
    simp only [lowSnrDesingBpair, zero_mul, hg₁0, sub_zero, div_eq_mul_inv, one_mul, Finset.sum_mul]
  · exact lowSnrDesingB_deriv_zero hg₁ hg₁d0 H
  · intro u₀
    have heach_m (i : Fin r) :
        ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (0, u₀),
          gaussianSignMean (p.1 * rowReadout (H i) p.2) =
            (p.1 * rowReadout (H i) p.2) * m ((p.1 * rowReadout (H i) p.2) ^ 2) := by
      have hc : Continuous (fun p : ℝ × (Fin n → ℝ) => p.1 * rowReadout (H i) p.2) := by
        unfold rowReadout; fun_prop
      have hl : Tendsto (fun p : ℝ × (Fin n → ℝ) => p.1 * rowReadout (H i) p.2) (𝓝 (0, u₀)) (𝓝 0) := by
        simpa using (hc.continuousAt (x := (0, u₀))).tendsto
      exact hl.eventually hmeq
    have heach_g (i : Fin r) :
        ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (0, u₀),
          gaussianDivergence (p.1 * rowReadout (H i) p.2) =
            (p.1 * rowReadout (H i) p.2) ^ 2 * g₁ ((p.1 * rowReadout (H i) p.2) ^ 2) := by
      have hc : Continuous (fun p : ℝ × (Fin n → ℝ) => p.1 * rowReadout (H i) p.2) := by
        unfold rowReadout; fun_prop
      have hl : Tendsto (fun p : ℝ × (Fin n → ℝ) => p.1 * rowReadout (H i) p.2) (𝓝 (0, u₀)) (𝓝 0) := by
        simpa using (hc.continuousAt (x := (0, u₀))).tendsto
      exact hl.eventually hg₁eq
    filter_upwards [eventually_all.mpr heach_m, eventually_all.mpr heach_g] with p hpm hpg
    have hamp : gaussianSignAmplitude H (p.1 • p.2) =
        p.1 ^ 2 * ∑ i, rowReadout (H i) p.2 ^ 2 * g₁ (p.1 ^ 2 * rowReadout (H i) p.2 ^ 2) := by
      rw [gaussianSignAmplitude, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [rowReadout_smul, hpg i, mul_pow]
      ring
    constructor
    · intro R _ hRsym
      rw [sum_gaussianMimoMass_mul_symm H (p.1 • p.2) (fun y => log (R y * (2 : ℝ) ^ r))
        (fun y => by rw [hRsym y])]
      have hcross : ∑ y, gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y *
            log (R y * (2 : ℝ) ^ r) =
          (∑ y, ((2 : ℝ) ^ r)⁻¹ * log (R y * (2 : ℝ) ^ r)) +
            p.1 ^ 2 * ∑ y, radialMassDev m H y (p.1 ^ 2, p.2) * log (R y * (2 : ℝ) ^ r) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        rw [gaussianMimoOutputMass_antipodal_eq_dev m H y p.1 p.2 hpm]
        ring
      rw [hamp, hcross]
      dsimp only [lowSnrDesingB]
      ring
    · have hamp_int : ∫ x, gaussianSignAmplitude H x ∂(gaussianAntipodalInput (p.1 • p.2)).toMeasure =
          gaussianSignAmplitude H (p.1 • p.2) := by
        unfold gaussianAntipodalInput
        rw [atomicInput_integral, Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg_amp : gaussianSignAmplitude H (-(p.1 • p.2)) = gaussianSignAmplitude H (p.1 • p.2) := by
          simp only [gaussianSignAmplitude, rowReadout_neg]
          exact Finset.sum_congr rfl fun i _ => gaussianDivergence_even _
        rw [hneg_amp]
        ring
      rw [gaussianMimoInformation_eq_amplitude_sub_deficit, hamp_int, hamp]
      have hdef_eq : gaussianSignOutputDeficit H (gaussianAntipodalInput (p.1 • p.2)) =
          ∑ y, gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y *
            log (gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y * (2 : ℝ) ^ r) := by
        unfold gaussianSignOutputDeficit
        have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
        have hterm : ∀ y, gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y *
              log (gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y * (2 : ℝ) ^ r) =
            gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y * ((r : ℝ) * log 2) -
              negMulLog (gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y) := by
          intro y
          rw [log_mul (gaussianMimoOutputMass_pos H _ y).ne' h2r, log_pow, negMulLog]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, gaussianMimoOutputMass_sum, one_mul]
      have hdef : gaussianSignOutputDeficit H (gaussianAntipodalInput (p.1 • p.2)) =
          p.1 ^ 2 * (p.1 ^ 2 * (2 : ℝ) ^ r *
            ∑ y, radialMassDev m H y (p.1 ^ 2, p.2) ^ 2 *
              logRatioQuadAux (p.1 ^ 2 * (2 : ℝ) ^ r * radialMassDev m H y (p.1 ^ 2, p.2))) := by
        rw [hdef_eq]
        have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
        have hsum0 : ∑ y, p.1 ^ 2 * radialMassDev m H y (p.1 ^ 2, p.2) = 0 := by
          rw [← Finset.mul_sum, radialMassDev_sum_zero, mul_zero]
        calc ∑ y, gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y *
                log (gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y * (2 : ℝ) ^ r)
            = ∑ y, (gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y *
                log (gaussianMimoOutputMass H (gaussianAntipodalInput (p.1 • p.2)) y * (2 : ℝ) ^ r) -
                p.1 ^ 2 * radialMassDev m H y (p.1 ^ 2, p.2)) := by
              rw [Finset.sum_sub_distrib, hsum0, sub_zero]
          _ = ∑ y, ((2 : ℝ) ^ r)⁻¹ *
                ((1 + p.1 ^ 2 * (2 : ℝ) ^ r * radialMassDev m H y (p.1 ^ 2, p.2)) *
                  log (1 + p.1 ^ 2 * (2 : ℝ) ^ r * radialMassDev m H y (p.1 ^ 2, p.2)) -
                  p.1 ^ 2 * (2 : ℝ) ^ r * radialMassDev m H y (p.1 ^ 2, p.2)) := by
              apply Finset.sum_congr rfl
              intro y _
              rw [gaussianMimoOutputMass_antipodal_eq_dev m H y p.1 p.2 hpm]
              have hmul : (((2 : ℝ) ^ r)⁻¹ + p.1 ^ 2 * radialMassDev m H y (p.1 ^ 2, p.2)) *
                  (2 : ℝ) ^ r = 1 + p.1 ^ 2 * (2 : ℝ) ^ r * radialMassDev m H y (p.1 ^ 2, p.2) := by
                field_simp [h2r]
              rw [hmul]
              field_simp [h2r]
          _ = p.1 ^ 2 * (p.1 ^ 2 * (2 : ℝ) ^ r *
                ∑ y, radialMassDev m H y (p.1 ^ 2, p.2) ^ 2 *
                  logRatioQuadAux (p.1 ^ 2 * (2 : ℝ) ^ r * radialMassDev m H y (p.1 ^ 2, p.2))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              rw [logRatioQuadAux_identity]
              field_simp [h2r]
      rw [hdef]
      dsimp only [lowSnrDesingBpair]
      ring

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianDivergence_desing, ``lowSnr_desingularized_payoffs] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
