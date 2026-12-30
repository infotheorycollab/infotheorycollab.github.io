import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.RateBoundGlue

/-!
# Theorems 4 & 5: Sublinear-KL, Talagrand $T_2$, $m_n$-Dependent, and $\beta$-Mixing Barriers

This module formalizes Theorems 4(a)–(b) and 5(a)–(b) of
`paper/spherical-code-entropy-barriers/main.tex`:

- **Theorem 4(a):** Radial Gaussianization $W_2$ bound `W_2(P, γ_n) ≤ √(2/n) + √(2δ)`
  (`theorem_4a_radial_w2_bound`), sublinear-KL barrier (`theorem_4a_sublinear_kl_barrier`),
  and linear-KL converse `D_KL(P ‖ σ_{n-1}) ≥ (c₀(s, γ) / 48) n - 9/8`
  (`theorem_4a_kl_converse`).
- **Theorem 4(b):** General Talagrand `T_2(C/n)` perturbation barrier under radial
  normalization (`theorem_4b_t2_perturbation_barrier`).
- **Theorem 5(a):** $m_n$-dependent blocking barrier (`theorem_5a_m_dependent_barrier`).
- **Theorem 5(b):** $\beta$-mixing blocking + Berbee coupling barrier
  (`theorem_5b_beta_mixing_barrier`).
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InformationTheory ProbabilityTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Theorem 4(a): Radial Gaussianization, Sublinear-KL Barrier, and KL Converse -/

/-- **Theorem 4(a) (Radial Gaussianization $W_2$ Bound):**
For every `n ≥ 2` and every `P ∈ P(S^{n-1})` with `δ := n⁻¹ D_KL(P ‖ σ_{n-1}) < ∞`,
`W_2(P, γ_n) ≤ √(2/n) + √(2δ)` (stated as `HasW2SqLe P γ_n ((√(2/n) + √(2δ))²)`). -/
theorem theorem_4a_radial_w2_bound {n : ℕ} (hn : 2 ≤ n)
    (G : GaussianRadialModel n)
    (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (hKL_fin : klDiv P G.sigma ≠ ⊤) :
    let δ : ℝ := (klDiv P G.sigma).toReal / (n : ℝ)
    HasW2SqLe P G.gamma ((Real.sqrt (2 / (n : ℝ)) + Real.sqrt (2 * δ)) ^ 2) := by
  intro δ
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  haveI := G.hSigmaProb; haveI := G.hGammaProb; haveI := G.hChiProb
  let Ptilde : Measure (Euc n) := radialLaw P G.chiRadius
  have hf : Measurable (fun z : Euc n × ℝ => z.2 • z.1) := by fun_prop
  have : IsProbabilityMeasure Ptilde :=
    ⟨by dsimp [Ptilde, radialLaw]; rw [Measure.map_apply hf MeasurableSet.univ]; exact measure_univ⟩
  -- Step 1: KL(Ptilde ‖ γ_n) = KL(P ‖ σ_{n-1})
  have hKL_eq : klDiv Ptilde G.gamma = klDiv P G.sigma := by
    rw [← G.hPolar]
    exact radial_klDiv_eq P G.sigma G.chiRadius hPunit G.hSigmaUnit G.hChiPos
  -- Step 2: By T_2(1/n), HasW2SqLe Ptilde G.gamma (2 * δ)
  have hW2_T2 : HasW2SqLe Ptilde G.gamma (2 * δ) := by
    have hT2 := G.hT2 Ptilde inferInstance (by rwa [hKL_eq])
    have heq : 2 * (1 / (n : ℝ)) * (klDiv Ptilde G.gamma).toReal = 2 * δ := by
      rw [hKL_eq]; dsimp [δ]; ring
    rwa [heq] at hT2
  -- Step 3: Radial coupling (X, R X) has E‖X - R X‖² ≤ 2/n
  have hW2_rad : HasW2SqLe P Ptilde (2 / (n : ℝ)) := by
    let φ : Euc n × ℝ → Euc n × Euc n := fun z => (z.1, z.2 • z.1)
    have hφm : Measurable φ := by dsimp [φ]; fun_prop
    let γrad : Measure (Euc n × Euc n) := (P.prod G.chiRadius).map φ
    have : IsProbabilityMeasure γrad :=
      ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
    have hfst : γrad.map Prod.fst = P := by
      dsimp [γrad, φ]
      rw [Measure.map_map measurable_fst hφm]
      change (P.prod G.chiRadius).map Prod.fst = P
      simp [Measure.map_fst_prod]
    have hsnd : γrad.map Prod.snd = Ptilde := by
      dsimp [γrad, φ, Ptilde, radialLaw]
      rw [Measure.map_map measurable_snd hφm]; rfl
    have hInt_prod : Integrable (fun z : Euc n × ℝ => ‖z.1 - z.2 • z.1‖ ^ 2) (P.prod G.chiRadius) := by
      have hdom : Integrable (fun z : Euc n × ℝ => (z.2 ^ 2 - 1) ^ 2) (P.prod G.chiRadius) :=
        G.hChiVar.1.comp_snd P
      refine Integrable.mono' hdom
        (by fun_prop : Continuous (fun z : Euc n × ℝ => ‖z.1 - z.2 • z.1‖ ^ 2)).aestronglyMeasurable ?_
      have h1 : ∀ᵐ z ∂(P.prod G.chiRadius), ‖z.1‖ = 1 :=
        (MeasureTheory.measurePreserving_fst (μ := P) (ν := G.chiRadius)).quasiMeasurePreserving.ae hPunit
      have h2 : ∀ᵐ z ∂(P.prod G.chiRadius), 0 < z.2 :=
        (MeasureTheory.measurePreserving_snd (μ := P) (ν := G.chiRadius)).quasiMeasurePreserving.ae G.hChiPos
      filter_upwards [h1, h2] with z hz1 hz2
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_sub_rev]
      exact radial_cost_sq_le z.1 hz1 hz2.le
    have hInt_γ : Integrable (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2) γrad :=
      (integrable_map_measure
        (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
        hφm.aemeasurable).mpr hInt_prod
    have hLe : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γrad) ≤ 2 / (n : ℝ) := by
      dsimp [γrad]
      rw [integral_map hφm.aemeasurable
        (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable]
      have hdom : Integrable (fun z : Euc n × ℝ => (z.2 ^ 2 - 1) ^ 2) (P.prod G.chiRadius) :=
        G.hChiVar.1.comp_snd P
      have hae : ∀ᵐ z ∂(P.prod G.chiRadius), ‖z.1 - z.2 • z.1‖ ^ 2 ≤ (z.2 ^ 2 - 1) ^ 2 := by
        have h1 : ∀ᵐ z ∂(P.prod G.chiRadius), ‖z.1‖ = 1 :=
          (MeasureTheory.measurePreserving_fst (μ := P) (ν := G.chiRadius)).quasiMeasurePreserving.ae hPunit
        have h2 : ∀ᵐ z ∂(P.prod G.chiRadius), 0 < z.2 :=
          (MeasureTheory.measurePreserving_snd (μ := P) (ν := G.chiRadius)).quasiMeasurePreserving.ae G.hChiPos
        filter_upwards [h1, h2] with z hz1 hz2
        rw [norm_sub_rev]
        exact radial_cost_sq_le z.1 hz1 hz2.le
      calc (∫ z : Euc n × ℝ, ‖z.1 - z.2 • z.1‖ ^ 2 ∂(P.prod G.chiRadius))
          ≤ ∫ z : Euc n × ℝ, (z.2 ^ 2 - 1) ^ 2 ∂(P.prod G.chiRadius) :=
              integral_mono_ae hInt_prod hdom hae
        _ = ∫ r : ℝ, (r ^ 2 - 1) ^ 2 ∂G.chiRadius := by
              rw [integral_prod _ hdom]
              simp [integral_const, probReal_univ]
        _ = 2 / (n : ℝ) := G.hChiVar.2
    exact ⟨γrad, ⟨inferInstance, hfst, hsnd⟩, hInt_γ, hLe⟩
  have hδ0 : 0 ≤ δ := div_nonneg ENNReal.toReal_nonneg hn0.le
  exact hasW2SqLe_triangle (by positivity) (by positivity) hW2_rad hW2_T2

/-- Bundled independent-coordinate Gaussian decomposition of `γ_n = N(0, I_n / n)`
with `σ²(γ_n) ≤ 6 / n` and single-summand couplings of rank `1`. -/
structure GaussianCoordinateDecomp (n : ℕ) (gamma : Measure (Euc n)) where
  μs : Fin n → Measure (Euc n)
  hProb : ∀ i, IsProbabilityMeasure (μs i)
  hCentered : ∀ i, (∫ x, x ∂(μs i)) = 0
  hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i)
  hSumLaw : (Measure.pi μs).map (fun u : Fin n → Euc n => (0 : Euc n) + ∑ i : Fin n, u i) = gamma
  hSigmaLe : summandSigmaSq (0 : Euc n) μs ≤ 6 / (n : ℝ)
  hCoupling : ∀ r : ℝ, 0 < r → r < 1 → ∀ i : Fin n,
    ∃ Q : Measure (Euc n × Euc n),
      IsCoupling (μs i) (μs i) Q ∧
      (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂(μs i) ∧
      klDiv Q ((μs i).prod (μs i)) ≤ ENNReal.ofReal ((1 : ℝ) * gaussianRate r)

/-- **Theorem 4(a) (Finite-$n$ Rate Bound & Sublinear-KL Barrier):**
Whenever `D_KL(P_n ‖ σ_{n-1}) = o(n)`, `limsup_{n→∞} -n⁻¹ log p_s(P_n) ≤ I(s)`. -/
theorem theorem_4a_sublinear_kl_barrier {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (σ : ∀ n, Measure (Euc n))
    (G : ∀ n, 2 ≤ n → GaussianRadialModel n)
    (hSigma : ∀ n (hn : 2 ≤ n), (G n hn).sigma = σ n)
    (D : ∀ n (hn : 2 ≤ n), GaussianCoordinateDecomp n (G n hn).gamma)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hUnit : ∀ n, 2 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (hKL_fin : ∀ᶠ n in atTop, klDiv (P n) (σ n) ≠ ⊤)
    (hKL_sub : Tendsto (fun n : ℕ => (klDiv (P n) (σ n)).toReal / (n : ℝ)) atTop (𝓝 0)) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤ gaussianRate s + η := by
  intro η hη
  have hC_pos : 0 < 2 * gaussianRate s + 8 * rateLipConst s := by
    have hIs : 0 < gaussianRate s := by
      dsimp [gaussianRate]
      have ha : 0 < 1 - s ^ 2 := by nlinarith
      have hb : 1 - s ^ 2 < 1 := by nlinarith
      nlinarith [Real.log_neg ha hb]
    have hLs : 0 < rateLipConst s := by
      dsimp [rateLipConst]
      have : 0 < 1 - s := sub_pos.mpr hs1
      have : 0 < 3 + s := by linarith
      positivity
    linarith
  set τ : ℝ := min ((1 - s) / 8) (η / (2 * (2 * gaussianRate s + 8 * rateLipConst s)))
  have hτ_pos : 0 < τ := lt_min (by linarith) (by positivity)
  have hτ_half : 0 < (τ / 2) ^ 3 := by positivity
  -- Choose N large enough that 6/n ≤ (τ/2)^3, 12*(4/n + 4*δ_n) ≤ (τ/2)^3, 2 log 2 / n ≤ η/2
  have h1 : ∀ᶠ n : ℕ in atTop, 6 / (n : ℝ) ≤ (τ / 2) ^ 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / (τ / 2) ^ 3)
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hn0]
    have hNle : 6 / (τ / 2) ^ 3 < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_trans (le_max_left N 2) hn))
    have hmul := (div_lt_iff₀ hτ_half).mp hNle
    linarith
  have h2 : ∀ᶠ n : ℕ in atTop, 48 / (n : ℝ) ≤ (τ / 2) ^ 3 / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (96 / (τ / 2) ^ 3)
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hn0]
    have hNle : 96 / (τ / 2) ^ 3 < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_trans (le_max_left N 2) hn))
    have hmul := (div_lt_iff₀ hτ_half).mp hNle
    linarith
  have h3 : ∀ᶠ n : ℕ in atTop, 48 * ((klDiv (P n) (σ n)).toReal / (n : ℝ)) < (τ / 2) ^ 3 / 2 := by
    have hlim : Tendsto (fun n : ℕ => 48 * ((klDiv (P n) (σ n)).toReal / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hKL_sub.const_mul 48
    exact hlim.eventually (eventually_lt_nhds (by positivity))
  have h4 : ∀ᶠ n : ℕ in atTop, 2 * Real.log 2 / (n : ℝ) ≤ η / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.log 2 / η)
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hn0]
    have hNle : 4 * Real.log 2 / η < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_trans (le_max_left N 2) hn))
    have hmul := (div_lt_iff₀ hη).mp hNle
    linarith
  filter_upwards [eventually_ge_atTop (2 : ℕ), hKL_fin, h1, h2, h3, h4] with n hn hfin h6 h48 hkl hlog
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  rw [← hSigma n hn] at hfin hkl
  set δ : ℝ := (klDiv (P n) (G n hn).sigma).toReal / (n : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg ENNReal.toReal_nonneg hn'.le
  have hw2_raw := theorem_4a_radial_w2_bound hn (G n hn) (P n) (hUnit n hn) hfin
  have hsq_le : (Real.sqrt (2 / (n : ℝ)) + Real.sqrt (2 * δ)) ^ 2 ≤ 4 / (n : ℝ) + 4 * δ := by
    have h1 := sq_nonneg (Real.sqrt (2 / (n : ℝ)) - Real.sqrt (2 * δ))
    have h2 : Real.sqrt (2 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (2 * δ) ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
    have h4 : (4 : ℝ) / (n : ℝ) = 2 * (2 / (n : ℝ)) := by ring
    nlinarith
  have hw2 : HasW2SqLe (P n) ((Measure.pi (D n hn).μs).map (fun u : Fin n → Euc n => (0 : Euc n) + ∑ i, u i))
      (4 / (n : ℝ) + 4 * δ) := by
    rw [(D n hn).hSumLaw]
    exact hasW2SqLe_mono hw2_raw hsq_le
  have hσ_nonneg : 0 ≤ summandSigmaSq (0 : Euc n) (D n hn).μs := by
    unfold summandSigmaSq
    have ha : 0 ≤ ∑ i : Fin n, covQuad ((D n hn).μs i) (0 : Euc n) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ ∑ i : Fin n, ∫ x : Euc n, ‖x‖ ^ 4 ∂((D n hn).μs i) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    have hc : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        covCrossTrace ((D n hn).μs i) ((D n hn).μs j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    linarith
  have hΔ_le_τ : (summandSigmaSq (0 : Euc n) (D n hn).μs) ^ ((1 : ℝ) / 3) +
      (12 * (4 / (n : ℝ) + 4 * δ)) ^ ((1 : ℝ) / 3) ≤ τ := by
    have hA : (summandSigmaSq (0 : Euc n) (D n hn).μs) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
      have hle : summandSigmaSq (0 : Euc n) (D n hn).μs ≤ (τ / 2) ^ 3 := (D n hn).hSigmaLe.trans h6
      have hr := Real.rpow_le_rpow hσ_nonneg hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ τ / 2),
        show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
    have hB : (12 * (4 / (n : ℝ) + 4 * δ)) ^ ((1 : ℝ) / 3) ≤ τ / 2 := by
      have hle : 12 * (4 / (n : ℝ) + 4 * δ) ≤ (τ / 2) ^ 3 := by
        have h12 : 12 * (4 / (n : ℝ) + 4 * δ) = 48 / (n : ℝ) + 48 * δ := by ring
        linarith
      have hr := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ τ / 2),
        show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
    linarith
  have := (D n hn).hProb
  have hrate := rate_bound_of_w2_summands hn0 hs0 hs1 (by positivity) (P n) (hUnit n hn)
    (0 : Euc n) (D n hn).μs (fun _ => 1) (D n hn).hCentered (D n hn).hFourth hw2
    (fun r hr0 hr1 i => by simpa using (D n hn).hCoupling r hr0 hr1 i)
    (hΔ_le_τ.trans (min_le_left _ _))
  have hsum1 : (((∑ _i : Fin n, (1 : ℕ) : ℕ) : ℝ) / (n : ℝ)) = 1 := by
    simp [div_self hn'.ne']
  rw [hsum1, one_mul, one_mul] at hrate
  have hτ_bound : (2 * gaussianRate s + 8 * rateLipConst s) * τ ≤ η / 2 := by
    have h1 := min_le_right ((1 - s) / 8) (η / (2 * (2 * gaussianRate s + 8 * rateLipConst s)))
    have hmul := mul_le_mul_of_nonneg_left h1 hC_pos.le
    calc (2 * gaussianRate s + 8 * rateLipConst s) * τ
        ≤ (2 * gaussianRate s + 8 * rateLipConst s) *
            (η / (2 * (2 * gaussianRate s + 8 * rateLipConst s))) := hmul
      _ = η / 2 := by field_simp [hC_pos.ne']
  have hmul_Δ := mul_le_mul_of_nonneg_left hΔ_le_τ hC_pos.le
  linarith

/-- **Theorem 4(a) (Linear-KL Converse):**
If `P ∈ P(S^{n-1})` satisfies `-n⁻¹ log p_s(P) ≥ I(s) + γ` with `n ≥ 4 log 2 / γ` and `n ≥ 2`,
then `D_KL(P ‖ σ_{n-1}) ≥ (c₀(s, γ) / 48) n - 9/8` (or `D_KL = ∞`). -/
theorem theorem_4a_kl_converse {n : ℕ} (hn : 2 ≤ n)
    {s γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : 0 < γ)
    (hnγ : 4 * Real.log 2 / γ ≤ (n : ℝ))
    (G : GaussianRadialModel n)
    (D : GaussianCoordinateDecomp n G.gamma)
    (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (hKL_fin : klDiv P G.sigma ≠ ⊤)
    (hRate : gaussianRate s + γ ≤ conflictRate n s P) :
    (dichotomyConst s γ / 48) * (n : ℝ) - 9 / 8 ≤ (klDiv P G.sigma).toReal := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  set δ : ℝ := (klDiv P G.sigma).toReal / (n : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg ENNReal.toReal_nonneg hn'.le
  have hw2_raw := theorem_4a_radial_w2_bound hn G P hPunit hKL_fin
  have hsq_le : (Real.sqrt (2 / (n : ℝ)) + Real.sqrt (2 * δ)) ^ 2 ≤ 4 / (n : ℝ) + 4 * δ := by
    have h1 := sq_nonneg (Real.sqrt (2 / (n : ℝ)) - Real.sqrt (2 * δ))
    have h2 : Real.sqrt (2 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (2 * δ) ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
    have h4 : (4 : ℝ) / (n : ℝ) = 2 * (2 / (n : ℝ)) := by ring
    nlinarith
  have hw2 : HasW2SqLe P ((Measure.pi D.μs).map (fun u : Fin n → Euc n => (0 : Euc n) + ∑ i, u i))
      (4 / (n : ℝ) + 4 * δ) := by
    rw [D.hSumLaw]
    exact hasW2SqLe_mono hw2_raw hsq_le
  have hσ_nonneg : 0 ≤ summandSigmaSq (0 : Euc n) D.μs := by
    unfold summandSigmaSq
    have ha : 0 ≤ ∑ i : Fin n, covQuad (D.μs i) (0 : Euc n) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ ∑ i : Fin n, ∫ x : Euc n, ‖x‖ ^ 4 ∂(D.μs i) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    have hc : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        covCrossTrace (D.μs i) (D.μs j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    linarith
  have := D.hProb
  have hdich := corollary_1_structural_dichotomy hn0 hs0 hs1 hγ hnγ (D := (n : ℝ)) le_rfl
    hσ_nonneg (by positivity : 0 ≤ 4 / (n : ℝ) + 4 * δ) P hRate (fun hΔ => by
      have hrate := rate_bound_of_w2_summands hn0 hs0 hs1 (by positivity) P hPunit
        (0 : Euc n) D.μs (fun _ => 1) D.hCentered D.hFourth hw2
        (fun r hr0 hr1 i => by simpa using D.hCoupling r hr0 hr1 i) hΔ
      have hsum1 : ((∑ _i : Fin n, (1 : ℕ) : ℕ) : ℝ) = (n : ℝ) := by simp
      simpa only [hsum1] using hrate)
  have hbound : dichotomyConst s γ ≤ 54 / (n : ℝ) + 48 * δ := by
    have h54 : 6 / (n : ℝ) + 12 * (4 / (n : ℝ) + 4 * δ) = 54 / (n : ℝ) + 48 * δ := by ring
    linarith [D.hSigmaLe, hdich]
  have hmul := mul_le_mul_of_nonneg_right hbound (show (0 : ℝ) ≤ (n : ℝ) / 48 by positivity)
  have hδn : δ * (n : ℝ) = (klDiv P G.sigma).toReal := div_mul_cancel₀ _ hn'.ne'
  have hrhs : (54 / (n : ℝ) + 48 * δ) * ((n : ℝ) / 48) = 9 / 8 + (klDiv P G.sigma).toReal := by
    field_simp [hn'.ne']
    linarith [hδn]
  have hlhs : dichotomyConst s γ * ((n : ℝ) / 48) = (dichotomyConst s γ / 48) * (n : ℝ) := by ring
  linarith

/-! ### 2. Theorem 4(b): General Talagrand $T_2(C/n)$ Perturbation Barrier -/

/-- Radial normalization error lemma for Theorem 4(b):
if `‖e‖ = 1` and `(Z̃, Z₀)` has `E‖Z̃ - Z₀‖² ≤ a` and `E[(1 - ‖Z₀‖)²] ≤ b`,
then `HasW2SqLe (Law(radialNormalize e Z̃)) (Law Z₀) (2 * b + 8 * a)`. -/
theorem radialNormalize_w2_le {n : ℕ} (e : Euc n) (he : ‖e‖ = 1)
    (Ptilde P0 : Measure (Euc n)) [IsProbabilityMeasure Ptilde] [IsProbabilityMeasure P0]
    {a b : ℝ} (hW2 : HasW2SqLe Ptilde P0 a)
    (hNormInt : Integrable (fun z : Euc n => (1 - ‖z‖) ^ 2) P0)
    (hNormLe : (∫ z : Euc n, (1 - ‖z‖) ^ 2 ∂P0) ≤ b) :
    HasW2SqLe (Ptilde.map (radialNormalize e)) P0 (2 * b + 8 * a) := by
  have hnm : Measurable (radialNormalize e) := by
    unfold radialNormalize
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (by fun_prop)
  obtain ⟨γ, ⟨hProbγ, hγfst, hγsnd⟩, hγInt, hγLe⟩ := hW2
  have := hProbγ
  let φ : Euc n × Euc n → Euc n × Euc n := fun w => (radialNormalize e w.1, w.2)
  have hφm : Measurable φ := (hnm.comp measurable_fst).prodMk measurable_snd
  let γ' : Measure (Euc n × Euc n) := γ.map φ
  have : IsProbabilityMeasure γ' :=
    ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
  have hfst : γ'.map Prod.fst = Ptilde.map (radialNormalize e) := by
    dsimp [γ', φ]; rw [Measure.map_map measurable_fst hφm]
    have hcomp : Prod.fst ∘ (fun w : Euc n × Euc n => (radialNormalize e w.1, w.2)) =
        radialNormalize e ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hnm measurable_fst, hγfst]
  have hsnd : γ'.map Prod.snd = P0 := by
    dsimp [γ', φ]; rw [Measure.map_map measurable_snd hφm]; exact hγsnd
  have hNorm_γ : Integrable (fun w : Euc n × Euc n => (1 - ‖w.2‖) ^ 2) γ :=
    (integrable_map_measure
      (by fun_prop : Continuous (fun z : Euc n => (1 - ‖z‖) ^ 2)).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rwa [hγsnd])
  have hpt : ∀ w : Euc n × Euc n,
      ‖radialNormalize e w.1 - w.2‖ ^ 2 ≤ 2 * (1 - ‖w.2‖) ^ 2 + 8 * ‖w.1 - w.2‖ ^ 2 := by
    intro w
    have htri1 : ‖radialNormalize e w.1 - w.2‖ ≤ ‖radialNormalize e w.1 - w.1‖ + ‖w.1 - w.2‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (radialNormalize e w.1) w.1 w.2
    rw [normalization_cost e w.1 he] at htri1
    have htri2 : |1 - ‖w.1‖| ≤ |1 - ‖w.2‖| + ‖w.1 - w.2‖ := by
      have h1 : |1 - ‖w.1‖| ≤ |1 - ‖w.2‖| + |‖w.2‖ - ‖w.1‖| := by
        have := abs_add_le (1 - ‖w.2‖) (‖w.2‖ - ‖w.1‖)
        simpa [sub_add_sub_cancel] using this
      have h2 : |‖w.2‖ - ‖w.1‖| ≤ ‖w.1 - w.2‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le w.1 w.2
      linarith
    have htri : ‖radialNormalize e w.1 - w.2‖ ≤ |1 - ‖w.2‖| + 2 * ‖w.1 - w.2‖ := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (|1 - ‖w.2‖| - 2 * ‖w.1 - w.2‖), sq_abs (1 - ‖w.2‖)]
  have hInt_φ : Integrable (fun w : Euc n × Euc n => ‖radialNormalize e w.1 - w.2‖ ^ 2) γ := by
    refine Integrable.mono' ((hNorm_γ.const_mul 2).add (hγInt.const_mul 8))
      (((hnm.comp measurable_fst).sub measurable_snd).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with w
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt w
  have hInt_γ' : Integrable (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2) γ' :=
    (integrable_map_measure
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
      hφm.aemeasurable).mpr hInt_φ
  have hLe : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γ') ≤ 2 * b + 8 * a := by
    dsimp [γ']
    rw [integral_map hφm.aemeasurable
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable]
    have h12 : Integrable (fun w : Euc n × Euc n => 2 * (1 - ‖w.2‖) ^ 2 + 8 * ‖w.1 - w.2‖ ^ 2) γ :=
      (hNorm_γ.const_mul 2).add (hγInt.const_mul 8)
    have hint := integral_mono hInt_φ h12 hpt
    have hsplit : (∫ w : Euc n × Euc n, (2 * (1 - ‖w.2‖) ^ 2 + 8 * ‖w.1 - w.2‖ ^ 2) ∂γ) =
        2 * (∫ w, (1 - ‖w.2‖) ^ 2 ∂γ) + 8 * (∫ w, ‖w.1 - w.2‖ ^ 2 ∂γ) := by
      rw [integral_add (hNorm_γ.const_mul 2) (hγInt.const_mul 8), integral_const_mul, integral_const_mul]
    rw [hsplit] at hint
    have hN_eq : (∫ w : Euc n × Euc n, (1 - ‖w.2‖) ^ 2 ∂γ) = ∫ z : Euc n, (1 - ‖z‖) ^ 2 ∂P0 := by
      rw [← hγsnd, integral_map measurable_snd.aemeasurable
        (by fun_prop : Continuous (fun z : Euc n => (1 - ‖z‖) ^ 2)).aestronglyMeasurable]
    rw [hN_eq] at hint
    linarith
  exact ⟨γ', ⟨inferInstance, hfst, hsnd⟩, hInt_γ', hLe⟩

/-- **Theorem 4(b) (General Talagrand $T_2(C/n)$ Perturbation Barrier):**
For any sequence `P_0^{(n)} = Law(m_n + ∑ U_{n,i})` with `D_n ≤ n + o(n)`,
`E‖Z_0^{(n)}‖² → 1`, `σ²(Z_0^{(n)}) → 0`, satisfying `T_2(C/n)`, and any sequence
`Ptilde_n` with `D_KL(Ptilde_n ‖ P_0^{(n)}) = o(n)`, radial normalization yields
`limsup_{n→∞} -n⁻¹ log p_s(Law(X_n)) ≤ I(s)`. -/
theorem theorem_4b_t2_perturbation_barrier {s C : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hC : 0 < C)
    (k : ℕ → ℕ) (m : ∀ n, Euc n)
    (μs : ∀ n, Fin (k n) → Measure (Euc n)) [∀ n i, IsProbabilityMeasure (μs n i)]
    (d : ∀ n, Fin (k n) → ℕ)
    (hCentered : ∀ n i, (∫ x, x ∂(μs n i)) = 0)
    (hFourth : ∀ n i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs n i))
    (hCoupling : ∀ n, ∀ r : ℝ, 0 < r → r < 1 → ∀ i : Fin (k n),
      ∃ Q : Measure (Euc n × Euc n),
        IsCoupling (μs n i) (μs n i) Q ∧
        (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂(μs n i) ∧
        klDiv Q ((μs n i).prod (μs n i)) ≤ ENNReal.ofReal ((d n i : ℝ) * gaussianRate r))
    (hRank : ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ((∑ i : Fin (k n), d n i : ℕ) : ℝ) / (n : ℝ) ≤ 1 + δ)
    (hSigma : Tendsto (fun n : ℕ => summandSigmaSq (m n) (μs n)) atTop (𝓝 0))
    (hNormMean : Tendsto (fun n : ℕ =>
      ∫ z : Euc n, ‖z‖ ^ 2 ∂((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i)))
      atTop (𝓝 1))
    (hT2 : ∀ n, 1 ≤ n →
      SatisfiesT2 ((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i)) (C / (n : ℝ)))
    (Ptilde : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (Ptilde n)]
    (hKL_fin : ∀ᶠ n in atTop,
      klDiv (Ptilde n) ((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i)) ≠ ⊤)
    (hKL_sub : Tendsto (fun n : ℕ =>
      (klDiv (Ptilde n) ((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i))).toReal /
        (n : ℝ)) atTop (𝓝 0))
    (e : ∀ n, Euc n) (he : ∀ n, 1 ≤ n → ‖e n‖ = 1) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      conflictRate n s ((Ptilde n).map (radialNormalize (e n))) ≤ gaussianRate s + η := by
  intro η hη
  have hIs0 : 0 < gaussianRate s := by
    dsimp [gaussianRate]
    have ha : 0 < 1 - s ^ 2 := by nlinarith
    have hb : 1 - s ^ 2 < 1 := by nlinarith
    nlinarith [Real.log_neg ha hb]
  have hLs0 : 0 < rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  -- Control the variance and transport errors before applying the finite-dimensional bound.
  let P0 : ∀ n, Measure (Euc n) :=
    fun n => (Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i)
  let εSeq : ℕ → ℝ := fun n =>
    2 * (summandSigmaSq (m n) (μs n) + ((∫ z : Euc n, ‖z‖ ^ 2 ∂(P0 n)) - 1) ^ 2) +
    8 * (2 * C * ((klDiv (Ptilde n) (P0 n)).toReal / (n : ℝ)))
  have hε_lim : Tendsto εSeq atTop (𝓝 0) := by
    have hmean0 : Tendsto (fun n => ((∫ z : Euc n, ‖z‖ ^ 2 ∂(P0 n)) - 1) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (∫ z : Euc n, ‖z‖ ^ 2 ∂(P0 n)) - 1) atTop (𝓝 (1 - 1)) :=
        hNormMean.sub tendsto_const_nhds
      rw [sub_self] at h1
      simpa using h1.pow 2
    have hterm1 : Tendsto (fun n => 2 * (summandSigmaSq (m n) (μs n) +
        ((∫ z : Euc n, ‖z‖ ^ 2 ∂(P0 n)) - 1) ^ 2)) atTop (𝓝 0) := by
      simpa using (hSigma.add hmean0).const_mul 2
    have hterm2 : Tendsto (fun n => 8 * (2 * C * ((klDiv (Ptilde n) (P0 n)).toReal / (n : ℝ)))) atTop (𝓝 0) := by
      simpa using (hKL_sub.const_mul (2 * C)).const_mul 8
    simpa [εSeq] using hterm1.add hterm2
  let ΔSeq : ℕ → ℝ := fun n =>
    (summandSigmaSq (m n) (μs n)) ^ ((1 : ℝ) / 3) + (12 * εSeq n) ^ ((1 : ℝ) / 3)
  have hΔ_lim : Tendsto ΔSeq atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
      Real.continuous_rpow_const (by positivity)
    have h1 : Tendsto (fun n => (summandSigmaSq (m n) (μs n)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using (hc.tendsto 0).comp hSigma
    have h2 : Tendsto (fun n => (12 * εSeq n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
        (hc.tendsto 0).comp (by simpa using hε_lim.const_mul 12)
    simpa [ΔSeq] using h1.add h2
  let rankRatio : ℕ → ℝ := fun n => ((∑ i : Fin (k n), d n i : ℕ) : ℝ) / (n : ℝ)
  let rankUpper : ℕ → ℝ := fun n => max (rankRatio n) 1
  have hRankUpper : Tendsto rankUpper atTop (𝓝 1) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun n => hb.trans_le (le_max_right (rankRatio n) 1)
    · intro b hb
      filter_upwards [hRank ((b - 1) / 2) (by linarith)] with n hn
      exact max_lt_iff.2 ⟨hn.trans_lt (by linarith), hb⟩
  -- The rank upper envelope converges to one, even for sequences of smaller ranks.
  let rhsSeq : ℕ → ℝ := fun n =>
    rankUpper n * gaussianRate s +
    rankUpper n * (2 * gaussianRate s + 8 * rateLipConst s) * ΔSeq n +
    2 * Real.log 2 / (n : ℝ)
  have hrhs_lim : Tendsto rhsSeq atTop (𝓝 (gaussianRate s)) := by
    have hlog : Tendsto (fun n : ℕ => 2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := 2 * Real.log 2)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hA := hRankUpper.mul (tendsto_const_nhds (x := gaussianRate s))
    have hB := (hRankUpper.mul (tendsto_const_nhds (x := 2 * gaussianRate s + 8 * rateLipConst s))).mul hΔ_lim
    simpa [rhsSeq] using (hA.add hB).add hlog
  have hΔ_small : ∀ᶠ n : ℕ in atTop, ΔSeq n ≤ (1 - s) / 8 :=
    (hΔ_lim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (1 - s) / 8))).mono fun _ h => h.le
  have hrhs_small : ∀ᶠ n : ℕ in atTop, rhsSeq n ≤ gaussianRate s + η :=
    (hrhs_lim.eventually (eventually_lt_nhds (by linarith : gaussianRate s < gaussianRate s + η))).mono
      fun _ h => h.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hKL_fin, hΔ_small, hrhs_small] with n hn hfin hΔle hrhs
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hsm : Measurable (fun u : Fin (k n) → Euc n => m n + ∑ i, u i) := by fun_prop
  have : IsProbabilityMeasure (P0 n) :=
    ⟨by rw [Measure.map_apply hsm MeasurableSet.univ]; exact measure_univ⟩
  -- T_2(C/n) gives HasW2SqLe (Ptilde n) (P0 n) (2 * C * δ_n)
  have hW2_T2 : HasW2SqLe (Ptilde n) (P0 n) (2 * C * ((klDiv (Ptilde n) (P0 n)).toReal / (n : ℝ))) := by
    have h := hT2 n hn (Ptilde n) inferInstance hfin
    have heq : 2 * (C / (n : ℝ)) * (klDiv (Ptilde n) (P0 n)).toReal =
        2 * C * ((klDiv (Ptilde n) (P0 n)).toReal / (n : ℝ)) := by ring
    rwa [heq] at h
  -- Lemma 1 final assertion gives E[(1 - ‖Z₀‖)²] ≤ E[(1 - ‖Z₀‖²)²] = Var(‖Z₀‖²) + (E‖Z₀‖² - 1)² ≤ σ² + (E‖Z₀‖² - 1)²
  have hZ4_pi : Integrable (fun u : Fin (k n) → Euc n => ‖m n + ∑ i, u i‖ ^ 4) (Measure.pi (μs n)) := by
    have h4i : ∀ i : Fin (k n), Integrable (fun u : Fin (k n) → Euc n => ‖u i‖ ^ 4) (Measure.pi (μs n)) := fun i =>
      (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp (by rw [(measurePreserving_eval (μs n) i).map_eq]; exact hFourth n i)
    have hdom : Integrable (fun u : Fin (k n) → Euc n =>
        (((k n : ℝ) + 1) ^ 3) * (‖m n‖ ^ 4 + ∑ i : Fin (k n), ‖u i‖ ^ 4)) (Measure.pi (μs n)) :=
      ((integrable_const (‖m n‖ ^ 4)).add (integrable_finsetSum _ fun i _ => h4i i)).const_mul _
    refine Integrable.mono' hdom (hsm.norm.pow_const 4).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : ‖m n + ∑ i, u i‖ ≤ ‖m n‖ + ∑ i, ‖u i‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le Finset.univ u))
    have hsq_sum : ∀ f : Fin (k n) → ℝ, (∑ i, f i) ^ 2 ≤ (k n : ℝ) * ∑ i, (f i) ^ 2 := fun f => by
      have h0 : 0 ≤ ∑ i : Fin (k n), ∑ j : Fin (k n), (f i - f j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : Fin (k n), ∑ j : Fin (k n), (f i - f j) ^ 2 =
          2 * ((k n : ℝ) * ∑ i : Fin (k n), (f i) ^ 2 - (∑ i : Fin (k n), f i) ^ 2) := by
        have h1 : ∀ i : Fin (k n), ∑ j : Fin (k n), (f i - f j) ^ 2 =
            (k n : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : Fin (k n), f j) + ∑ j : Fin (k n), (f j) ^ 2 := by
          intro i
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]; ring
      linarith
    have h1 : (‖m n‖ + ∑ i, ‖u i‖) ^ 2 ≤ ((k n : ℝ) + 1) * (‖m n‖ ^ 2 + ∑ i, ‖u i‖ ^ 2) := by
      have hcs := hsq_sum (fun i => ‖u i‖)
      have hcross : 2 * ‖m n‖ * (∑ i, ‖u i‖) ≤ (k n : ℝ) * ‖m n‖ ^ 2 + ∑ i, ‖u i‖ ^ 2 := by
        have : 0 ≤ ∑ i : Fin (k n), (‖m n‖ - ‖u i‖) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ i : Fin (k n), (‖m n‖ - ‖u i‖) ^ 2 =
            (k n : ℝ) * ‖m n‖ ^ 2 - 2 * ‖m n‖ * (∑ i, ‖u i‖) + ∑ i, ‖u i‖ ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        linarith
      nlinarith
    have h2 : (‖m n‖ ^ 2 + ∑ i, ‖u i‖ ^ 2) ^ 2 ≤ ((k n : ℝ) + 1) * (‖m n‖ ^ 4 + ∑ i, ‖u i‖ ^ 4) := by
      have hcs := hsq_sum (fun i => ‖u i‖ ^ 2)
      have h4p : ∀ i : Fin (k n), (‖u i‖ ^ 2) ^ 2 = ‖u i‖ ^ 4 := fun _ => by ring
      simp_rw [h4p] at hcs
      have hcross : 2 * ‖m n‖ ^ 2 * (∑ i, ‖u i‖ ^ 2) ≤ (k n : ℝ) * ‖m n‖ ^ 4 + ∑ i, ‖u i‖ ^ 4 := by
        have : 0 ≤ ∑ i : Fin (k n), (‖m n‖ ^ 2 - ‖u i‖ ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ i : Fin (k n), (‖m n‖ ^ 2 - ‖u i‖ ^ 2) ^ 2 =
            (k n : ℝ) * ‖m n‖ ^ 4 - 2 * ‖m n‖ ^ 2 * (∑ i, ‖u i‖ ^ 2) + ∑ i, ‖u i‖ ^ 4 := by
          have hm4 : (‖m n‖ ^ 2) ^ 2 = ‖m n‖ ^ 4 := by ring
          simp_rw [sub_sq, h4p, hm4, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        linarith
      nlinarith
    have hpow4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
    have hsq2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have hsq4 : (‖m n‖ + ∑ i, ‖u i‖) ^ 4 = ((‖m n‖ + ∑ i, ‖u i‖) ^ 2) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((k n : ℝ) + 1))
    nlinarith [hpow4, hsq2, hsq4, hmul]
  have hZ4_P0 : Integrable (fun z : Euc n => ‖z‖ ^ 4) (P0 n) :=
    (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable hsm.aemeasurable).mpr hZ4_pi
  have hZ2_P0 : Integrable (fun z : Euc n => ‖z‖ ^ 2) (P0 n) := by
    refine Integrable.mono' (hZ4_P0.add (integrable_const (1 : ℝ)))
      (continuous_norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
  have hNorm1_P0 : Integrable (fun z : Euc n => (1 - ‖z‖) ^ 2) (P0 n) := by
    refine Integrable.mono' ((hZ2_P0.const_mul 2).add (integrable_const (2 : ℝ)))
      (by fun_prop : Continuous (fun z : Euc n => (1 - ‖z‖) ^ 2)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (1 + ‖z‖)]
  have hNormSq_P0 : Integrable (fun z : Euc n => (1 - ‖z‖ ^ 2) ^ 2) (P0 n) := by
    refine Integrable.mono' ((hZ4_P0.const_mul 2).add (integrable_const (2 : ℝ)))
      (by fun_prop : Continuous (fun z : Euc n => (1 - ‖z‖ ^ 2) ^ 2)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (1 + ‖z‖ ^ 2)]
  have hNormLe : (∫ z : Euc n, (1 - ‖z‖) ^ 2 ∂(P0 n)) ≤
      summandSigmaSq (m n) (μs n) + ((∫ z : Euc n, ‖z‖ ^ 2 ∂(P0 n)) - 1) ^ 2 := by
    have hpt1 : ∀ z : Euc n, (1 - ‖z‖) ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      intro z
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ (1 + ‖z‖) ^ 2 by nlinarith [norm_nonneg z])
        (sq_nonneg (1 - ‖z‖))
      nlinarith
    have hstep1 := integral_mono hNorm1_P0 hNormSq_P0 hpt1
    set μ2 : ℝ := ∫ z : Euc n, ‖z‖ ^ 2 ∂(P0 n)
    have hvar_ident : (∫ z : Euc n, (1 - ‖z‖ ^ 2) ^ 2 ∂(P0 n)) =
        (∫ z : Euc n, (‖z‖ ^ 2 - μ2) ^ 2 ∂(P0 n)) + (μ2 - 1) ^ 2 := by
      have h1 : (fun z : Euc n => (1 - ‖z‖ ^ 2) ^ 2) =
          fun z => ((‖z‖ ^ 2 - μ2) ^ 2 + (2 * (μ2 - 1)) * (‖z‖ ^ 2 - μ2)) + (μ2 - 1) ^ 2 := by
        ext z; ring
      have hInt_dev2 : Integrable (fun z : Euc n => (‖z‖ ^ 2 - μ2) ^ 2) (P0 n) := by
        refine Integrable.mono' ((hZ4_P0.const_mul 2).add (integrable_const (2 * μ2 ^ 2)))
          (by fun_prop : Continuous (fun z : Euc n => (‖z‖ ^ 2 - μ2) ^ 2)).aestronglyMeasurable ?_
        filter_upwards with z
        simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (‖z‖ ^ 2 + μ2)]
      have hInt_dev : Integrable (fun z : Euc n => (2 * (μ2 - 1)) * (‖z‖ ^ 2 - μ2)) (P0 n) :=
        (hZ2_P0.sub (integrable_const μ2)).const_mul _
      have hInt_12 : Integrable (fun z : Euc n => (‖z‖ ^ 2 - μ2) ^ 2 + (2 * (μ2 - 1)) * (‖z‖ ^ 2 - μ2)) (P0 n) :=
        hInt_dev2.add hInt_dev
      rw [h1, integral_add hInt_12 (integrable_const _),
        integral_add hInt_dev2 hInt_dev, integral_const_mul,
        integral_sub hZ2_P0 (integrable_const μ2), integral_const, integral_const]
      simp [probReal_univ, μ2]
    have hvar_le : (∫ z : Euc n, (‖z‖ ^ 2 - μ2) ^ 2 ∂(P0 n)) ≤ summandSigmaSq (m n) (μs n) := by
      have hlem1 := lemma_1_norm_sq_variance (m n) (μs n) (hCentered n) (hFourth n)
      have hμ2_eq : μ2 = ∫ u, ‖m n + ∑ i, u i‖ ^ 2 ∂(Measure.pi (μs n)) := by
        dsimp [μ2, P0]
        exact integral_map hsm.aemeasurable
          (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 2)).aestronglyMeasurable
      rw [hμ2_eq]
      dsimp [P0]
      set cU := ∫ u, ‖m n + ∑ i, u i‖ ^ 2 ∂(Measure.pi (μs n))
      rw [integral_map hsm.aemeasurable
        (by fun_prop : Continuous (fun z : Euc n => (‖z‖ ^ 2 - cU) ^ 2)).aestronglyMeasurable]
      exact hlem1
    linarith
  have hW2_X := radialNormalize_w2_le (e n) (he n hn) (Ptilde n) (P0 n) hW2_T2 hNorm1_P0 hNormLe
  have hnm : Measurable (radialNormalize (e n)) := by
    unfold radialNormalize
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (by fun_prop)
  have : IsProbabilityMeasure ((Ptilde n).map (radialNormalize (e n))) :=
    ⟨by rw [Measure.map_apply hnm MeasurableSet.univ]; exact measure_univ⟩
  have hXunit : ∀ᵐ x ∂((Ptilde n).map (radialNormalize (e n))), ‖x‖ = 1 := by
    refine (MeasureTheory.ae_map_iff hnm.aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mpr ?_
    refine ae_of_all _ fun v => ?_
    unfold radialNormalize
    split_ifs with hv
    · exact he n hn
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hε_nonneg : 0 ≤ εSeq n := by
    dsimp [εSeq]
    have hσ0 : 0 ≤ summandSigmaSq (m n) (μs n) := by
      unfold summandSigmaSq
      have ha : 0 ≤ ∑ i : Fin (k n), covQuad (μs n i) (m n) :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hb : 0 ≤ ∑ i : Fin (k n), ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs n i) :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
      have hc : 0 ≤ ∑ i : Fin (k n), ∑ j ∈ Finset.univ.filter (fun j : Fin (k n) => i < j),
          covCrossTrace (μs n i) (μs n j) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      linarith
    have hkl0 : 0 ≤ (klDiv (Ptilde n) (P0 n)).toReal / (n : ℝ) :=
      div_nonneg ENNReal.toReal_nonneg hn'.le
    positivity
  have hrate := rate_bound_of_w2_summands hn0 hs0 hs1 hε_nonneg
    ((Ptilde n).map (radialNormalize (e n))) hXunit (m n) (μs n) (d n)
    (hCentered n) (hFourth n) hW2_X (hCoupling n) hΔle
  have hΔ_nonneg : 0 ≤ ΔSeq n :=
    add_nonneg (Real.rpow_nonneg (summandSigmaSq_nonneg (m n) (μs n)) _)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) hε_nonneg) _)
  have hBound_nonneg : 0 ≤ 2 * gaussianRate s + 8 * rateLipConst s := by positivity
  have hratio : rankRatio n ≤ rankUpper n := le_max_left _ _
  refine hrate.trans (le_trans ?_ hrhs)
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hratio hIs0.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hBound_nonneg) hΔ_nonneg)) le_rfl

/-! ### 3. Theorem 5: Weakly Dependent Barrier ($m_n$-Dependent and $\beta$-Mixing) -/

/-- Block restriction of `z : Euc n` to contiguous block `j` of length `B` with gap `m`:
coordinates in `[j*(B+m), j*(B+m)+B)` are kept, all others zeroed. -/
def blockRestrict {n : ℕ} (B m : ℕ) (j : ℕ) (z : Euc n) : Euc n :=
  WithLp.toLp 2 (fun i : Fin n => if j * (B + m) ≤ i.1 ∧ i.1 < j * (B + m) + B then z i else 0)

theorem measurable_blockRestrict {n : ℕ} (B m j : ℕ) :
    Measurable (blockRestrict (n := n) B m j) := by
  unfold blockRestrict
  have hcont : Continuous (fun z : Euc n =>
      WithLp.toLp 2 (fun i : Fin n => if j * (B + m) ≤ i.1 ∧ i.1 < j * (B + m) + B then z i else 0)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.comp
      (continuous_pi fun i => by
        by_cases h : j * (B + m) ≤ i.1 ∧ i.1 < j * (B + m) + B
        · simp only [h, and_self, ↓reduceIte]; exact (PiLp.continuous_apply 2 _ i)
        · simp only [h, ↓reduceIte]; exact continuous_const).continuousAt
  exact hcont.measurable

theorem blockRestrict_inner_eq_zero {n : ℕ} (B m : ℕ) {j l : ℕ} (hjl : j ≠ l) (x y : Euc n) :
    ⟪blockRestrict B m j x, blockRestrict B m l y⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  simp only [blockRestrict, star_trivial]
  split_ifs with h1 h2
  · exfalso
    rcases lt_or_gt_of_ne hjl with hlt | hgt
    · have : (j + 1) * (B + m) ≤ l * (B + m) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (l + 1) * (B + m) ≤ j * (B + m) := Nat.mul_le_mul_right _ hgt
      nlinarith
  · simp
  · simp
  · simp

theorem blockRestrict_norm_fourth_le {n : ℕ} (B m j : ℕ) (z : Euc n) :
    ‖blockRestrict B m j z‖ ^ 4 ≤
      (B : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => j * (B + m) ≤ i.1 ∧ i.1 < j * (B + m) + B),
        (z i) ^ 4 := by
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => j * (B + m) ≤ i.1 ∧ i.1 < j * (B + m) + B)
  have hnorm2 : ‖blockRestrict B m j z‖ ^ 2 = ∑ i ∈ I, (z i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [blockRestrict, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hcard : I.card ≤ B := by
    have hsub : I.image Fin.val ⊆ Finset.Ico (j * (B + m)) (j * (B + m) + B) := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    have hc1 : I.card = (I.image Fin.val).card := (Finset.card_image_of_injective I Fin.val_injective).symm
    have hc2 := Finset.card_le_card hsub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc2
    omega
  have hcs : (∑ i ∈ I, (z i) ^ 2) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (z i) ^ 4 := by
    have h0 : 0 ≤ ∑ i ∈ I, ∑ l ∈ I, ((z i) ^ 2 - (z l) ^ 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ I, ∑ l ∈ I, ((z i) ^ 2 - (z l) ^ 2) ^ 2 =
        2 * ((I.card : ℝ) * ∑ i ∈ I, (z i) ^ 4 - (∑ i ∈ I, (z i) ^ 2) ^ 2) := by
      have h4 : ∀ i : Fin n, ((z i) ^ 2) ^ 2 = (z i) ^ 4 := fun _ => by ring
      have h1 : ∀ i ∈ I, ∑ l ∈ I, ((z i) ^ 2 - (z l) ^ 2) ^ 2 =
          (I.card : ℝ) * (z i) ^ 4 - 2 * (z i) ^ 2 * (∑ l ∈ I, (z l) ^ 2) + ∑ l ∈ I, (z l) ^ 4 := by
        intro i _
        simp_rw [sub_sq, h4, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]; ring
    linarith
  have hcard' : (I.card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcard
  have h4eq : ‖blockRestrict B m j z‖ ^ 4 = (‖blockRestrict B m j z‖ ^ 2) ^ 2 := by ring
  rw [h4eq, hnorm2]
  exact hcs.trans (mul_le_mul_of_nonneg_right hcard' (Finset.sum_nonneg fun _ _ => by positivity))

/-- Dropped-coordinate error bound for block sum `Z' = ∑_{j < K} blockRestrict B m j Z`:
`‖z - ∑_{j < K} blockRestrict B m j z‖² = ∑_{i ∉ ⋃_j I_j} (z i)²`,
and the number of dropped indices is at most `K * m + B + m`. -/
theorem block_dropped_card_le {n B m : ℕ} (hBm : 0 < B + m) :
    let K := n / (B + m)
    (Finset.univ.filter fun i : Fin n =>
      ¬ ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B).card ≤
      K * m + (B + m) := by
  intro K
  have hdisj : ∀ j : Fin K,
      (Finset.univ.filter fun i : Fin n => j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B).card = B := by
    intro j
    have hlt : j.1 * (B + m) + B ≤ n := by
      have h1 : (j.1 + 1) * (B + m) ≤ K * (B + m) := Nat.mul_le_mul_right _ j.2
      have h2 : K * (B + m) ≤ n := Nat.div_mul_le_self n (B + m)
      nlinarith
    let S := Finset.univ.filter fun i : Fin n => j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
    have himg : S.image Fin.val = Finset.Ico (j.1 * (B + m)) (j.1 * (B + m) + B) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, S]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
    have hc := Finset.card_image_of_injective S Fin.val_injective
    rw [himg, Nat.card_Ico, Nat.add_sub_cancel_left] at hc
    exact hc.symm
  let kept : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
  have hkept_eq : kept = Finset.univ.biUnion (fun j : Fin K =>
      Finset.univ.filter fun i : Fin n => j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B) := by
    ext i; simp [kept]
  have hpw : PairwiseDisjoint (Finset.univ : Finset (Fin K))
      (fun j : Fin K => Finset.univ.filter fun i : Fin n =>
        j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B) := by
    intro j _ l _ hjl
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hj hl
    have h1 := (Finset.mem_filter.mp hj).2
    have h2 := (Finset.mem_filter.mp hl).2
    have hne : j.1 ≠ l.1 := fun h => hjl (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j.1 + 1) * (B + m) ≤ l.1 * (B + m) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (l.1 + 1) * (B + m) ≤ j.1 * (B + m) := Nat.mul_le_mul_right _ hgt
      nlinarith
  have hkept_card : kept.card = K * B := by
    rw [hkept_eq, Finset.card_biUnion hpw]
    simp [hdisj]
  have hcompl : (Finset.univ.filter fun i : Fin n =>
      ¬ ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B).card + kept.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B)
    simpa [kept, add_comm] using this
  have hdiv : n < (K + 1) * (B + m) := by
    have := Nat.lt_div_mul_add hBm (a := n)
    have hadd : (K + 1) * (B + m) = n / (B + m) * (B + m) + (B + m) := by dsimp [K]; ring
    omega
  have hmul : (K + 1) * (B + m) = K * B + K * m + (B + m) := by ring
  omega

/-- **Theorem 5(a) ($m_n$-Dependent Barrier):**
If `Z^{(n)}` is centered, `m_n`-dependent with `m_n = o(n)`, `max_i E[Z_{n,i}²] ≤ K_1 / n`,
`max_i E[Z_{n,i}⁴] ≤ K_2 / n²`, and `W_2(P_n, Law(Z^{(n)})) → 0`, then
`limsup_{n→∞} -n⁻¹ log p_s(P_n) ≤ I(s)`. -/
theorem theorem_5a_m_dependent_barrier {s K1 K2 : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hUnit : ∀ n, 1 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → Euc n) (hZm : ∀ n, Measurable (Z n))
    (mSeq : ℕ → ℕ) (hm_sub : Tendsto (fun n : ℕ => (mSeq n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hW2_seq : ∃ εw : ℕ → ℝ, Tendsto εw atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → 0 ≤ εw n ∧ HasW2SqLe (P n) ((μ n).map (Z n)) (εw n))
    -- Block independence from m_n-dependence for B_n := max 1 ⌈√(m_n n)⌉
    (hBlockIndep : ∀ n, let B := max 1 (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))))
      let K := n / (B + mSeq n)
      ProbabilityTheory.iIndepFun (fun j : Fin K => fun ω => blockRestrict B (mSeq n) j.1 (Z n ω)) (μ n))
    (hCentered : ∀ n, let B := max 1 (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))))
      let K := n / (B + mSeq n)
      ∀ j : Fin K, (∫ ω, blockRestrict B (mSeq n) j.1 (Z n ω) ∂(μ n)) = 0)
    (hCoord2 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 2) (μ n) ∧ (∫ ω, (Z n ω i) ^ 2 ∂(μ n)) ≤ K1 / (n : ℝ))
    (hCoord4 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 4) (μ n) ∧ (∫ ω, (Z n ω i) ^ 4 ∂(μ n)) ≤ K2 / (n : ℝ) ^ 2)
    (hCoupling : ∀ n, let B := max 1 (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))))
      let K := n / (B + mSeq n)
      ∀ r : ℝ, 0 < r → r < 1 → ∀ j : Fin K,
        let μj := (μ n).map (fun ω => blockRestrict B (mSeq n) j.1 (Z n ω))
        ∃ Q : Measure (Euc n × Euc n),
          IsCoupling μj μj Q ∧
          (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂μj ∧
          klDiv Q (μj.prod μj) ≤ ENNReal.ofReal ((B : ℝ) * gaussianRate r)) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤ gaussianRate s + η := by
  intro η hη
  obtain ⟨εw, hεw_lim, hεw_w2⟩ := hW2_seq
  let Bseq : ℕ → ℕ := fun n => max 1 (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))))
  have hB_ge1 : ∀ n, 1 ≤ Bseq n := fun n => le_max_left _ _
  have hmB_lim : Tendsto (fun n : ℕ => (mSeq n : ℝ) / (Bseq n : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((mSeq n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hm_sub
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hsqrt
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hBpos : (0 : ℝ) < (Bseq n : ℝ) := by exact_mod_cast (by have := hB_ge1 n; omega : 0 < Bseq n)
    by_cases hm0 : mSeq n = 0
    · simp [hm0]
    · have hmpos : (0 : ℝ) < (mSeq n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hBge : Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) ≤ (Bseq n : ℝ) := by
        have h1 : Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) ≤ (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))) : ℝ) ≤ (Bseq n : ℝ) := by
          dsimp [Bseq]
          exact_mod_cast le_max_right 1 (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))))
        exact h1.trans h2
      have h1 : (mSeq n : ℝ) / (Bseq n : ℝ) ≤ (mSeq n : ℝ) / Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) :=
        div_le_div_of_nonneg_left hmpos.le (Real.sqrt_pos.mpr (mul_pos hmpos hn')) hBge
      have heq : (mSeq n : ℝ) / Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) = Real.sqrt ((mSeq n : ℝ) / (n : ℝ)) := by
        rw [Real.sqrt_mul hmpos.le, Real.sqrt_div hmpos.le]
        have hsm : 0 < Real.sqrt (mSeq n : ℝ) := Real.sqrt_pos.mpr hmpos
        have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
        field_simp [hsm.ne', hsn.ne']
        exact (Real.sq_sqrt hmpos.le).symm
      linarith
  have hBn_lim : Tendsto (fun n : ℕ => (Bseq n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((mSeq n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hm_sub
    have hsum : Tendsto (fun n : ℕ => Real.sqrt ((mSeq n : ℝ) / (n : ℝ)) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using hsqrt.add hinv
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hsum
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hB_le : (Bseq n : ℝ) ≤ Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) + 1 := by
      dsimp [Bseq]
      have h1 : (1 : ℝ) ≤ Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) + 1 := by linarith [Real.sqrt_nonneg ((mSeq n : ℝ) * (n : ℝ))]
      have h2 : (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))) : ℝ) ≤ Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
      have hcast : ((max 1 (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ)))) : ℕ) : ℝ) =
          max (1 : ℝ) (Nat.ceil (Real.sqrt ((mSeq n : ℝ) * (n : ℝ))) : ℝ) := by
        exact_mod_cast Nat.cast_max 1 _
      rw [hcast]; exact max_le h1 h2
    have hdiv := div_le_div_of_nonneg_right hB_le hn'.le
    have heq : Real.sqrt ((mSeq n : ℝ) * (n : ℝ)) / (n : ℝ) = Real.sqrt ((mSeq n : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
      field_simp [hsn.ne']
      rw [Real.sq_sqrt hn'.le]
    rw [add_div, heq] at hdiv
    exact hdiv
  -- Define upper bounds on ε_n and σ²_n that both → 0
  let errDrop : ℕ → ℝ := fun n => K1 * ((mSeq n : ℝ) / (Bseq n : ℝ) + (Bseq n : ℝ) / (n : ℝ) + (mSeq n : ℝ) / (n : ℝ))
  let εTot : ℕ → ℝ := fun n => (Real.sqrt (εw n) + Real.sqrt (errDrop n)) ^ 2
  let σBound : ℕ → ℝ := fun n => 2 * K2 * ((Bseq n : ℝ) / (n : ℝ))
  have herr_lim : Tendsto errDrop atTop (𝓝 0) := by
    simpa [errDrop] using ((hmB_lim.add hBn_lim).add hm_sub).const_mul K1
  have hεTot_lim : Tendsto εTot atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (εw n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hεw_lim
    have h2 : Tendsto (fun n => Real.sqrt (errDrop n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp herr_lim
    simpa [εTot] using (h1.add h2).pow 2
  have hσ_lim : Tendsto σBound atTop (𝓝 0) := by
    simpa [σBound] using hBn_lim.const_mul (2 * K2)
  let ΔBound : ℕ → ℝ := fun n => (σBound n) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)
  have hΔ_lim : Tendsto ΔBound atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) := Real.continuous_rpow_const (by positivity)
    have h1 : Tendsto (fun n => (σBound n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using (hc.tendsto 0).comp hσ_lim
    have h2 : Tendsto (fun n => (12 * εTot n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
        (hc.tendsto 0).comp (by simpa using hεTot_lim.const_mul 12)
    simpa [ΔBound] using h1.add h2
  have hIs0 : 0 ≤ gaussianRate s := by
    dsimp [gaussianRate]
    have ha : 0 < 1 - s ^ 2 := by nlinarith
    have hb : 1 - s ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.log_nonpos ha.le hb]
  have hLs0 : 0 ≤ rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  have hC0 : 0 ≤ 2 * gaussianRate s + 8 * rateLipConst s := by linarith
  have hΔ_ev : ∀ᶠ n : ℕ in atTop, ΔBound n ≤ (1 - s) / 8 :=
    (hΔ_lim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (1 - s) / 8))).mono fun _ h => h.le
  have hrhs_ev : ∀ᶠ n : ℕ in atTop,
      (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n + 2 * Real.log 2 / (n : ℝ) ≤ η := by
    have hlog : Tendsto (fun n : ℕ => 2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := 2 * Real.log 2)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ => (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n +
        2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hΔ_lim.const_mul _).add hlog
    exact (hlim.eventually (eventually_lt_nhds hη)).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hΔ_ev, hrhs_ev] with n hn hΔle hrhs
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  set B := Bseq n
  set m := mSeq n
  set K := n / (B + m)
  have hBpos : 0 < B := by have := hB_ge1 n; omega
  have hBm_pos : 0 < B + m := by omega
  let U : Fin K → Ω n → Euc n := fun j ω => blockRestrict B m j.1 (Z n ω)
  let Z' : Ω n → Euc n := fun ω => ∑ j : Fin K, U j ω
  have hUm : ∀ j : Fin K, Measurable (U j) := fun j => (measurable_blockRestrict B m j.1).comp (hZm n)
  have hZ'm : Measurable Z' := Finset.measurable_sum _ fun j _ => hUm j
  let μs : Fin K → Measure (Euc n) := fun j => (μ n).map (U j)
  have : ∀ j, IsProbabilityMeasure (μs j) := fun j =>
    ⟨by rw [Measure.map_apply (hUm j) MeasurableSet.univ]; exact measure_univ⟩
  -- Law of Z' equals pushforward of Measure.pi μs by sum (by independence!)
  have hZ'_law : (μ n).map Z' = (Measure.pi μs).map (fun u : Fin K → Euc n => (0 : Euc n) + ∑ j : Fin K, u j) := by
    have hpi : (μ n).map (fun ω => fun j : Fin K => U j ω) = Measure.pi μs :=
      (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun j => (hUm j).aemeasurable)).mp (hBlockIndep n)
    have hsm : Measurable (fun u : Fin K → Euc n => (0 : Euc n) + ∑ j : Fin K, u j) := by fun_prop
    have hpi_m : Measurable (fun ω : Ω n => fun j : Fin K => U j ω) := measurable_pi_iff.mpr hUm
    rw [← hpi, Measure.map_map hsm hpi_m]
    congr 1; ext ω; simp [Z']
  -- Drop-coordinate L² bound: E‖Z - Z'‖² ≤ errDrop n
  have hW2_drop : HasW2SqLe ((μ n).map (Z n)) ((μ n).map Z') (errDrop n) := by
    let γ : Measure (Euc n × Euc n) := (μ n).map (fun ω => (Z n ω, Z' ω))
    have hφm : Measurable (fun ω => (Z n ω, Z' ω)) := (hZm n).prodMk hZ'm
    have : IsProbabilityMeasure γ := ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
    have hfst : γ.map Prod.fst = (μ n).map (Z n) := by
      dsimp [γ]; rw [Measure.map_map measurable_fst hφm]; rfl
    have hsnd : γ.map Prod.snd = (μ n).map Z' := by
      dsimp [γ]; rw [Measure.map_map measurable_snd hφm]; rfl
    let dropSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      ¬ ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
    have hpt_eq : ∀ ω : Ω n, ‖Z n ω - Z' ω‖ ^ 2 = ∑ i ∈ dropSet, (Z n ω i) ^ 2 := by
      intro ω
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hZ'i : (Z' ω) i = if ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B then Z n ω i else 0 := by
        dsimp [Z', U]
        have hsum_eval : (∑ j : Fin K, blockRestrict B m j.1 (Z n ω)) i =
            ∑ j : Fin K, (blockRestrict B m j.1 (Z n ω)) i := by
          simp
        rw [hsum_eval]
        by_cases hex : ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
        · rw [if_pos hex]
          obtain ⟨j₀, hj₀⟩ := hex
          rw [Finset.sum_eq_single j₀]
          · simp [blockRestrict, hj₀]
          · intro j _ hne
            simp only [blockRestrict]
            split_ifs with hj
            · exfalso
              have hne' : j.1 ≠ j₀.1 := fun h => hne (Fin.ext h)
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · have : (j.1 + 1) * (B + m) ≤ j₀.1 * (B + m) := Nat.mul_le_mul_right _ hlt; nlinarith
              · have : (j₀.1 + 1) * (B + m) ≤ j.1 * (B + m) := Nat.mul_le_mul_right _ hgt; nlinarith
            · rfl
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · rw [if_neg hex]
          apply Finset.sum_eq_zero; intro j _
          simp only [blockRestrict]
          split_ifs with hj
          · exact absurd ⟨j, hj⟩ hex
          · rfl
      have hsub : (Z n ω - Z' ω) i = Z n ω i - (Z' ω) i := rfl
      rw [hsub, hZ'i]
      split_ifs <;> simp
    have hInt_ω : Integrable (fun ω => ‖Z n ω - Z' ω‖ ^ 2) (μ n) := by
      simp_rw [hpt_eq]
      exact integrable_finsetSum dropSet fun i _ => (hCoord2 n hn i).1
    have hInt_γ : Integrable (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2) γ :=
      (integrable_map_measure (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
        hφm.aemeasurable).mpr hInt_ω
    have hLe : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γ) ≤ errDrop n := by
      dsimp [γ]
      rw [integral_map hφm.aemeasurable
        (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable]
      simp_rw [hpt_eq]
      rw [integral_finsetSum dropSet fun i _ => (hCoord2 n hn i).1]
      have hsum_le : ∑ i ∈ dropSet, ∫ ω, (Z n ω i) ^ 2 ∂(μ n) ≤ (dropSet.card : ℝ) * (K1 / (n : ℝ)) := by
        calc ∑ i ∈ dropSet, ∫ ω, (Z n ω i) ^ 2 ∂(μ n)
            ≤ ∑ _i ∈ dropSet, (K1 / (n : ℝ)) := Finset.sum_le_sum fun i _ => (hCoord2 n hn i).2
          _ = (dropSet.card : ℝ) * (K1 / (n : ℝ)) := by simp
      have hcard_le : (dropSet.card : ℝ) ≤ (K : ℝ) * (m : ℝ) + ((B : ℝ) + (m : ℝ)) := by
        exact_mod_cast block_dropped_card_le (n := n) (B := B) (m := m) hBm_pos
      have hK_le : (K : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
        have h1 : K * B ≤ n := (Nat.mul_le_mul_left K (Nat.le_add_right B m)).trans (Nat.div_mul_le_self n (B + m))
        have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
        rw [le_div_iff₀ hB']
        exact_mod_cast h1
      have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
      have h1 : ((K : ℝ) * (m : ℝ) + ((B : ℝ) + (m : ℝ))) * (K1 / (n : ℝ)) ≤ errDrop n := by
        dsimp [errDrop, B, m]
        have hKm : (K : ℝ) * (m : ℝ) / (n : ℝ) ≤ (m : ℝ) / (B : ℝ) := by
          rw [div_le_div_iff₀ hn' hB']
          have hmul := mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg m)
          have h2 := (le_div_iff₀ hB').mp hK_le
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have heq : ((K : ℝ) * (m : ℝ) + ((B : ℝ) + (m : ℝ))) * (K1 / (n : ℝ)) =
            K1 * ((K : ℝ) * (m : ℝ) / (n : ℝ) + (B : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by linarith) hK1.le
      exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans h1)
    exact ⟨γ, ⟨inferInstance, hfst, hsnd⟩, hInt_γ, hLe⟩
  -- Triangle inequality: HasW2SqLe (P n) (Law Z') (εTot n)
  have : IsProbabilityMeasure ((μ n).map (Z n)) :=
    ⟨by rw [Measure.map_apply (hZm n) MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((μ n).map Z') :=
    ⟨by rw [Measure.map_apply hZ'm MeasurableSet.univ]; exact measure_univ⟩
  have herr0 : 0 ≤ errDrop n := by
    dsimp [errDrop]
    have h1 : 0 ≤ (mSeq n : ℝ) / (Bseq n : ℝ) := by positivity
    have h2 : 0 ≤ (Bseq n : ℝ) / (n : ℝ) := by positivity
    have h3 : 0 ≤ (mSeq n : ℝ) / (n : ℝ) := by positivity
    nlinarith
  have hW2_Z' : HasW2SqLe (P n)
      ((Measure.pi μs).map (fun u : Fin K → Euc n => (0 : Euc n) + ∑ j : Fin K, u j)) (εTot n) := by
    rw [← hZ'_law]
    exact hasW2SqLe_triangle (hεw_w2 n hn).1 herr0 (hεw_w2 n hn).2 hW2_drop
  -- Fourth-moment integrability and σ²(Z') ≤ σBound n
  have hFourth : ∀ j : Fin K, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs j) := by
    intro j
    refine (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable (hUm j).aemeasurable).mpr ?_
    let Ij := Finset.univ.filter (fun i : Fin n => j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B)
    have hdom : Integrable (fun ω => (B : ℝ) * ∑ i ∈ Ij, (Z n ω i) ^ 4) (μ n) :=
      (integrable_finsetSum Ij fun i _ => (hCoord4 n hn i).1).const_mul (B : ℝ)
    refine Integrable.mono' hdom ((hUm j).norm.pow_const 4).aestronglyMeasurable ?_
    filter_upwards with ω
    change ‖‖U j ω‖ ^ 4‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (U j ω)) 4)]
    exact blockRestrict_norm_fourth_le B m j.1 (Z n ω)
  have hCentered_μs : ∀ j : Fin K, (∫ x, x ∂(μs j)) = 0 := by
    intro j
    dsimp [μs]
    change (∫ x : Euc n, id x ∂((μ n).map (U j))) = 0
    rw [integral_map (hUm j).aemeasurable aestronglyMeasurable_id]
    exact hCentered n j
  have hSigma_le : summandSigmaSq (0 : Euc n) μs ≤ σBound n := by
    unfold summandSigmaSq
    have hcov0 : ∑ j : Fin K, covQuad (μs j) (0 : Euc n) = 0 := by
      apply Finset.sum_eq_zero; intro j _; unfold covQuad; simp
    have hcross0 : ∑ j : Fin K, ∑ l ∈ Finset.univ.filter (fun l : Fin K => j < l),
        covCrossTrace (μs j) (μs l) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro l hl
      have hne : j.1 ≠ l.1 := ne_of_lt (Finset.mem_filter.mp hl).2
      unfold covCrossTrace
      dsimp [μs]
      rw [Measure.map_prod_map (μ n) (μ n) (hUm j) (hUm l),
        integral_map ((hUm j).prodMap (hUm l)).aemeasurable
          (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable]
      have h0 : ∀ p : Ω n × Ω n, ⟪U j p.1, U l p.2⟫_ℝ ^ 2 = 0 := fun p => by
        dsimp [U]; rw [blockRestrict_inner_eq_zero B m hne]; norm_num
      simp [h0]
    rw [hcov0, hcross0, mul_zero, zero_add, mul_zero, add_zero]
    have h4_sum : ∑ j : Fin K, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j) ≤ K2 * ((B : ℝ) / (n : ℝ)) := by
      let I : Fin K → Finset (Fin n) := fun j =>
        Finset.univ.filter (fun i : Fin n => j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B)
      have hj_le : ∀ j : Fin K, (∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j)) ≤
          (B : ℝ) * ∑ i ∈ I j, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := by
        intro j
        dsimp [μs]
        rw [integral_map (hUm j).aemeasurable (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable]
        have hdom : Integrable (fun ω => (B : ℝ) * ∑ i ∈ I j, (Z n ω i) ^ 4) (μ n) :=
          (integrable_finsetSum (I j) fun i _ => (hCoord4 n hn i).1).const_mul (B : ℝ)
        have hInt_U4 : Integrable (fun ω => ‖U j ω‖ ^ 4) (μ n) :=
          (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable (hUm j).aemeasurable).mp (hFourth j)
        have hle := integral_mono hInt_U4 hdom fun ω => blockRestrict_norm_fourth_le B m j.1 (Z n ω)
        rw [integral_const_mul, integral_finsetSum (I j) fun i _ => (hCoord4 n hn i).1] at hle
        exact hle
      have hpw : PairwiseDisjoint (Finset.univ : Finset (Fin K)) I := by
        intro j _ l _ hjl
        dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro i hj hl
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hl).2
        have hne : j.1 ≠ l.1 := fun h => hjl (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j.1 + 1) * (B + m) ≤ l.1 * (B + m) := Nat.mul_le_mul_right _ hlt; nlinarith
        · have : (l.1 + 1) * (B + m) ≤ j.1 * (B + m) := Nat.mul_le_mul_right _ hgt; nlinarith
      calc ∑ j : Fin K, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j)
          ≤ ∑ j : Fin K, (B : ℝ) * ∑ i ∈ I j, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) :=
            Finset.sum_le_sum fun j _ => hj_le j
        _ = (B : ℝ) * ∑ j : Fin K, ∑ i ∈ I j, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := (Finset.mul_sum _ _ _).symm
        _ = (B : ℝ) * ∑ i ∈ Finset.univ.biUnion I, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := by
            rw [Finset.sum_biUnion hpw]
        _ ≤ (B : ℝ) * ∑ i : Fin n, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => integral_nonneg fun _ => by positivity
        _ ≤ (B : ℝ) * ∑ _i : Fin n, (K2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hCoord4 n hn i).2) (Nat.cast_nonneg B)
        _ = K2 * ((B : ℝ) / (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn'.ne']
    dsimp [σBound]; linarith
  have hσ_nonneg : 0 ≤ summandSigmaSq (0 : Euc n) μs := by
    unfold summandSigmaSq
    have ha : 0 ≤ ∑ j : Fin K, covQuad (μs j) (0 : Euc n) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ ∑ j : Fin K, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    have hc : 0 ≤ ∑ j : Fin K, ∑ l ∈ Finset.univ.filter (fun l : Fin K => j < l),
        covCrossTrace (μs j) (μs l) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    linarith
  have hΔ_le : (summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3) ≤ ΔBound n := by
    have h1 := Real.rpow_le_rpow hσ_nonneg hSigma_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
    dsimp [ΔBound]; linarith
  have hrate := rate_bound_of_w2_summands hn0 hs0 hs1 (by dsimp [εTot]; positivity)
    (P n) (hUnit n hn) (0 : Euc n) μs (fun _ => B) hCentered_μs hFourth hW2_Z'
    (hCoupling n) (hΔ_le.trans hΔle)
  have hD_le1 : (((∑ _j : Fin K, B : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [div_le_one hn']
    have h1 : K * B ≤ n := (Nat.mul_le_mul_left K (Nat.le_add_right B m)).trans (Nat.div_mul_le_self n (B + m))
    simpa [Finset.sum_const, smul_eq_mul] using (show ((K * B : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast h1)
  have h1 := mul_le_of_le_one_left hIs0 hD_le1
  have hΔ0 : 0 ≤ (summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3) := by
    positivity
  have h2 : (((∑ _j : Fin K, B : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
      ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)) ≤
      (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n := by
    calc (((∑ _j : Fin K, B : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
          ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3))
        ≤ 1 * (2 * gaussianRate s + 8 * rateLipConst s) *
            ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_le1 hC0) hΔ0
      _ = (2 * gaussianRate s + 8 * rateLipConst s) *
            ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n :=
          mul_le_mul_of_nonneg_left hΔ_le hC0
  linarith

/-- **Theorem 5(b) ($\beta$-Mixing Barrier):**
If `Z^{(n)}` is centered, bounded `|Z_{n,i}| ≤ K_3 / √n` a.s., with `max_i E[Z_{n,i}²] ≤ K_1/n`,
`max_i E[Z_{n,i}⁴] ≤ K_2/n²`, `W_2(P_n, Law(Z^{(n)})) → 0`, and `(B_n, m_n)` satisfy
`m_n/B_n → 0`, `B_n/n → 0`, `(n/B_n) β_n(m_n) → 0` with Berbee block couplings, then
`limsup_{n→∞} -n⁻¹ log p_s(P_n) ≤ I(s)`. -/
theorem theorem_5b_beta_mixing_barrier {s K1 K2 K3 : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hUnit : ∀ n, 1 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → Euc n) (hZm : ∀ n, Measurable (Z n))
    (mSeq BSeq : ℕ → ℕ) (βSeq : ℕ → ℝ)
    (hB_ge1 : ∀ n, 1 ≤ BSeq n)
    (hβ_nonneg : ∀ n, 0 ≤ βSeq n)
    (hmB_lim : Tendsto (fun n : ℕ => (mSeq n : ℝ) / (BSeq n : ℝ)) atTop (𝓝 0))
    (hBn_lim : Tendsto (fun n : ℕ => (BSeq n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hMix_lim : Tendsto (fun n : ℕ => ((n : ℝ) / (BSeq n : ℝ)) * βSeq n) atTop (𝓝 0))
    (hW2_seq : ∃ εw : ℕ → ℝ, Tendsto εw atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → 0 ≤ εw n ∧ HasW2SqLe (P n) ((μ n).map (Z n)) (εw n))
    (hBounded : ∀ n, 1 ≤ n → ∀ᵐ ω ∂(μ n), ∀ i : Fin n, |Z n ω i| ≤ K3 / Real.sqrt (n : ℝ))
    (hCentered : ∀ n, let K := n / (BSeq n + mSeq n)
      ∀ j : Fin K, (∫ ω, blockRestrict (BSeq n) (mSeq n) j.1 (Z n ω) ∂(μ n)) = 0)
    (hCoord2 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 2) (μ n) ∧ (∫ ω, (Z n ω i) ^ 2 ∂(μ n)) ≤ K1 / (n : ℝ))
    (hCoord4 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 4) (μ n) ∧ (∫ ω, (Z n ω i) ^ 4 ∂(μ n)) ≤ K2 / (n : ℝ) ^ 2)
    (hBerbee : ∀ n, let K := n / (BSeq n + mSeq n)
      BerbeeBlockCoupling (μ n) n K (fun j ω => blockRestrict (BSeq n) (mSeq n) j.1 (Z n ω)) (βSeq n))
    (hCoupling : ∀ n, let K := n / (BSeq n + mSeq n)
      ∀ r : ℝ, 0 < r → r < 1 → ∀ j : Fin K,
        let μj := (μ n).map (fun ω => blockRestrict (BSeq n) (mSeq n) j.1 (Z n ω))
        ∃ Q : Measure (Euc n × Euc n),
          IsCoupling μj μj Q ∧
          (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂μj ∧
          klDiv Q (μj.prod μj) ≤ ENNReal.ofReal ((BSeq n : ℝ) * gaussianRate r)) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤ gaussianRate s + η := by
  intro η hη
  obtain ⟨εw, hεw_lim, hεw_w2⟩ := hW2_seq
  have hm_sub : Tendsto (fun n : ℕ => (mSeq n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ => ((mSeq n : ℝ) / (BSeq n : ℝ)) * ((BSeq n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by simpa using hmB_lim.mul hBn_lim
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hBpos : (BSeq n : ℝ) ≠ 0 := by exact_mod_cast (by have := hB_ge1 n; omega : BSeq n ≠ 0)
    field_simp [hBpos]
  let errDrop : ℕ → ℝ := fun n => K1 * ((mSeq n : ℝ) / (BSeq n : ℝ) + (BSeq n : ℝ) / (n : ℝ) + (mSeq n : ℝ) / (n : ℝ))
  let errBerb : ℕ → ℝ := fun n => 4 * K3 ^ 2 * (((n : ℝ) / (BSeq n : ℝ)) * βSeq n)
  let εMid : ℕ → ℝ := fun n => (Real.sqrt (εw n) + Real.sqrt (errDrop n)) ^ 2
  let εTot : ℕ → ℝ := fun n => (Real.sqrt (εMid n) + Real.sqrt (errBerb n)) ^ 2
  let σBound : ℕ → ℝ := fun n => 2 * K2 * ((BSeq n : ℝ) / (n : ℝ))
  have herr_lim : Tendsto errDrop atTop (𝓝 0) := by
    simpa [errDrop] using ((hmB_lim.add hBn_lim).add hm_sub).const_mul K1
  have hberb_lim : Tendsto errBerb atTop (𝓝 0) := by
    simpa [errBerb] using hMix_lim.const_mul (4 * K3 ^ 2)
  have hεMid_lim : Tendsto εMid atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (εw n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hεw_lim
    have h2 : Tendsto (fun n => Real.sqrt (errDrop n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp herr_lim
    simpa [εMid] using (h1.add h2).pow 2
  have hεTot_lim : Tendsto εTot atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (εMid n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hεMid_lim
    have h2 : Tendsto (fun n => Real.sqrt (errBerb n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hberb_lim
    simpa [εTot] using (h1.add h2).pow 2
  have hσ_lim : Tendsto σBound atTop (𝓝 0) := by
    simpa [σBound] using hBn_lim.const_mul (2 * K2)
  let ΔBound : ℕ → ℝ := fun n => (σBound n) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)
  have hΔ_lim : Tendsto ΔBound atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) := Real.continuous_rpow_const (by positivity)
    have h1 : Tendsto (fun n => (σBound n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using (hc.tendsto 0).comp hσ_lim
    have h2 : Tendsto (fun n => (12 * εTot n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
        (hc.tendsto 0).comp (by simpa using hεTot_lim.const_mul 12)
    simpa [ΔBound] using h1.add h2
  have hIs0 : 0 ≤ gaussianRate s := by
    dsimp [gaussianRate]
    have ha : 0 < 1 - s ^ 2 := by nlinarith
    have hb : 1 - s ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.log_nonpos ha.le hb]
  have hLs0 : 0 ≤ rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  have hC0 : 0 ≤ 2 * gaussianRate s + 8 * rateLipConst s := by linarith
  have hΔ_ev : ∀ᶠ n : ℕ in atTop, ΔBound n ≤ (1 - s) / 8 :=
    (hΔ_lim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (1 - s) / 8))).mono fun _ h => h.le
  have hrhs_ev : ∀ᶠ n : ℕ in atTop,
      (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n + 2 * Real.log 2 / (n : ℝ) ≤ η := by
    have hlog : Tendsto (fun n : ℕ => 2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := 2 * Real.log 2)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ => (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n +
        2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hΔ_lim.const_mul _).add hlog
    exact (hlim.eventually (eventually_lt_nhds hη)).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hΔ_ev, hrhs_ev] with n hn hΔle hrhs
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  set B := BSeq n
  set m := mSeq n
  set K := n / (B + m)
  have hBpos : 0 < B := by have := hB_ge1 n; omega
  have hBm_pos : 0 < B + m := by omega
  let U : Fin K → Ω n → Euc n := fun j ω => blockRestrict B m j.1 (Z n ω)
  let Z' : Ω n → Euc n := fun ω => ∑ j : Fin K, U j ω
  have hUm : ∀ j : Fin K, Measurable (U j) := fun j => (measurable_blockRestrict B m j.1).comp (hZm n)
  have hZ'm : Measurable Z' := Finset.measurable_sum _ fun j _ => hUm j
  let μs : Fin K → Measure (Euc n) := fun j => (μ n).map (U j)
  have : ∀ j, IsProbabilityMeasure (μs j) := fun j =>
    ⟨by rw [Measure.map_apply (hUm j) MeasurableSet.univ]; exact measure_univ⟩
  -- Drop-coordinate L² bound: HasW2SqLe (Law Z) (Law Z') (errDrop n)
  have hW2_drop : HasW2SqLe ((μ n).map (Z n)) ((μ n).map Z') (errDrop n) := by
    let γ : Measure (Euc n × Euc n) := (μ n).map (fun ω => (Z n ω, Z' ω))
    have hφm : Measurable (fun ω => (Z n ω, Z' ω)) := (hZm n).prodMk hZ'm
    have : IsProbabilityMeasure γ := ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
    have hfst : γ.map Prod.fst = (μ n).map (Z n) := by
      dsimp [γ]; rw [Measure.map_map measurable_fst hφm]; rfl
    have hsnd : γ.map Prod.snd = (μ n).map Z' := by
      dsimp [γ]; rw [Measure.map_map measurable_snd hφm]; rfl
    let dropSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      ¬ ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
    have hpt_eq : ∀ ω : Ω n, ‖Z n ω - Z' ω‖ ^ 2 = ∑ i ∈ dropSet, (Z n ω i) ^ 2 := by
      intro ω
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hZ'i : (Z' ω) i = if ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B then Z n ω i else 0 := by
        dsimp [Z', U]
        have hsum_eval : (∑ j : Fin K, blockRestrict B m j.1 (Z n ω)) i =
            ∑ j : Fin K, (blockRestrict B m j.1 (Z n ω)) i := by simp
        rw [hsum_eval]
        by_cases hex : ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
        · rw [if_pos hex]; obtain ⟨j₀, hj₀⟩ := hex
          rw [Finset.sum_eq_single j₀]
          · simp [blockRestrict, hj₀]
          · intro j _ hne; simp only [blockRestrict]; split_ifs with hj
            · exfalso; have hne' : j.1 ≠ j₀.1 := fun h => hne (Fin.ext h)
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · have : (j.1 + 1) * (B + m) ≤ j₀.1 * (B + m) := Nat.mul_le_mul_right _ hlt; nlinarith
              · have : (j₀.1 + 1) * (B + m) ≤ j.1 * (B + m) := Nat.mul_le_mul_right _ hgt; nlinarith
            · rfl
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · rw [if_neg hex]; apply Finset.sum_eq_zero; intro j _
          simp only [blockRestrict]; split_ifs with hj
          · exact absurd ⟨j, hj⟩ hex
          · rfl
      have hsub : (Z n ω - Z' ω) i = Z n ω i - (Z' ω) i := rfl
      rw [hsub, hZ'i]; split_ifs <;> simp
    have hInt_ω : Integrable (fun ω => ‖Z n ω - Z' ω‖ ^ 2) (μ n) := by
      simp_rw [hpt_eq]; exact integrable_finsetSum dropSet fun i _ => (hCoord2 n hn i).1
    have hInt_γ : Integrable (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2) γ :=
      (integrable_map_measure (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
        hφm.aemeasurable).mpr hInt_ω
    have hLe : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γ) ≤ errDrop n := by
      dsimp [γ]
      rw [integral_map hφm.aemeasurable
        (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable]
      simp_rw [hpt_eq]; rw [integral_finsetSum dropSet fun i _ => (hCoord2 n hn i).1]
      have hsum_le : ∑ i ∈ dropSet, ∫ ω, (Z n ω i) ^ 2 ∂(μ n) ≤ (dropSet.card : ℝ) * (K1 / (n : ℝ)) := by
        calc ∑ i ∈ dropSet, ∫ ω, (Z n ω i) ^ 2 ∂(μ n)
            ≤ ∑ _i ∈ dropSet, (K1 / (n : ℝ)) := Finset.sum_le_sum fun i _ => (hCoord2 n hn i).2
          _ = (dropSet.card : ℝ) * (K1 / (n : ℝ)) := by simp
      have hcard_le : (dropSet.card : ℝ) ≤ (K : ℝ) * (m : ℝ) + ((B : ℝ) + (m : ℝ)) := by
        exact_mod_cast block_dropped_card_le (n := n) (B := B) (m := m) hBm_pos
      have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
      have hK_le : (K : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
        have h1 : K * B ≤ n := (Nat.mul_le_mul_left K (Nat.le_add_right B m)).trans (Nat.div_mul_le_self n (B + m))
        rw [le_div_iff₀ hB']; exact_mod_cast h1
      have h1 : ((K : ℝ) * (m : ℝ) + ((B : ℝ) + (m : ℝ))) * (K1 / (n : ℝ)) ≤ errDrop n := by
        dsimp [errDrop, B, m]
        have hKm : (K : ℝ) * (m : ℝ) / (n : ℝ) ≤ (m : ℝ) / (B : ℝ) := by
          rw [div_le_div_iff₀ hn' hB']
          have h2 := (le_div_iff₀ hB').mp hK_le
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have heq : ((K : ℝ) * (m : ℝ) + ((B : ℝ) + (m : ℝ))) * (K1 / (n : ℝ)) =
            K1 * ((K : ℝ) * (m : ℝ) / (n : ℝ) + (B : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) hK1.le
      exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans h1)
    exact ⟨γ, ⟨inferInstance, hfst, hsnd⟩, hInt_γ, hLe⟩
  -- Berbee coupling between Law(Z') and Law(∑ Ut_j) = (Measure.pi μs).map sum
  let BC := hBerbee n
  letI := BC.mΩ'; have := BC.hProb'
  let Z'_b : BC.Ω' → Euc n := fun ω => ∑ j : Fin K, BC.U' j ω
  let Zt_b : BC.Ω' → Euc n := fun ω => ∑ j : Fin K, BC.Ut j ω
  have hZ'b_m : Measurable Z'_b := Finset.measurable_sum _ fun j _ => BC.hU'_meas j
  have hZtb_m : Measurable Zt_b := Finset.measurable_sum _ fun j _ => BC.hUt_meas j
  have hZt_law : BC.μ'.map Zt_b = (Measure.pi μs).map (fun u : Fin K → Euc n => (0 : Euc n) + ∑ j : Fin K, u j) := by
    have hpi : BC.μ'.map (fun ω => fun j : Fin K => BC.Ut j ω) = Measure.pi μs := by
      have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun j => (BC.hUt_meas j).aemeasurable)).mp BC.hIndep
      simpa only [μs, BC.hMarg] using h
    have hsm : Measurable (fun u : Fin K → Euc n => (0 : Euc n) + ∑ j : Fin K, u j) := by fun_prop
    rw [← hpi, Measure.map_map hsm (measurable_pi_iff.mpr BC.hUt_meas)]
    congr 1; ext ω; simp [Zt_b]
  -- Norm bound: ‖Z'‖ ≤ K3 a.s. and ‖Zt‖ ≤ K3 a.s.
  have hZ'_norm_ae : ∀ᵐ x ∂((μ n).map Z'), ‖x‖ ≤ K3 := by
    refine (MeasureTheory.ae_map_iff hZ'm.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).mpr ?_
    filter_upwards [hBounded n hn] with ω hω
    have hsq : ‖Z' ω‖ ^ 2 ≤ K3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      have hterm : ∀ i : Fin n, (Z' ω i) ^ 2 ≤ (K3 / Real.sqrt (n : ℝ)) ^ 2 := by
        intro i
        have hZ'i : |(Z' ω) i| ≤ |Z n ω i| := by
          dsimp [Z', U]
          have hsum_eval : (∑ j : Fin K, blockRestrict B m j.1 (Z n ω)) i =
              ∑ j : Fin K, (blockRestrict B m j.1 (Z n ω)) i := by simp
          rw [hsum_eval]
          by_cases hex : ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
          · obtain ⟨j₀, hj₀⟩ := hex
            rw [Finset.sum_eq_single j₀]
            · simp [blockRestrict, hj₀]
            · intro j _ hne; simp only [blockRestrict]; split_ifs with hj
              · exfalso; have hne' : j.1 ≠ j₀.1 := fun h => hne (Fin.ext h)
                rcases lt_or_gt_of_ne hne' with hlt | hgt
                · have : (j.1 + 1) * (B + m) ≤ j₀.1 * (B + m) := Nat.mul_le_mul_right _ hlt; nlinarith
                · have : (j₀.1 + 1) * (B + m) ≤ j.1 * (B + m) := Nat.mul_le_mul_right _ hgt; nlinarith
              · rfl
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · rw [Finset.sum_eq_zero]; · simp
            · intro j _; simp only [blockRestrict]; split_ifs with hj
              · exact absurd ⟨j, hj⟩ hex
              · rfl
        have hle := hZ'i.trans (hω i)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      calc ∑ i : Fin n, (Z' ω i) ^ 2
          ≤ ∑ _i : Fin n, (K3 / Real.sqrt (n : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = (n : ℝ) * (K3 ^ 2 / (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              div_pow, Real.sq_sqrt hn'.le]
        _ = K3 ^ 2 := mul_div_cancel₀ _ hn'.ne'
    nlinarith [norm_nonneg (Z' ω)]
  have hZ'b_norm_ae : ∀ᵐ ω ∂BC.μ', ‖Z'_b ω‖ ≤ K3 := by
    have hlaw : BC.μ'.map Z'_b = (μ n).map Z' := BC.hLawU
    rw [← hlaw] at hZ'_norm_ae
    exact (MeasureTheory.ae_map_iff hZ'b_m.aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)).mp hZ'_norm_ae
  have hZtb_norm_ae : ∀ᵐ ω ∂BC.μ', ‖Zt_b ω‖ ≤ K3 := by
    have hall : ∀ j : Fin K, ∀ᵐ ω ∂BC.μ',
        (∀ i : Fin n, |BC.Ut j ω i| ≤ if j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B then K3 / Real.sqrt (n : ℝ) else 0) := by
      intro j
      have hU_ae : ∀ᵐ x ∂(μs j),
          ∀ i : Fin n, |x i| ≤ if j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B then K3 / Real.sqrt (n : ℝ) else 0 := by
        have hSmeas : MeasurableSet {x : Euc n | ∀ i : Fin n, |x i| ≤
            if j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B then K3 / Real.sqrt (n : ℝ) else 0} := by
          rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun i =>
            measurableSet_le ((PiLp.continuous_apply 2 _ i).abs.measurable) measurable_const
        dsimp [μs]
        refine (MeasureTheory.ae_map_iff (hUm j).aemeasurable hSmeas).mpr ?_
        filter_upwards [hBounded n hn] with ω hω i
        dsimp [U, blockRestrict]; split_ifs
        · exact hω i
        · simp
      have hSmeas : MeasurableSet {x : Euc n | ∀ i : Fin n, |x i| ≤
          if j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B then K3 / Real.sqrt (n : ℝ) else 0} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le ((PiLp.continuous_apply 2 _ i).abs.measurable) measurable_const
      dsimp [μs, U] at hU_ae
      rw [← BC.hMarg j] at hU_ae
      exact (MeasureTheory.ae_map_iff (BC.hUt_meas j).aemeasurable hSmeas).mp hU_ae
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    have hsq : ‖Zt_b ω‖ ^ 2 ≤ K3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      have hterm : ∀ i : Fin n, (Zt_b ω i) ^ 2 ≤ (K3 / Real.sqrt (n : ℝ)) ^ 2 := by
        intro i
        have hsum_eval : (Zt_b ω) i = ∑ j : Fin K, (BC.Ut j ω) i := by simp [Zt_b]
        rw [hsum_eval]
        have habs : |∑ j : Fin K, (BC.Ut j ω) i| ≤ K3 / Real.sqrt (n : ℝ) := by
          by_cases hex : ∃ j : Fin K, j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B
          · obtain ⟨j₀, hj₀⟩ := hex
            rw [Finset.sum_eq_single j₀]
            · simpa [hj₀] using hω j₀ i
            · intro j _ hne
              have hj : ¬ (j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B) := by
                intro h
                have hne' : j.1 ≠ j₀.1 := fun he => hne (Fin.ext he)
                rcases lt_or_gt_of_ne hne' with hlt | hgt
                · have : (j.1 + 1) * (B + m) ≤ j₀.1 * (B + m) := Nat.mul_le_mul_right _ hlt; nlinarith
                · have : (j₀.1 + 1) * (B + m) ≤ j.1 * (B + m) := Nat.mul_le_mul_right _ hgt; nlinarith
              have h0 := hω j i; simp only [hj, ↓reduceIte] at h0
              exact abs_nonpos_iff.mp h0
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · rw [Finset.sum_eq_zero]
            · simp; positivity
            · intro j _
              have hj : ¬ (j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B) := fun h => hex ⟨j, h⟩
              have h0 := hω j i; simp only [hj, ↓reduceIte] at h0
              exact abs_nonpos_iff.mp h0
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ i : Fin n, (Zt_b ω i) ^ 2
          ≤ ∑ _i : Fin n, (K3 / Real.sqrt (n : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = (n : ℝ) * (K3 ^ 2 / (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              div_pow, Real.sq_sqrt hn'.le]
        _ = K3 ^ 2 := mul_div_cancel₀ _ hn'.ne'
    nlinarith [norm_nonneg (Zt_b ω)]
  have hW2_berb : HasW2SqLe ((μ n).map Z') (BC.μ'.map Zt_b) (errBerb n) := by
    let γ : Measure (Euc n × Euc n) := BC.μ'.map (fun ω => (Z'_b ω, Zt_b ω))
    have hφm : Measurable (fun ω => (Z'_b ω, Zt_b ω)) := hZ'b_m.prodMk hZtb_m
    have : IsProbabilityMeasure γ := ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
    have hfst : γ.map Prod.fst = (μ n).map Z' := by
      dsimp [γ]; rw [Measure.map_map measurable_fst hφm]; exact BC.hLawU
    have hsnd : γ.map Prod.snd = BC.μ'.map Zt_b := by
      dsimp [γ]; rw [Measure.map_map measurable_snd hφm]; rfl
    let Ebad : Set BC.Ω' := {ω | ∃ j : Fin K, BC.U' j ω ≠ BC.Ut j ω}
    have hEm : MeasurableSet Ebad := by
      have heq : Ebad = ⋃ j : Fin K, {ω | BC.U' j ω ≠ BC.Ut j ω} := by ext ω; simp [Ebad]
      rw [heq]
      exact MeasurableSet.iUnion fun j => (measurableSet_eq_fun (BC.hU'_meas j) (BC.hUt_meas j)).compl
    have hae_le : ∀ᵐ ω ∂BC.μ', ‖Z'_b ω - Zt_b ω‖ ^ 2 ≤ Ebad.indicator (fun _ => 4 * K3 ^ 2) ω := by
      filter_upwards [hZ'b_norm_ae, hZtb_norm_ae] with ω h1 h2
      by_cases hω : ω ∈ Ebad
      · rw [Set.indicator_of_mem hω]
        have htri : ‖Z'_b ω - Zt_b ω‖ ≤ 2 * K3 := by
          have := norm_sub_le (Z'_b ω) (Zt_b ω); linarith
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith
      · rw [Set.indicator_of_notMem hω]
        have heq : Z'_b ω = Zt_b ω := by
          dsimp [Z'_b, Zt_b]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_contra hne; exact hω ⟨j, hne⟩
        simp [heq]
    have hInt_ω : Integrable (fun ω => ‖Z'_b ω - Zt_b ω‖ ^ 2) BC.μ' := by
      refine Integrable.mono' ((integrable_const (4 * K3 ^ 2)).indicator hEm)
        ((hZ'b_m.sub hZtb_m).norm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hae_le] with ω hω
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hInt_γ : Integrable (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2) γ :=
      (integrable_map_measure (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
        hφm.aemeasurable).mpr hInt_ω
    have hLe : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γ) ≤ errBerb n := by
      dsimp [γ]
      rw [integral_map hφm.aemeasurable
        (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable]
      have h1 := integral_mono_ae hInt_ω ((integrable_const (4 * K3 ^ 2)).indicator hEm) hae_le
      rw [integral_indicator_const _ hEm, smul_eq_mul] at h1
      have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
      have hK_le : ((K - 1 : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
        have hK1_le : (K : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
          have hk : K * B ≤ n := (Nat.mul_le_mul_left K (Nat.le_add_right B m)).trans (Nat.div_mul_le_self n (B + m))
          rw [le_div_iff₀ hB']; exact_mod_cast hk
        exact le_trans (Nat.cast_le.mpr (Nat.sub_le K 1)) hK1_le
      have hprob : BC.μ'.real Ebad ≤ ((n : ℝ) / (B : ℝ)) * βSeq n :=
        BC.hDiffProb.trans (mul_le_mul_of_nonneg_right hK_le (hβ_nonneg n))
      dsimp [errBerb, B]
      have h2 := mul_le_mul_of_nonneg_right hprob (show (0 : ℝ) ≤ 4 * K3 ^ 2 by positivity)
      linarith
    exact ⟨γ, ⟨inferInstance, hfst, hsnd⟩, hInt_γ, hLe⟩
  -- Two triangle inequalities: HasW2SqLe (P n) (Law Zt) (εTot n)
  have : IsProbabilityMeasure ((μ n).map (Z n)) :=
    ⟨by rw [Measure.map_apply (hZm n) MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((μ n).map Z') :=
    ⟨by rw [Measure.map_apply hZ'm MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure (BC.μ'.map Zt_b) :=
    ⟨by rw [Measure.map_apply hZtb_m MeasurableSet.univ]; exact measure_univ⟩
  have herr0 : 0 ≤ errDrop n := by dsimp [errDrop]; positivity
  have hW2_mid : HasW2SqLe (P n) ((μ n).map Z') (εMid n) :=
    hasW2SqLe_triangle (hεw_w2 n hn).1 herr0 (hεw_w2 n hn).2 hW2_drop
  have hW2_Zt : HasW2SqLe (P n)
      ((Measure.pi μs).map (fun u : Fin K → Euc n => (0 : Euc n) + ∑ j : Fin K, u j)) (εTot n) := by
    rw [← hZt_law]
    have hmid0 : 0 ≤ εMid n := by dsimp [εMid]; positivity
    have hberb0 : 0 ≤ errBerb n := by dsimp [errBerb]; have := hβ_nonneg n; positivity
    exact hasW2SqLe_triangle hmid0 hberb0 hW2_mid hW2_berb
  -- Same σ² bound and rate_bound_of_w2_summands as Part (a)!
  have hFourth : ∀ j : Fin K, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs j) := by
    intro j
    refine (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable (hUm j).aemeasurable).mpr ?_
    let Ij := Finset.univ.filter (fun i : Fin n => j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B)
    have hdom : Integrable (fun ω => (B : ℝ) * ∑ i ∈ Ij, (Z n ω i) ^ 4) (μ n) :=
      (integrable_finsetSum Ij fun i _ => (hCoord4 n hn i).1).const_mul (B : ℝ)
    refine Integrable.mono' hdom ((hUm j).norm.pow_const 4).aestronglyMeasurable ?_
    filter_upwards with ω
    change ‖‖U j ω‖ ^ 4‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (U j ω)) 4)]
    exact blockRestrict_norm_fourth_le B m j.1 (Z n ω)
  have hCentered_μs : ∀ j : Fin K, (∫ x, x ∂(μs j)) = 0 := by
    intro j; dsimp [μs]
    change (∫ x : Euc n, id x ∂((μ n).map (U j))) = 0
    rw [integral_map (hUm j).aemeasurable aestronglyMeasurable_id]
    exact hCentered n j
  have hSigma_le : summandSigmaSq (0 : Euc n) μs ≤ σBound n := by
    unfold summandSigmaSq
    have hcov0 : ∑ j : Fin K, covQuad (μs j) (0 : Euc n) = 0 := by
      apply Finset.sum_eq_zero; intro j _; unfold covQuad; simp
    have hcross0 : ∑ j : Fin K, ∑ l ∈ Finset.univ.filter (fun l : Fin K => j < l),
        covCrossTrace (μs j) (μs l) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro l hl
      have hne : j.1 ≠ l.1 := ne_of_lt (Finset.mem_filter.mp hl).2
      unfold covCrossTrace; dsimp [μs]
      rw [Measure.map_prod_map (μ n) (μ n) (hUm j) (hUm l),
        integral_map ((hUm j).prodMap (hUm l)).aemeasurable
          (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable]
      have h0 : ∀ p : Ω n × Ω n, ⟪U j p.1, U l p.2⟫_ℝ ^ 2 = 0 := fun p => by
        dsimp [U]; rw [blockRestrict_inner_eq_zero B m hne]; norm_num
      simp [h0]
    rw [hcov0, hcross0, mul_zero, zero_add, mul_zero, add_zero]
    have h4_sum : ∑ j : Fin K, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j) ≤ K2 * ((B : ℝ) / (n : ℝ)) := by
      let I : Fin K → Finset (Fin n) := fun j =>
        Finset.univ.filter (fun i : Fin n => j.1 * (B + m) ≤ i.1 ∧ i.1 < j.1 * (B + m) + B)
      have hj_le : ∀ j : Fin K, (∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j)) ≤
          (B : ℝ) * ∑ i ∈ I j, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := by
        intro j; dsimp [μs]
        rw [integral_map (hUm j).aemeasurable (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable]
        have hdom : Integrable (fun ω => (B : ℝ) * ∑ i ∈ I j, (Z n ω i) ^ 4) (μ n) :=
          (integrable_finsetSum (I j) fun i _ => (hCoord4 n hn i).1).const_mul (B : ℝ)
        have hInt_U4 : Integrable (fun ω => ‖U j ω‖ ^ 4) (μ n) :=
          (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable (hUm j).aemeasurable).mp (hFourth j)
        have hle := integral_mono hInt_U4 hdom fun ω => blockRestrict_norm_fourth_le B m j.1 (Z n ω)
        rw [integral_const_mul, integral_finsetSum (I j) fun i _ => (hCoord4 n hn i).1] at hle
        exact hle
      have hpw : PairwiseDisjoint (Finset.univ : Finset (Fin K)) I := by
        intro j _ l _ hjl; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro i hj hl
        have h1 := (Finset.mem_filter.mp hj).2; have h2 := (Finset.mem_filter.mp hl).2
        have hne : j.1 ≠ l.1 := fun h => hjl (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j.1 + 1) * (B + m) ≤ l.1 * (B + m) := Nat.mul_le_mul_right _ hlt; nlinarith
        · have : (l.1 + 1) * (B + m) ≤ j.1 * (B + m) := Nat.mul_le_mul_right _ hgt; nlinarith
      calc ∑ j : Fin K, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j)
          ≤ ∑ j : Fin K, (B : ℝ) * ∑ i ∈ I j, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) :=
            Finset.sum_le_sum fun j _ => hj_le j
        _ = (B : ℝ) * ∑ j : Fin K, ∑ i ∈ I j, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := (Finset.mul_sum _ _ _).symm
        _ = (B : ℝ) * ∑ i ∈ Finset.univ.biUnion I, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := by
            rw [Finset.sum_biUnion hpw]
        _ ≤ (B : ℝ) * ∑ i : Fin n, ∫ ω, (Z n ω i) ^ 4 ∂(μ n) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => integral_nonneg fun _ => by positivity
        _ ≤ (B : ℝ) * ∑ _i : Fin n, (K2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hCoord4 n hn i).2) (Nat.cast_nonneg B)
        _ = K2 * ((B : ℝ) / (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn'.ne']
    dsimp [σBound]; linarith
  have hσ_nonneg : 0 ≤ summandSigmaSq (0 : Euc n) μs := by
    unfold summandSigmaSq
    have ha : 0 ≤ ∑ j : Fin K, covQuad (μs j) (0 : Euc n) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ ∑ j : Fin K, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    have hc : 0 ≤ ∑ j : Fin K, ∑ l ∈ Finset.univ.filter (fun l : Fin K => j < l),
        covCrossTrace (μs j) (μs l) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    linarith
  have hΔ_le : (summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3) ≤ ΔBound n := by
    have h1 := Real.rpow_le_rpow hσ_nonneg hSigma_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
    dsimp [ΔBound]; linarith
  have hrate := rate_bound_of_w2_summands hn0 hs0 hs1 (by dsimp [εTot]; positivity)
    (P n) (hUnit n hn) (0 : Euc n) μs (fun _ => B) hCentered_μs hFourth hW2_Zt
    (hCoupling n) (hΔ_le.trans hΔle)
  have hD_le1 : (((∑ _j : Fin K, B : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [div_le_one hn']
    have h1 : K * B ≤ n := (Nat.mul_le_mul_left K (Nat.le_add_right B m)).trans (Nat.div_mul_le_self n (B + m))
    simpa [Finset.sum_const, smul_eq_mul] using (show ((K * B : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast h1)
  have h1 := mul_le_of_le_one_left hIs0 hD_le1
  have hΔ0 : 0 ≤ (summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3) := by
    positivity
  have h2 : (((∑ _j : Fin K, B : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
      ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)) ≤
      (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n := by
    calc (((∑ _j : Fin K, B : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
          ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3))
        ≤ 1 * (2 * gaussianRate s + 8 * rateLipConst s) *
            ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_le1 hC0) hΔ0
      _ = (2 * gaussianRate s + 8 * rateLipConst s) *
            ((summandSigmaSq (0 : Euc n) μs) ^ ((1 : ℝ) / 3) + (12 * εTot n) ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ (2 * gaussianRate s + 8 * rateLipConst s) * ΔBound n :=
          mul_le_mul_of_nonneg_left hΔ_le hC0
  linarith

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
