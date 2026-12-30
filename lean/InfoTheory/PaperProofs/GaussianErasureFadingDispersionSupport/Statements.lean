import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Operational

/-! # Two statements in the form used in the paper -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Berry--Esseen for independent, not necessarily identically distributed, summands. -/
theorem berryEsseen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (h3 : ∀ i, Integrable (fun ω => |X i ω| ^ 3) μ) {m t : Fin n → ℝ}
    (hm : ∀ i, m i = ∫ ω, X i ω ∂μ) (ht : ∀ i, ∫ ω, |X i ω - m i| ^ 3 ∂μ ≤ t i)
    {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ^ 2 = ∑ i, Var[X i; μ]) (a : ℝ) :
    |μ.real {ω | ∑ i, X i ω ≤ a} - Phi ((a - ∑ i, m i) / σ)| ≤ 30 * (∑ i, t i) / σ ^ 3 := by
  have hLp3 (i) : MemLp (X i) 3 μ := by
    rw [← integrable_norm_rpow_iff (hX i).aestronglyMeasurable (by norm_num) (by norm_num)]
    simpa using h3 i
  have hLp2 (i) : MemLp (X i) 2 μ := (hLp3 i).mono_exponent (by norm_num)
  have hint (i) : Integrable (X i) μ := (hLp2 i).integrable (by norm_num)
  let Y : Fin n → Ω → ℝ := fun i ω => (X i ω - m i) / σ
  have hYm (i) : Measurable (Y i) := ((hX i).sub_const _).div_const _
  have hY2 (i) : MemLp (Y i) 2 μ := by
    show MemLp (fun ω => (X i ω - m i) / σ) 2 μ
    simp only [div_eq_mul_inv]
    exact ((hLp2 i).sub (memLp_const (m i))).mul_const σ⁻¹
  have hYind : iIndepFun Y μ :=
    hind.comp (fun i x => (x - m i) / σ) fun i => (measurable_id.sub_const _).div_const _
  have hmean (i) : ∫ ω, Y i ω ∂μ = 0 := by
    show ∫ ω, (X i ω - m i) / σ ∂μ = 0
    rw [integral_div, integral_sub (hint i) (integrable_const _), ← hm i]
    simp
  have hvar : ∑ i, Var[Y i; μ] = 1 := by
    have h1 (i) : Var[Y i; μ] = Var[X i; μ] / σ ^ 2 := by
      have e2 : Y i = fun ω => σ⁻¹ * (X i ω - m i) := by
        ext ω; show (X i ω - m i) / σ = _; rw [div_eq_inv_mul]
      rw [e2, variance_const_mul, variance_sub_const (hX i).aestronglyMeasurable]
      field_simp
    simp_rw [h1, ← Finset.sum_div, ← hσ2]
    exact div_self (by positivity)
  have hcube (i) : ∀ ω, |Y i ω| ^ 3 = |X i ω - m i| ^ 3 / σ ^ 3 := fun ω => by
    show |(X i ω - m i) / σ| ^ 3 = _
    rw [abs_div, abs_of_pos hσ, div_pow]
  have hi3 (i) : Integrable (fun ω => |X i ω - m i| ^ 3) μ := by
    have h1 : MemLp (fun ω => X i ω - m i) 3 μ := (hLp3 i).sub (memLp_const _)
    have := h1.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have hY3 (i) : Integrable (fun ω => |Y i ω| ^ 3) μ := by
    simp_rw [hcube i]
    exact (hi3 i).div_const _
  have hBE := uniformBerryEsseen_thirdMoment hY2 hYm hYind hmean hvar hY3 ((a - ∑ i, m i) / σ)
  have hsum3 : thirdMomentSum (X := Y) μ ≤ (∑ i, t i) / σ ^ 3 := by
    rw [thirdMomentSum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [hcube i]
    rw [integral_div]
    gcongr
    exact ht i
  have hset : (cdf (μ.map fun ω => ∑ i, Y i ω)) ((a - ∑ i, m i) / σ) =
      μ.real {ω | ∑ i, X i ω ≤ a} := by
    have hms : Measurable fun ω => ∑ i, Y i ω := Finset.measurable_fun_sum _ fun i _ => hYm i
    have : IsProbabilityMeasure (μ.map fun ω => ∑ i, Y i ω) :=
      (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).2 inferInstance
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hms measurableSet_Iic, measureReal_def]
    congr 2
    ext ω
    simp only [mem_preimage, mem_Iic, Y]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, div_le_div_iff_of_pos_right hσ,
      sub_le_sub_iff_right]
    rfl
  rw [hset] at hBE
  refine hBE.trans ?_
  rw [thirdMomentBerryEsseenConstant, mul_div_assoc]
  gcongr

/-- **Uniform converse estimate.**  Two reference laws serve all words in the power ball. -/
theorem uniform_converse {μH : Measure ℝ} [IsProbabilityMeasure μH] {P : ℝ} (hP : 0 < P)
    (hH : μH {0} < 1) (hc2 : Integrable (fun h => cfun P h ^ 2) μH) (z : ℝ) :
    ∃ K γ κ0 : ℝ, 0 ≤ K ∧ 0 < γ ∧ 0 < κ0 ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
      ∃ r : Bool → ℝ × ℝ → ℝ≥0∞, (∀ k, Measurable (r k)) ∧ (∀ k, ∫⁻ o, r k o ∂useLaw μH ≤ 1) ∧
        ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 ≤ n * P →
          ∃ (k : Bool) (U : (Fin n → ℝ × ℝ) → ℝ), Measurable U ∧
            (∀ o, ∏ i, ENNReal.ofReal (lr (x i) (o i)) ≤
              ENNReal.ofReal (Real.exp (U o)) * ∏ i, r k (o i)) ∧
            ∀ c' κ, IsTrunc μH P c' κ → κ ≤ κ0 * √n → ∀ t, 0 ≤ t →
              Phi z + γ * min 1 ((1 + t) / √n) - n * μH.real {h | c' h ≠ cfun P h} ≤
                (blockLaw μH n).real {ω | U (received x ω) ≤
                  n * (∫ h, c' h ∂μH) + √(n * disp μH P c') * z + K * (1 + κ) + t} := by
  obtain ⟨A, lam, K, c, κ0, hK, hc, hκ0, N, hN2, hN⟩ := uniform_tail hP hH hc2 z
  refine ⟨K, c, κ0, hK, hc, hκ0, N, hN2, fun n hn => ?_⟩
  obtain ⟨hmass, htail⟩ := hN n hn
  refine ⟨fun k o => ENNReal.ofReal (refK μH P A lam n k o),
    fun k => (measurable_refMix _ _ _ _ _ _ _ _).ennreal_ofReal, hmass, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := htail x hx
  exact ⟨k, blockU μH P A lam k x, measurable_blockU _ _ _ _ _,
    blockU_dominates hP (hN2.trans hn) k hx, hk⟩

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
