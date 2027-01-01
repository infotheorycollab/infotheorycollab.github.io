import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.OperationalRisk

/-!
# Static testing lower bounds

The two one-bit replacement inequalities bound the sum of the two classification errors.
Conditioning on every other user's bit then gives a uniform positive bound on binary count risk.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-- Group privacy along any path of ordered single-coordinate updates. -/
theorem staticDP_along_updates {m : ℕ} {K : Kernel (Fin m → Bool) ℝ} {ε δ : ℝ}
    (hK : StaticDP K ε δ) (hε : 0 < ε) (x : ℕ → Fin m → Bool)
    (hpath : ∀ j, ∃ (i : Fin m) (b : Bool), x (j + 1) = Function.update (x j) i b)
    (B : Set ℝ) (hB : MeasurableSet B) (k : ℕ) :
    (K (x k) B).toReal ≤ Real.exp ((k : ℝ) * ε) * (K (x 0) B).toReal +
      δ * ((Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i, b, hnext⟩ := hpath k
    have hstep := hK i (x k) b (x k i) B hB
    rw [← hnext, Function.update_eq_self] at hstep
    have hpos : 0 < Real.exp ε := Real.exp_pos _
    have hE' : 1 < Real.exp ε := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hε
    have hE : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr hE'.ne'
    have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * ε) = Real.exp ε * Real.exp ((k : ℝ) * ε) := by
      push_cast
      rw [add_mul, one_mul, Real.exp_add, mul_comm]
    have hgeom : (Real.exp ε * Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1) =
        Real.exp ε * ((Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) + 1 := by
      field_simp
      ring
    rw [hexp, hgeom]
    linarith only [hstep, mul_le_mul_of_nonneg_left ih hpos.le]

private lemma errMeasure_lower_loss (μ : Measure ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (q : ℝ) (hsep : ∀ y ∈ B, (1 / 4 : ℝ) ≤ (y - q) ^ 2) :
    ENNReal.ofReal (1 / 4) * μ B ≤ ∫⁻ y, ENNReal.ofReal ((y - q) ^ 2) ∂μ := by
  rw [← lintegral_indicator_const hB]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy]
    exact ENNReal.ofReal_le_ofReal (hsep y hy)
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

private lemma toReal_measure_add_compl (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : Set ℝ) (hB : MeasurableSet B) :
    (μ B).toReal + (μ Bᶜ).toReal = 1 := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_add_measure_compl hB,
    measure_univ, ENNReal.toReal_one]

private def prefixBit {n : ℕ} (b : Bool) (z : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons b z

private lemma pair_loss_lower_bound {n : ℕ} (K : Kernel (Fin (n + 1) → Bool) ℝ)
    [IsMarkovKernel K] {ε δ : ℝ} (hK : StaticDP K ε δ) (hε : 0 ≤ ε)
    (z : Fin n → Bool) :
    ENNReal.ofReal (Real.exp (-ε) * (1 - δ) / 4) ≤
      (∫⁻ y, ENNReal.ofReal ((y - ∑ i, boolToReal (prefixBit false z i)) ^ 2) ∂(K (prefixBit false z))) +
      (∫⁻ y, ENNReal.ofReal ((y - ∑ i, boolToReal (prefixBit true z i)) ^ 2) ∂(K (prefixBit true z))) := by
  let μ := K (prefixBit false z)
  let ν := K (prefixBit true z)
  let q := ∑ i, boolToReal (z i)
  let B := Set.Iio (q + 1 / 2)
  have hB : MeasurableSet B := measurableSet_Iio
  have hupdate (b : Bool) : Function.update (prefixBit false z) 0 b = prefixBit b z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prefixBit]
    · simp [prefixBit]
  have hμν := hK 0 (prefixBit false z) false true B hB
  have hνμ := hK 0 (prefixBit false z) true false Bᶜ hB.compl
  simp only [hupdate] at hμν hνμ
  change (μ B).toReal ≤ Real.exp ε * (ν B).toReal + δ at hμν
  change (ν Bᶜ).toReal ≤ Real.exp ε * (μ Bᶜ).toReal + δ at hνμ
  have hs : Real.exp (-ε) * (1 - δ) ≤ (μ Bᶜ).toReal + (ν B).toReal := by
    have h := add_le_add hμν hνμ
    have hμ := toReal_measure_add_compl μ B hB
    have hν := toReal_measure_add_compl ν B hB
    have hE := Real.one_le_exp hε
    have hra : 2 * (1 - δ) ≤ (1 + Real.exp ε) * ((μ Bᶜ).toReal + (ν B).toReal) := by
      linarith only [h, hμ, hν]
    have hrb : 1 + Real.exp ε ≤ 2 * Real.exp ε := by linarith
    have hrc := mul_le_mul_of_nonneg_right hrb
      (add_nonneg (ENNReal.toReal_nonneg : 0 ≤ (μ Bᶜ).toReal)
        (ENNReal.toReal_nonneg : 0 ≤ (ν B).toReal))
    have hpos := Real.exp_pos ε
    rw [Real.exp_neg]
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    linarith only [hra, hrc]
  have hfinite : ENNReal.ofReal (1 / 4) * (μ Bᶜ + ν B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
  have hμbound := errMeasure_lower_loss μ Bᶜ hB.compl q (by
    intro y hy
    have hy' : q + 1 / 2 ≤ y := le_of_not_gt hy
    nlinarith [sq_nonneg (y - q - 1 / 2)])
  have hνbound := errMeasure_lower_loss ν B hB (q + 1) (by
    intro y hy
    have hy' : y < q + 1 / 2 := hy
    nlinarith [sq_nonneg (y - (q + 1) + 1 / 2)])
  have hzero : (∑ i, boolToReal (prefixBit false z i)) = q := by
    simp [q, prefixBit, Fin.sum_univ_succ, boolToReal]
  have hone : (∑ i, boolToReal (prefixBit true z i)) = q + 1 := by
    simp [q, prefixBit, Fin.sum_univ_succ, boolToReal, add_comm]
  rw [hzero, hone]
  calc
    _ ≤ ENNReal.ofReal (1 / 4) * (μ Bᶜ + ν B) := by
      rw [ENNReal.ofReal_le_iff_le_toReal hfinite, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith only [hs]
    _ ≤ _ := by rw [mul_add]; exact add_le_add hμbound hνbound

/-- The one-coordinate binary testing bound, uniformly over ordinary private static kernels. -/
theorem staticRisk_binary_one_bit {n : ℕ} (mc : MarkovChain Bool)
    (hπ : ∀ b, mc.π b = 1 / 2) (K : Kernel (Fin (n + 1) → Bool) ℝ) [IsMarkovKernel K]
    {ε δ : ℝ} (hK : StaticDP K ε δ) (hε : 0 ≤ ε) (hδ : δ ≤ 1) :
    ENNReal.ofReal (Real.exp (-ε) * (1 - δ) / 8) ≤ staticRisk mc boolToReal K := by
  let w : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))
  let L (x : Fin (n + 1) → Bool) :=
    ∫⁻ y, ENNReal.ofReal ((y - ∑ i, boolToReal (x i)) ^ 2) ∂(K x)
  have hform : staticRisk mc boolToReal K = w *
      ∑ z : Fin n → Bool, (L (prefixBit false z) + L (prefixBit true z)) := by
    unfold staticRisk
    simp_rw [hπ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (∑ x, w * L x) = _
    rw [← Finset.mul_sum, Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).symm _
       (fun p => L (prefixBit p.1 p.2)) (by intro x; simp [prefixBit]),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp [add_comm]
  rw [hform]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp [Fintype.card_bool]
  calc
    _ = w * ∑ _z : Fin n → Bool, ENNReal.ofReal (Real.exp (-ε) * (1 - δ) / 4) := by
      dsimp [w]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_mul (by positivity), Finset.sum_const, Finset.card_univ, hcard]
      congr 1
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      have hp : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc
        _ = ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * (Real.exp (-ε) * (1 - δ) / 8) := by
          rw [hp, one_mul]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun z _ => pair_loss_lower_bound K hK hε z) (zero_le)

/-- A positive universal static risk bound, with the coefficient `1/8`. -/
theorem thm_approx_stat_one_bit {m : ℕ} (hm : 1 ≤ m) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (-ε) * (1 - δ) / 8 ≤ D_m_stat m ε δ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let mc := binaryChain 1 one_pos le_rfl
  unfold D_m_stat
  rw [horizonInfRisk_one_eq_staticInfRisk]
  apply (ENNReal.ofReal_le_iff_le_toReal <| staticInfRisk_binary_ne_top mc (n + 1) hε hδ0).mp
  unfold staticInfRisk
  exact le_iInf fun K => le_iInf fun hmarkov => le_iInf fun hK =>
    staticRisk_binary_one_bit mc (fun _ => rfl) K hK hε hδ1

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
