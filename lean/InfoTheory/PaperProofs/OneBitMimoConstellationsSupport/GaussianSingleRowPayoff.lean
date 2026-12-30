import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityPrice
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSeparableMaxima

/-! The exact antipodal optimizer geometry when only one receive row is nonzero. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

variable {n : ℕ}

private theorem gaussianDivergence_at_zero : gaussianDivergence 0 = 0 := by
  have h := gaussianSignMean_zero
  unfold gaussianSignMean at h
  have hhalf : gaussianPlus 0 = (2 : ℝ)⁻¹ := by linarith only [h]
  simp [gaussianDivergence, hhalf, binEntropy_two_inv]

theorem twoOutputCorrelation_zero_second (a : Fin n → ℝ) (μ : ProbabilityMeasure (Fin n → ℝ)) :
    twoOutputCorrelation a 0 μ = 0 := by
  rw [twoOutputCorrelation_eq_integral]
  simp only [twoRowCorrelation_eq, rowReadout, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    gaussianSignMean_zero, mul_zero, integral_zero]

private theorem zeroSecondRow_payoff (a x : Fin n → ℝ) (b price : ℝ) :
    twoDualPayoff a 0 b price x = gaussianDivergence (rowReadout a x) - price * inputPower x := by
  have hrow : rowReadout 0 x = 0 := by simp [rowReadout]
  simp only [twoDualPayoff, twoAmplitude, twoRowCorrelation_eq, hrow, gaussianSignMean_zero,
    gaussianDivergence_at_zero, mul_zero, add_zero, sub_zero]

private theorem zeroSecondRow_positive_price {a : Fin n → ℝ} (ha : a ≠ 0)
    {P price : ℝ} (hP : 0 ≤ P) (hp₀ : 0 ≤ price)
    (hp : GaussianPowerSupergradient ![a, 0] P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hC : gaussianMimoInformation ![a, 0] μ = gaussianMimoCapacity ![a, 0] P) : 0 < price := by
  have hne : μ.toMeasure ≠ 0 := by
    intro h
    have hu : μ.toMeasure univ = 1 := measure_univ
    simp [h] at hu
  obtain ⟨x,hx⟩ := μ.toMeasure.nonempty_support hne
  have hprice := twoDualPayoff_optimal a 0 hP hp₀ hp hμ hC
  have hmax y := (hprice.1 y).trans_eq (hprice.2 x hx).symm
  let u := rowReadout a x
  let v := |u| + 1
  let y := (v / inputPower a) • a
  have hy : rowReadout a y = v := by
    unfold y
    rw [rowReadout_smul, rowReadout_self, div_mul_cancel₀ _ (inputPower_pos_of_nonzero ha).ne']
  have hsq : u ^ 2 < v ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg (by positivity : 0 ≤ v)]
    dsimp [v]
    linarith
  have hl := strictMonoOn_gaussianDivergence_sqrt (sq_nonneg u) (sq_nonneg v) hsq
  change gaussianDivergence (sqrt (u ^ 2)) < gaussianDivergence (sqrt (v ^ 2)) at hl
  rw [gaussianDivergence_at_sqrt_square, gaussianDivergence_at_sqrt_square] at hl
  refine lt_of_le_of_ne hp₀ ?_
  intro hpZ
  have h := hmax y
  simp only [zeroSecondRow_payoff, hy, ← hpZ, zero_mul, sub_zero] at h
  exact hl.not_ge h

private theorem zeroSecondRow_payoff_on_line {a : Fin n → ℝ} (ha : a ≠ 0) (u b price : ℝ) :
    twoDualPayoff a 0 b price ((u / inputPower a) • a) = scalarPayoff (price / inputPower a) u := by
  have hv := (inputPower_pos_of_nonzero ha).ne'
  rw [zeroSecondRow_payoff, rowReadout_smul, rowReadout_self, div_mul_cancel₀ _ hv,
    inputPower_smul, scalarPayoff]
  field_simp [hv]

private theorem zeroSecondRow_maximizer_projection {a : Fin n → ℝ} (ha : a ≠ 0)
    {b price : ℝ} (hp : 0 < price) {x : Fin n → ℝ}
    (hx : ∀ y, twoDualPayoff a 0 b price y ≤ twoDualPayoff a 0 b price x) :
    (rowReadout a x / inputPower a) • a = x := by
  apply twoDualMaximizer_proportional_projection ha 0 hp
  simpa only [zero_smul] using hx

private theorem zeroSecondRow_maximizer_scalar {a : Fin n → ℝ} (ha : a ≠ 0) {b price : ℝ}
    (hp : 0 < price) {x : Fin n → ℝ}
    (hx : ∀ y, twoDualPayoff a 0 b price y ≤ twoDualPayoff a 0 b price x) :
    ∀ u, scalarPayoff (price / inputPower a) u ≤ scalarPayoff (price / inputPower a) (rowReadout a x) := by
  intro u
  have h := hx ((u / inputPower a) • a)
  rw [zeroSecondRow_payoff_on_line ha] at h
  conv_rhs at h => rw [← zeroSecondRow_maximizer_projection ha hp hx]
  rwa [zeroSecondRow_payoff_on_line ha] at h

/-- For a single nonzero row, the dual support set is precisely the printed
antipodal pair, and every optimal Borel input is supported on it. -/
theorem zeroSecondRow_optimal_support {a : Fin n → ℝ} (ha : a ≠ 0) {P : ℝ} (hP : 0 < P)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hC : gaussianMimoInformation ![a, 0] μ = gaussianMimoCapacity ![a, 0] P) :
    let xstar := (sqrt P / sqrt (inputPower a)) • a
    ∃ price > 0, GaussianPowerSupergradient ![a, 0] P price ∧
      {x | ∀ y, twoDualPayoff a 0 0 price y ≤ twoDualPayoff a 0 0 price x} = {xstar, -xstar} ∧
      μ.toMeasure.support ⊆ {xstar, -xstar} := by
  let V := inputPower a
  let σ := sqrt P / sqrt V
  let xstar := σ • a
  have hV : 0 < V := inputPower_pos_of_nonzero ha
  obtain ⟨price, hp₀, hp⟩ := gaussianMimoCapacity_has_supergradient ![a, 0] hP
  have hpPos := zeroSecondRow_positive_price ha hP.le hp₀ hp hμ hC
  let F := twoDualPayoff a 0 0 price
  let S := {x | ∀ y, F y ≤ F x}
  have hKKT := twoDualPayoff_optimal a 0 hP.le hp₀ hp hμ hC
  have hsupp : μ.toMeasure.support ⊆ S := by
    intro x hx y
    have hy := (hKKT.1 y).trans_eq (hKKT.2 x hx).symm
    simpa only [F, twoOutputCorrelation_zero_second, logOdds, add_zero, sub_zero, sub_self, zero_div] using hy
  have hne : μ.toMeasure ≠ 0 := by
    intro he
    have h := (measure_univ (μ := μ.toMeasure))
    simp [he] at h
  obtain ⟨x₀,hx₀⟩ := μ.toMeasure.nonempty_support hne
  have hproj (x : Fin n → ℝ) (hx : x ∈ S) : (rowReadout a x / V) • a = x :=
    zeroSecondRow_maximizer_projection ha hpPos hx
  have hpow (x : Fin n → ℝ) (hx : x ∈ S) : inputPower x = rowReadout a x ^ 2 / V := by
    calc
      inputPower x = inputPower ((rowReadout a x / V) • a) := congrArg inputPower (hproj x hx).symm
      _ = _ := by rw [inputPower_smul]; change (rowReadout a x / V) ^ 2 * V = _; field_simp [hV.ne']
  have hsame (x : Fin n → ℝ) (hx : x ∈ S) : inputPower x = inputPower x₀ := by
    have hxG := zeroSecondRow_maximizer_scalar ha hpPos hx
    have h₀G := zeroSecondRow_maximizer_scalar ha hpPos (hsupp hx₀)
    have h := scalar_maximizers_square_eq (price / V) (rowReadout a x) (rowReadout a x₀) hxG h₀G
    rw [hpow x hx, hpow x₀ (hsupp hx₀), h]
  have hePow : (∫ x, inputPower x ∂μ.toMeasure) = P := by
    have h := (gaussianMimo_penalized_optimal ![a, 0] hP.le hp₀ hp hμ hC).1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hpPos.ne')).symm
  have hx₀P : inputPower x₀ = P := by
    have hAE : inputPower (n := n) =ᵐ[μ.toMeasure] fun _ => inputPower x₀ := by
      filter_upwards [μ.toMeasure.support_mem_ae] with x hx using hsame x (hsupp hx)
    have h := integral_congr_ae hAE
    rwa [hePow, integral_const, probReal_univ, one_smul, eq_comm] at h
  have hsub : S ⊆ ({xstar, -xstar} : Set (Fin n → ℝ)) := by
    intro x hx
    let t := rowReadout a x / V
    have hxP := (hsame x hx).trans hx₀P
    have ht : t • a = x := hproj x hx
    rw [← ht, inputPower_smul] at hxP
    have hs : σ ^ 2 = P / V := by
      dsimp [σ]
      rw [div_pow, sq_sqrt hP.le, sq_sqrt hV.le]
    have hsq : t ^ 2 = σ ^ 2 := hs.symm ▸ (eq_div_iff hV.ne').mpr hxP
    have hfac : (t - σ) * (t + σ) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by simp only [xstar, ← ht, sub_eq_zero.mp h])
    · exact Or.inr (by simp only [xstar, ← ht, eq_neg_of_add_eq_zero_left h, neg_smul, mem_singleton_iff])
  have hsymm (x : Fin n → ℝ) (hx : x ∈ S) : -x ∈ S := by
    intro y
    have h : F (-x) = F x := by
      simp only [F, zeroSecondRow_payoff, rowReadout_neg, inputPower, Pi.neg_apply, neg_sq]
      simp [gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub]
    rw [h]
    exact hx y
  have hstar : xstar ∈ S := by
    rcases hsub (hsupp hx₀) with h | h
    · exact h ▸ hsupp hx₀
    · have hs := hsymm x₀ (hsupp hx₀)
      simpa only [show x₀ = -xstar from h, neg_neg] using hs
  have hS : S = {xstar, -xstar} := by
    apply le_antisymm hsub
    rintro x (h | h)
    · exact (show x = xstar from h).symm ▸ hstar
    · exact (show x = -xstar from h).symm ▸ hsymm xstar hstar
  exact ⟨price, hpPos, hp, hS, hsupp.trans hsub⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoOutputCorrelation_zero_second, ``zeroSecondRow_optimal_support] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
