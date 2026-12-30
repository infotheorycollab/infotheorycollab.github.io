import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessKKT

/-!
# The weighted Poisson KKT term for a general bounded input weight
-/

open scoped BigOperators
open Filter MeasureTheory Set
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma poissonPmf_mul_quad_le_factorial {B u : ℝ} (hu : 0 ≤ u) (huB : u ≤ B)
    (y : ℕ) : poissonPmf u y * (1 + (y : ℝ)) ^ 2 ≤
      (4 * B) ^ y / (y.factorial : ℝ) := by
  have hB := hu.trans huB
  have hpow : ∀ n : ℕ, 1 + (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) n]
  have hquad : (1 + (y : ℝ)) ^ 2 ≤ (4 : ℝ) ^ y := by
    calc
      _ ≤ ((2 : ℝ) ^ y) ^ 2 := pow_le_pow_left₀ (by positivity) (hpow y) 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hpmf : poissonPmf u y ≤ B ^ y / (y.factorial : ℝ) := by
    unfold poissonPmf
    have hE : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    calc
      _ ≤ 1 * u ^ y / (y.factorial : ℝ) := by
        gcongr
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu huB _) (by positivity)
  calc
    _ ≤ (B ^ y / (y.factorial : ℝ)) * (4 : ℝ) ^ y :=
      mul_le_mul hpmf hquad (sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- A bounded weight and a quadratically bounded output function permit
interchanging the Poisson series and the integral over a finite input measure. -/
theorem weighted_poisson_hasSum_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {B M K : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hsupp : ∀ᵐ u ∂μ, u ∈ Icc 0 B)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχM : ∀ u ∈ Icc 0 B, |χ u| ≤ M)
    {g : ℕ → ℝ} (hg : ∀ y, |g y| ≤ K * (1 + (y : ℝ)) ^ 2) :
    Integrable (fun u => χ u * (∑' y, poissonPmf u y * g y)) μ ∧
    HasSum (fun y => ∫ u, χ u * (poissonPmf u y * g y) ∂μ)
      (∫ u, χ u * (∑' y, poissonPmf u y * g y) ∂μ) := by
  let f (y : ℕ) (u : ℝ) := χ u * (poissonPmf u y * g y)
  let d (y : ℕ) := (M * K) * ((4 * B) ^ y / (y.factorial : ℝ))
  have hd : Summable d := (Real.summable_pow_div_factorial (4 * B)).mul_left (M * K)
  have hd_nonneg (y : ℕ) : 0 ≤ d y := by dsimp [d]; positivity
  have hdom (u : ℝ) (hu : u ∈ Icc 0 B) (y : ℕ) : ‖f y u‖ ≤ d y := by
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_mul, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu.1 y)]
    calc
      _ ≤ M * (poissonPmf u y * (K * (1 + (y : ℝ)) ^ 2)) :=
        mul_le_mul (hχM u hu) (mul_le_mul_of_nonneg_left (hg y) (poissonPmf_nonneg hu.1 y))
          (mul_nonneg (poissonPmf_nonneg hu.1 y) (abs_nonneg _)) hM
      _ = M * K * (poissonPmf u y * (1 + (y : ℝ)) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (poissonPmf_mul_quad_le_factorial hu.1 hu.2 y)
        (mul_nonneg hM hK)
  have hmeas (y : ℕ) : Measurable (f y) :=
    hχ.mul ((measurable_poissonPmf y).mul measurable_const)
  have hpoint (u : ℝ) (hu : u ∈ Icc 0 B) : Summable (fun y => f y u) :=
    Summable.of_norm_bounded hd (hdom u hu)
  have heq (u : ℝ) : (∑' y, f y u) = χ u * (∑' y, poissonPmf u y * g y) := by
    simp only [f, tsum_mul_left]
  constructor
  · apply Integrable.of_bound (C := ∑' y, d y)
      (hχ.mul (Measurable.tsum fun y => (measurable_poissonPmf y).mul measurable_const)).aestronglyMeasurable
    filter_upwards [hsupp] with u hu
    change ‖χ u * (∑' y, poissonPmf u y * g y)‖ ≤ ∑' y, d y
    rw [← heq u]
    exact (norm_tsum_le_tsum_norm (hpoint u hu).norm).trans
      ((hpoint u hu).norm.tsum_le_tsum (hdom u hu) hd)
  · exact hasSum_integral_of_dominated_convergence (fun y (_ : ℝ) => d y)
      (fun y => (hmeas y).aestronglyMeasurable)
      (fun y => hsupp.mono fun u hu => hdom u hu y)
      (Eventually.of_forall fun _ => hd) (integrable_const _)
      (hsupp.mono fun u hu => heq u ▸ (hpoint u hu).hasSum)

/-- The weighted signed KKT series has a lower bound given by the total
rescaled mass whenever the weight multiplied by the zero-count likelihood is
at most one. -/
theorem weighted_poisson_kkt_series_lower (hρ : DigammaInfDivInput) {lam₀ A : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {M : ℝ} (hM : 0 ≤ M)
    (hχM : ∀ u ∈ Icc 0 (A + lam₀), 0 ≤ χ u ∧ χ u ≤ M)
    (hχexp : ∀ u ∈ Icc 0 (A + lam₀), χ u * Real.exp (-u) ≤ 1) :
    let weighted (μ : Measure ℝ) (y : ℕ) := ∫ u, χ u * (poissonPmf u y * opt.logRatio y) ∂μ
    let ρ := rhoBulk hρ lam₀ (A + lam₀)
    let ν := opt.rescaledInput
    Summable (fun y => weighted ρ y - weighted ν y) ∧
      -(ν univ).toReal ≤ ∑' y, (weighted ρ y - weighted ν y) := by
  intro weighted ρ ν
  have hA₀ : 0 < A := by linarith
  have hB : 0 ≤ A + lam₀ := by linarith
  have : IsFiniteMeasure ρ := rhoBulk_isFiniteMeasure hρ hlam (by linarith)
  have : IsFiniteMeasure ν := rescaledInput_isFiniteMeasure opt
  have hρband : ∀ᵐ u ∂ρ, u ∈ Icc lam₀ (A + lam₀) := by
    dsimp [ρ, rhoBulk]
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun _ hu => hu
  have hρsupp : ∀ᵐ u ∂ρ, u ∈ Icc 0 (A + lam₀) :=
    hρband.mono fun _ hu => ⟨hlam.trans hu.1, hu.2⟩
  have hνatoms {P : ℝ → Prop} (hm : MeasurableSet {u | P u})
      (h : ∀ i : Fin opt.k, P (opt.pts i + lam₀)) : ∀ᵐ u ∂ν, P u := by
    dsimp [ν, ShamaiOptimizer.rescaledInput]
    rw [ae_finsetSum_measure_iff]
    intro i _
    exact Measure.ae_smul_measure ((ae_dirac_iff hm).mpr (h i)) _
  have hνsupp : ∀ᵐ u ∂ν, u ∈ Icc 0 (A + lam₀) :=
    hνatoms measurableSet_Icc fun i =>
      ⟨add_nonneg (opt.pts_mem i).1 hlam, by linarith [(opt.pts_mem i).2]⟩
  obtain ⟨K, hK, hg⟩ := rescaledLogRatio_quad_bound hlam
  have hχabs (u : ℝ) (hu : u ∈ Icc 0 (A + lam₀)) : |χ u| ≤ M := by
    rw [abs_of_nonneg (hχM u hu).1]
    exact (hχM u hu).2
  obtain ⟨_, hsumρ⟩ := weighted_poisson_hasSum_integral
    hB hM hK.le hρsupp hχ hχabs (hg hA opt)
  obtain ⟨hintν, hsumν⟩ := weighted_poisson_hasSum_integral
    hB hM hK.le hνsupp hχ hχabs (hg hA opt)
  refine ⟨(hsumρ.sub hsumν).summable, ?_⟩
  rw [(hsumρ.sub hsumν).tsum_eq]
  have hρpos : 0 ≤ ∫ u, χ u * (∑' y, poissonPmf u y * opt.logRatio y) ∂ρ :=
    integral_nonneg_of_ae (hρband.mono fun u hu =>
      mul_nonneg (hχM u ⟨hlam.trans hu.1, hu.2⟩).1
        ((digammaDualGap_nonneg (hlam.trans hu.1)).trans ((opt.kkt_logRatio hlam hA₀).1 u hu.1 hu.2)))
  have hνpt : ∀ᵐ u ∂ν, χ u * (∑' y, poissonPmf u y * opt.logRatio y) ≤ 1 := by
    apply hνatoms
      (measurableSet_le (hχ.mul (Measurable.tsum fun y =>
        (measurable_poissonPmf y).mul measurable_const)) measurable_const)
    intro i
    have hi : opt.pts i + lam₀ ∈ Icc 0 (A + lam₀) :=
      ⟨add_nonneg (opt.pts_mem i).1 hlam, by linarith [(opt.pts_mem i).2]⟩
    change χ (opt.pts i + lam₀) * (∑' y, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y) ≤ 1
    rw [(opt.kkt_logRatio hlam hA₀).2 i]
    exact (mul_le_mul_of_nonneg_left (digammaDualGap_le_exp_neg hi.1) (hχM _ hi).1).trans
      (hχexp _ hi)
  have hνle : (∫ u, χ u * (∑' y, poissonPmf u y * opt.logRatio y) ∂ν) ≤ (ν univ).toReal := by
    simpa only [integral_const, Measure.real_def, smul_eq_mul, mul_one] using
      integral_mono_ae hintν (integrable_const (1 : ℝ)) hνpt
  linarith only [hρpos, hνle]

/-- The KKT upper bound on the conjugated inner product works for every
positive output weight and every bounded, damped input weight. -/
theorem weighted_poisson_kkt_inner_upper (hρ : DigammaInfDivInput) {lam₀ A : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {M : ℝ} (hM : 0 ≤ M)
    (hχM : ∀ u ∈ Icc 0 (A + lam₀), 0 ≤ χ u ∧ χ u ≤ M)
    (hχexp : ∀ u ∈ Icc 0 (A + lam₀), χ u * Real.exp (-u) ≤ 1)
    {η : ℕ → ℝ} (hη : ∀ y, 0 < η y) :
    let ρ := rhoBulk hρ lam₀ (A + lam₀)
    let ν := opt.rescaledInput
    let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
      ((∫ u, poissonPmf u y ∂ρ) - ∫ u, poissonPmf u y ∂ν)
    let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
      ((∫ u, χ u * poissonPmf u y ∂ρ) - ∫ u, χ u * poissonPmf u y ∂ν)
    let R := fun y => Real.sqrt (η y / centralBinomWeight y) * opt.logRatio y + c₀⁻¹ * Wm y
    Summable (fun y => Wm y ^ 2) → Summable (fun y => Wp y ^ 2) →
    Summable (fun y => R y ^ 2) →
    (∑' y, Wm y * Wp y) ≤ c₀ *
      (Real.sqrt (∑' y, R y ^ 2) * Real.sqrt (∑' y, Wp y ^ 2) + (ν univ).toReal) := by
  intro ρ ν Wm Wp R hWm hWp hR
  let weighted (μ : Measure ℝ) (y : ℕ) := ∫ u, χ u * (poissonPmf u y * opt.logRatio y) ∂μ
  have hKKT : -(ν univ).toReal ≤ ∑' y, (weighted ρ y - weighted ν y) :=
    (weighted_poisson_kkt_series_lower hρ hlam hA opt hχ hM hχM hχexp).2
  have hpoint (y : ℕ) :
      R y * Wp y - c₀⁻¹ * (Wm y * Wp y) = weighted ρ y - weighted ν y := by
    have hc : Real.sqrt (η y / centralBinomWeight y) *
          Real.sqrt (centralBinomWeight y / η y) = 1 := by
      have hw := centralBinomWeight_pos y
      rw [← Real.sqrt_mul (div_nonneg (hη y).le hw.le),
        div_mul_div_cancel₀ hw.ne', div_self (hη y).ne', Real.sqrt_one]
    have hrewrite (μ : Measure ℝ) : weighted μ y =
        opt.logRatio y * (∫ u, χ u * poissonPmf u y ∂μ) := by
      unfold weighted
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hrewrite ρ, hrewrite ν]
    calc
      _ = (Real.sqrt (η y / centralBinomWeight y) *
            Real.sqrt (centralBinomWeight y / η y)) *
          (opt.logRatio y * ((∫ u, χ u * poissonPmf u y ∂ρ) -
            ∫ u, χ u * poissonPmf u y ∂ν)) := by
          dsimp only [R, Wp]
          ring
      _ = _ := by rw [hc, one_mul]; ring
  simp_rw [← hpoint] at hKKT
  have hRW := tsum_mul_le_sqrt_mul_sqrt hR hWp
  have hWW := tsum_mul_le_sqrt_mul_sqrt hWm hWp
  rw [hRW.1.tsum_sub (hWW.1.mul_left c₀⁻¹), tsum_mul_left] at hKKT
  have h : c₀⁻¹ * (∑' y, Wm y * Wp y) ≤
      Real.sqrt (∑' y, R y ^ 2) * Real.sqrt (∑' y, Wp y ^ 2) + (ν univ).toReal := by
    linarith only [hKKT, hRW.2]
  have hc : 0 < c₀ := by unfold c₀; positivity
  have := mul_le_mul_of_nonneg_left h hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

run_cmd do
  for result in #[``weighted_poisson_hasSum_integral, ``weighted_poisson_kkt_series_lower,
      ``weighted_poisson_kkt_inner_upper] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
