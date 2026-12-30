import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointBorelChannel

/-! Proposition 2 over all Borel probability laws on the input interval. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-- A Borel probability law satisfying the peak and mean constraints. -/
structure PoissonBorelFeasible (A m : ℝ) (P : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure P
  support : ∀ᵐ x ∂P, x ∈ Icc 0 A
  mean : ∫ x, x ∂P ≤ m

/-- Capacity in nats, with the supremum over all Borel input laws. -/
def poissonBorelCapacity (lam A m : ℝ) : ℝ≥0∞ :=
  ⨆ (P : Measure ℝ) (_ : PoissonBorelFeasible A m P), poissonBorelInfo lam P

private lemma integrable_of_continuous_peak {A : ℝ} {P : Measure ℝ} [IsFiniteMeasure P]
    (hs : ∀ᵐ x ∂P, x ∈ Icc 0 A) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g P := by
  have hi := hg.continuousOn.integrableOn_compact (μ := P) (isCompact_Icc (a := (0 : ℝ)) (b := A))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

private lemma poissonBorelBinary_feasible {A m p : ℝ} (hA : 0 < A) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hpm : p ≤ m / A) : PoissonBorelFeasible A m (poissonBorelBinaryInput A p) := by
  refine ⟨poissonBorelBinaryInput_prob hp0 hp1, ?_, ?_⟩
  · rw [ae_iff]
    change poissonBorelBinaryInput A p (Icc 0 A)ᶜ = 0
    have h0 : (0 : ℝ) ∉ (Icc 0 A)ᶜ := by simp [hA.le]
    have hA' : A ∉ (Icc 0 A)ᶜ := by simp [hA.le]
    simp [poissonBorelBinaryInput, h0, hA']
  · have h0 : Integrable (fun x : ℝ => x) (Measure.dirac 0) := integrable_dirac (by simp)
    have h1 : Integrable (fun x : ℝ => x) (Measure.dirac A) := integrable_dirac (by simp)
    unfold poissonBorelBinaryInput
    rw [integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
      (h1.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simpa [smul_eq_mul, ENNReal.toReal_ofReal hp0] using (le_div_iff₀ hA).mp hpm

/-- The information of the Borel endpoint law is exactly the finite binary formula. -/
theorem poissonBorelInfo_binary {lam A p : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) :
    poissonBorelInfo lam (poissonBorelBinaryInput A p) = ENNReal.ofReal (binaryMI lam A p) := by
  let := poissonBorelBinaryInput_prob (A := A) hp0.le hp1.le
  let := poissonBinaryLaw_prob (lam := lam) (A := A) hp0.le hp1.le
  have h := poissonBorelInfo_add_klDiv_output lam (poissonBorelBinaryInput A p)
    (poissonBinaryLaw lam A p)
  rw [poissonBorelOutput_binary, klDiv_self, add_zero] at h
  rw [h, poissonBorelBinaryInput, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, poissonBorelKernel_apply,
    poissonBorelKernel_apply, klDiv_poissonIntensityLaw_binary hlam hA hp0 hp1 le_rfl,
    klDiv_poissonIntensityLaw_binary hlam hA hp0 hp1 hA.le, add_zero]
  have h0 : 0 ≤ poissonKL lam (twoPointQ lam A p) := tsum_nonneg fun y =>
    relativeTerm_nonneg (poissonPmf_nonneg hlam.le y) (by
      unfold twoPointQ
      exact add_pos (mul_pos (sub_pos.mpr hp1) (poissonPmf_pos hlam y))
        (mul_pos hp0 (poissonPmf_pos (by positivity) y)))
  have h1 : 0 ≤ poissonKL (lam + A) (twoPointQ lam A p) := tsum_nonneg fun y =>
    relativeTerm_nonneg (poissonPmf_nonneg (by positivity) y) (by
      unfold twoPointQ
      exact add_pos (mul_pos (sub_pos.mpr hp1) (poissonPmf_pos hlam y))
        (mul_pos hp0 (poissonPmf_pos (by positivity) y)))
  rw [binaryMI_eq_avg_KL hlam hA hp0 hp1,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp1.le) h0) (mul_nonneg hp0.le h1),
    ENNReal.ofReal_mul (sub_nonneg.mpr hp1.le), ENNReal.ofReal_mul hp0.le] <;> rfl

private lemma poissonBorel_eq_binary_of_ae_endpoints {A : ℝ} (hA : 0 < A)
    {P : Measure ℝ} [IsProbabilityMeasure P] (hs : ∀ᵐ x ∂P, x = 0 ∨ x = A) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ P = poissonBorelBinaryInput A q := by
  have ha : ∀ᵐ x ∂P, x ∈ ({0} : Set ℝ) ∪ {A} := hs.mono fun _ hx =>
    (Set.mem_union _ _ _).mpr (hx.imp Set.mem_singleton_iff.mpr Set.mem_singleton_iff.mpr)
  have hd : Disjoint ({0} : Set ℝ) {A} := Set.disjoint_singleton.mpr hA.ne
  have hcoeff : P {0} + P {A} = 1 := by
    calc
      _ = P (({0} : Set ℝ) ∪ {A}) := (measure_union hd (measurableSet_singleton A)).symm
      _ = (P.restrict (({0} : Set ℝ) ∪ {A})) univ := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      _ = 1 := by rw [Measure.restrict_eq_self_of_ae_mem ha, measure_univ]
  let q := (P {A}).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    simpa [q] using ENNReal.toReal_mono (ENNReal.one_ne_top) (prob_le_one (μ := P) (s := {A}))
  have h0 : (P {0}).toReal = 1 - q := by
    have h := congrArg ENNReal.toReal hcoeff
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
    dsimp [q]
    linarith
  refine ⟨q, hq0, hq1, ?_⟩
  calc
    P = P.restrict (({0} : Set ℝ) ∪ {A}) := (Measure.restrict_eq_self_of_ae_mem ha).symm
    _ = P {0} • Measure.dirac 0 + P {A} • Measure.dirac A := by
      rw [Measure.restrict_union hd (measurableSet_singleton A),
        Measure.restrict_singleton, Measure.restrict_singleton]
    _ = poissonBorelBinaryInput A q := by
      unfold poissonBorelBinaryInput
      rw [← h0, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [show ENNReal.ofReal q = P {A} from ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma poissonBinaryLaw_eq_weight {lam A p q : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : poissonBinaryLaw lam A q = poissonBinaryLaw lam A p) : q = p := by
  have h0 := congrArg (fun R : Measure ℕ => R.real {0}) h
  change (poissonBinaryLaw lam A q).real {0} = (poissonBinaryLaw lam A p).real {0} at h0
  rw [poissonBinaryLaw_real_singleton hlam.le hA.le hq0 hq1,
    poissonBinaryLaw_real_singleton hlam.le hA.le hp0 hp1] at h0
  have he : poissonPmf lam 0 ≠ poissonPmf (lam + A) 0 := by
    simp only [poissonPmf, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (Real.exp_lt_exp.mpr (by linarith)).ne'
  have hp : (q - p) * (poissonPmf lam 0 - poissonPmf (lam + A) 0) = 0 := by
    unfold twoPointQ at h0
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right fun h' => he (sub_eq_zero.mp h'))

/-- The pointwise secant bound integrates against any feasible Borel input law.
Equality at capacity forces support on the two endpoints and the same output law. -/
private theorem poissonBorelInfo_gap_and_unique {lam A m p : ℝ} {P : Measure ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hγ : 0 ≤ twoPointGamma lam A)
    (hkkt : poissonKL (lam + A) (twoPointQ lam A p) = poissonKL lam (twoPointQ lam A p) ∨
      (p = m / A ∧ poissonKL lam (twoPointQ lam A p) ≤ poissonKL (lam + A) (twoPointQ lam A p)))
    (hP : PoissonBorelFeasible A m P) :
    poissonBorelInfo lam P ≠ ∞ ∧
    (poissonBorelInfo lam P).toReal ≤ binaryMI lam A p -
      (twoPointGamma lam A / 2) * (∫ x, x * (A - x) ∂P) ∧
    ((poissonBorelInfo lam P).toReal = binaryMI lam A p → P = poissonBorelBinaryInput A p) := by
  let := hP.prob
  let := poissonBinaryLaw_prob (lam := lam) (A := A) hp0.le hp1.le
  let q := twoPointQ lam A p
  let D (x : ℝ) := poissonKL (lam + x) q
  let d0 := poissonKL lam q
  let δ := poissonKL (lam + A) q - d0
  let z := twoPointGamma lam A / 2
  let H (x : ℝ) := x * (A - x)
  let G (x : ℝ) := d0 + (δ / A) * x - z * H x
  have hG_eq (x : ℝ) :
      G x = d0 + (x / A) * δ - z * x * (A - x) := by
    dsimp only [G, H]; ring
  have hq (y : ℕ) : 0 < q y :=
    add_pos (mul_pos (sub_pos.mpr hp1) (poissonPmf_pos hlam y))
      (mul_pos hp0 (poissonPmf_pos (by positivity) y))
  have hDnn : 0 ≤ᵐ[P] D := hP.support.mono fun x hx =>
    tsum_nonneg fun y => relativeTerm_nonneg
      (poissonPmf_nonneg (add_nonneg hlam.le hx.1) y) (hq y)
  have hle : D ≤ᵐ[P] G := hP.support.mono fun x hx => by
    rw [hG_eq]
    exact poissonKL_twoPointQ_secant_le hlam hA hp0 hp1 hx.1 hx.2
  have hGint : Integrable G P := integrable_of_continuous_peak hP.support (by
    dsimp only [G, H]
    fun_prop)
  have hrow (x : ℝ) (hx : 0 ≤ x) :
      klDiv (poissonBorelKernel lam x) (poissonBinaryLaw lam A p) = ENNReal.ofReal (D x) :=
    klDiv_poissonIntensityLaw_binary hlam hA hp0 hp1 hx
  have hmkl : Measurable (fun x => klDiv (poissonBorelKernel lam x) (poissonBinaryLaw lam A p)) := by
    exact GaussianDhtAffineBridge.measurable_conditional_kl (poissonBorelKernel lam)
      (Kernel.const ℝ (poissonBinaryLaw lam A p))
  have hDae : AEStronglyMeasurable D P := by
    refine (ENNReal.measurable_toReal.comp hmkl).aestronglyMeasurable.congr ?_
    filter_upwards [hP.support, hDnn] with x hx hD
    change (klDiv (poissonBorelKernel lam x) (poissonBinaryLaw lam A p)).toReal = D x
    rw [hrow x hx.1, ENNReal.toReal_ofReal hD]
  have hDint : Integrable D P := hGint.mono' hDae (by
    filter_upwards [hDnn, hle] with x hDx hDG
    simpa [Real.norm_eq_abs, abs_of_nonneg hDx] using hDG)
  have hcomp := poissonBorelInfo_add_klDiv_output lam P (poissonBinaryLaw lam A p)
  rw [lintegral_congr_ae (hP.support.mono fun x hx => hrow x hx.1),
    ← ofReal_integral_eq_lintegral_ofReal hDint hDnn] at hcomp
  have hfinite := ENNReal.add_ne_top.mp (hcomp.trans_ne ENNReal.ofReal_ne_top)
  have hreal : (poissonBorelInfo lam P).toReal +
      (klDiv (poissonBorelOutput lam P) (poissonBinaryLaw lam A p)).toReal = ∫ x, D x ∂P := by
    rw [← ENNReal.toReal_add hfinite.1 hfinite.2, hcomp,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hDnn)]
  have hxint : Integrable (fun x : ℝ => x) P := integrable_of_continuous_peak hP.support continuous_id
  have hHint : Integrable H P := integrable_of_continuous_peak hP.support (by
    dsimp only [H]; fun_prop)
  have hGint_eq : ∫ x, G x ∂P = d0 + (∫ x, x ∂P) / A * δ - z * ∫ x, H x ∂P := by
    have hGsplit : (∫ x, G x ∂P) = (∫ x, d0 + (δ / A) * x ∂P) - ∫ x, z * H x ∂P :=
      integral_sub ((integrable_const d0).add (hxint.const_mul (δ / A))) (hHint.const_mul z)
    have hL : (∫ x, d0 + (δ / A) * x ∂P) = d0 + (δ / A) * ∫ x, x ∂P := by
      calc
        _ = (∫ _ : ℝ, d0 ∂P) + ∫ x, (δ / A) * x ∂P :=
          integral_add (integrable_const d0) (hxint.const_mul (δ / A))
        _ = _ := by rw [integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hGsplit, hL, integral_const_mul]
    ring
  have hslope : ((∫ x, x ∂P) / A - p) * δ ≤ 0 := by
    rcases hkkt with he | ⟨hp, hle'⟩
    · simp [δ, d0, q, he]
    · rw [hp]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (div_le_div_of_nonneg_right hP.mean hA.le))
        (sub_nonneg.mpr hle')
  have hb : binaryMI lam A p = d0 + p * δ := by
    rw [binaryMI_eq_avg_KL hlam hA hp0 hp1]
    dsimp only [d0, δ, q]
    ring
  have hG_comp : ∫ x, G x ∂P = binaryMI lam A p + ((∫ x, x ∂P) / A - p) * δ -
      z * ∫ x, H x ∂P := by
    rw [hGint_eq, hb]
    ring
  have hgap : ∫ x, D x ∂P ≤ binaryMI lam A p - z * ∫ x, H x ∂P := by
    refine (integral_mono_ae hDint hGint hle).trans ?_
    rw [hG_comp]
    linarith only [hslope]
  have hcost : 0 ≤ z * ∫ x, H x ∂P :=
    mul_nonneg (div_nonneg hγ (by norm_num)) (integral_nonneg_of_ae (hP.support.mono fun x hx =>
      mul_nonneg hx.1 (sub_nonneg.mpr hx.2)))
  have hKLnn : 0 ≤ (klDiv (poissonBorelOutput lam P) (poissonBinaryLaw lam A p)).toReal :=
    ENNReal.toReal_nonneg
  have hbound : (poissonBorelInfo lam P).toReal ≤ binaryMI lam A p - z * ∫ x, H x ∂P := by
    linarith only [hreal, hgap, hKLnn]
  refine ⟨hfinite.1, hbound, fun hopt => ?_⟩
  have hleG : ∫ x, G x ∂P ≤ binaryMI lam A p := by
    rw [hG_comp]
    linarith only [hslope, hcost]
  have hEq : ∫ x, D x ∂P = ∫ x, G x ∂P :=
    le_antisymm (integral_mono_ae hDint hGint hle) (by linarith only [hreal, hopt, hKLnn, hleG])
  have hgap_ae : (fun x => G x - D x) =ᵐ[P] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun x hx => sub_nonneg.mpr hx)
      (hGint.sub hDint)).mp
    rw [integral_sub hGint hDint, hEq, sub_self]
  have he : ∀ᵐ x ∂P, x = 0 ∨ x = A := by
    filter_upwards [hP.support, hgap_ae] with x hx hzero
    by_contra hnot
    push Not at hnot
    have hstrict : D x < G x := by
      rw [hG_eq]
      exact poissonKL_twoPointQ_secant_lt hlam hA hp0 hp1
        (lt_of_le_of_ne hx.1 (Ne.symm hnot.1)) (lt_of_le_of_ne hx.2 hnot.2)
    change G x - D x = 0 at hzero
    linarith only [hstrict, hzero]
  have hklReal : (klDiv (poissonBorelOutput lam P) (poissonBinaryLaw lam A p)).toReal = 0 := by
    linarith only [hreal, hopt, hgap, hcost, hKLnn]
  have hkzero := ((ENNReal.toReal_eq_zero_iff _).mp hklReal).resolve_right hfinite.2
  have hout := klDiv_eq_zero_iff.mp hkzero
  obtain ⟨r, hr0, hr1, hPr⟩ := poissonBorel_eq_binary_of_ae_endpoints hA he
  have hqp : poissonBinaryLaw lam A r = poissonBinaryLaw lam A p := by
    simpa only [hPr, poissonBorelOutput_binary] using hout
  rw [poissonBinaryLaw_eq_weight hlam hA hp0.le hp1.le hr0 hr1 hqp] at hPr
  exact hPr

/-- Proposition 2 for every input law satisfying the peak and mean constraints, with the
same capacity as the finite-input problem and the unique measure attaining it. -/
theorem proposition2_two_point_borel {lam A m : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (hm0 : 0 < m) (hmA : m ≤ A) (hγ : 0 ≤ twoPointGamma lam A) :
    ∃ p, 0 < p ∧ p < 1 ∧ p ≤ m / A ∧
      PoissonBorelFeasible A m (poissonBorelBinaryInput A p) ∧
      poissonBorelCapacity lam A m = ENNReal.ofReal (dtpcCapNats lam A m) ∧
      poissonBorelInfo lam (poissonBorelBinaryInput A p) = poissonBorelCapacity lam A m ∧
      ∀ P, PoissonBorelFeasible A m P →
        poissonBorelInfo lam P ≠ ∞ ∧
        (poissonBorelInfo lam P).toReal ≤ (poissonBorelCapacity lam A m).toReal -
          (twoPointGamma lam A / 2) * (∫ x, x * (A - x) ∂P) ∧
        (poissonBorelInfo lam P = poissonBorelCapacity lam A m → P = poissonBorelBinaryInput A p) := by
  obtain ⟨p, hp0, hp1, hpm, hkkt⟩ := exists_binary_kkt_maximizer hlam hA hm0 hmA
  obtain ⟨_, hcap⟩ := twoPoint_optimality_and_gap hlam hA hm0 hmA hp0 hp1 hpm hγ hkkt
  have hfeas := poissonBorelBinary_feasible hA hp0.le hp1.le hpm
  have hopt := poissonBorelInfo_binary hlam hA hp0 hp1
  have hf (P : Measure ℝ) (hP : PoissonBorelFeasible A m P) :=
    poissonBorelInfo_gap_and_unique hlam hA hp0 hp1 hγ hkkt hP
  have hcapac : poissonBorelCapacity lam A m = ENNReal.ofReal (binaryMI lam A p) := by
    apply le_antisymm
    · refine iSup₂_le fun P hP => ?_
      obtain ⟨hfinite, hgap, _⟩ := hf P hP
      have hcost : 0 ≤ (twoPointGamma lam A / 2) * ∫ x, x * (A - x) ∂P := by
        exact mul_nonneg (div_nonneg hγ (by norm_num)) (integral_nonneg_of_ae
          (hP.support.mono fun x hx => mul_nonneg hx.1 (sub_nonneg.mpr hx.2)))
      rw [← ENNReal.ofReal_toReal hfinite]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hgap, hcost])
    · rw [← hopt]
      exact le_iSup₂_of_le _ hfeas le_rfl
  have hb : 0 ≤ binaryMI lam A p := (binaryMI_pos hlam hA hp0 hp1).le
  refine ⟨p, hp0, hp1, hpm, hfeas, hcapac.trans (congrArg ENNReal.ofReal hcap.symm),
    hopt.trans hcapac.symm, fun P hP => ?_⟩
  obtain ⟨hfinite, hgap, hu⟩ := hf P hP
  rw [hcapac, ENNReal.toReal_ofReal hb]
  refine ⟨hfinite, hgap, fun h => hu ?_⟩
  rw [h, ENNReal.toReal_ofReal hb]

open Lean in
run_cmd do
  for result in #[``poissonBorelInfo_binary, ``proposition2_two_point_borel] do
    let extra := (← Lean.collectAxioms result).filter
      (fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
