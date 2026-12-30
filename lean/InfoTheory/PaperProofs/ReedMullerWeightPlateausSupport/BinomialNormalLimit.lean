import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.NormalCutoff
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.StandardNormalCdf
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Gaussian convergence of the exact fair-binomial cutoff distribution. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

private noncomputable def fairHalf : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩

private noncomputable def fairSign : Measure ℝ :=
  bernoulliMeasure (1:ℝ) (-1) fairHalf

private instance : IsProbabilityMeasure fairSign := by unfold fairSign; infer_instance

private noncomputable def standardizedBinomialLaw (m : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(binomial m fairHalf).map (standardizedBinomialCutoff m),inferInstance⟩

private noncomputable def normalLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

private theorem half_binomial_mass {m k : ℕ} (hk : k ≤ m) :
    (m.choose k:ℝ)*(fairHalf:ℝ)^k*(1-(fairHalf:ℝ))^(m-k) = (m.choose k:ℝ)/(2:ℝ)^m := by
  rw [show (fairHalf:ℝ)=1/2 by rfl,show (1:ℝ)-1/2 = 1/2 by norm_num,
    mul_assoc,← pow_add,Nat.add_sub_of_le hk,div_pow,one_pow,← mul_div_assoc,mul_one]

private theorem charFun_fairSign (t : ℝ) :
    charFun fairSign t = Complex.exp ((t:ℂ)*Complex.I)*(1/2) +
      Complex.exp (-((t:ℂ)*Complex.I))*(1/2) := by
  rw [charFun_apply_real,fairSign,integral_bernoulliMeasure]
  simp only [fairHalf,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_sub,Complex.ofReal_neg,mul_one,mul_neg,one_mul,neg_mul]
  ring

private theorem charFun_standardizedBinomialLaw (m : ℕ) (t : ℝ) :
    charFun (standardizedBinomialLaw m : Measure ℝ) t =
      (charFun fairSign ((Real.sqrt (m:ℝ))⁻¹*t))^m := by
  let U : ℂ := ((Real.sqrt (m:ℝ))⁻¹*t:ℝ) * Complex.I
  have hMap : (standardizedBinomialLaw m : Measure ℝ) =
      (binomial m fairHalf).map (standardizedBinomialCutoff m) := rfl
  have hMeas : Measurable (standardizedBinomialCutoff m) := .of_discrete
  rw [hMap,charFun_apply_real,
    integral_map hMeas.aemeasurable (by fun_prop),integral_binomial,
    charFun_fairSign,add_pow,← Nat.range_succ_eq_Iic]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have hExp : Complex.exp U ^ k * Complex.exp (-U)^(m-k) =
      Complex.exp ((t:ℂ)*(standardizedBinomialCutoff m k:ℝ)*Complex.I) := by
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    simp only [U,standardizedBinomialCutoff,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,
      Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_sub hkm,div_eq_mul_inv]
    ring
  rw [half_binomial_mass hkm]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,mul_pow]
  change ((m.choose k:ℕ):ℂ)/(2:ℂ)^m *
      Complex.exp ((t:ℂ)*(standardizedBinomialCutoff m k:ℝ)*Complex.I) =
    (Complex.exp U ^ k * (1/2:ℂ)^k)*(Complex.exp (-U)^(m-k)*(1/2:ℂ)^(m-k))*m.choose k
  rw [mul_mul_mul_comm,hExp,← pow_add,Nat.add_sub_of_le hkm,div_pow,one_pow]
  ring

private theorem standardizedBinomialLaw_tendsto :
    Tendsto standardizedBinomialLaw atTop (𝓝 normalLaw) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
  intro t
  have hMean : ∫ x : ℝ, x ∂fairSign = 0 := by
    rw [fairSign,integral_bernoulliMeasure]
    norm_num [fairHalf,smul_eq_mul]
  have hVar : ∫ x : ℝ, x^2 ∂fairSign = 1 := by
    rw [fairSign,integral_bernoulliMeasure]
    norm_num [fairHalf,smul_eq_mul]
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := fairSign) (X := id)
    measurable_id.aemeasurable hMean hVar t
  rw [Measure.map_id] at h
  simpa only [charFun_standardizedBinomialLaw,normalLaw,ProbabilityMeasure.coe_mk,
    charFun_gaussianReal,Complex.ofReal_zero,Complex.ofReal_one,NNReal.coe_one,mul_zero,zero_mul,
    one_mul,zero_sub,neg_div] using h

private theorem standardizedBinomialLaw_cdf (m : ℕ) (a : ℝ) :
    (standardizedBinomialLaw m : Measure ℝ).real (Iic a) = standardizedBinomialCdf m a := by
  classical
  have hMap : (standardizedBinomialLaw m : Measure ℝ) =
      (binomial m fairHalf).map (standardizedBinomialCutoff m) := rfl
  have hMeas : Measurable (standardizedBinomialCutoff m) := .of_discrete
  rw [hMap,← integral_indicator_one measurableSet_Iic,
    integral_map hMeas.aemeasurable ((measurable_one.indicator measurableSet_Iic).aestronglyMeasurable),
    integral_binomial,← Nat.range_succ_eq_Iic]
  unfold standardizedBinomialCdf
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [half_binomial_mass (Nat.le_of_lt_succ (Finset.mem_range.1 hk))]
  simp only [Set.indicator_apply,mem_Iic,Pi.one_apply,smul_eq_mul]
  split_ifs <;> simp

/-- De Moivre–Laplace in the exact finite CDF convention used by the
Reed–Muller rate calculation. -/
theorem standardizedBinomialCdf_tendsto_standardNormal (a : ℝ) :
    Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (standardNormalCdf a)) := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hN : (normalLaw : Measure ℝ) (frontier (Iic a)) = 0 := by
    change (gaussianReal 0 1) (frontier (Iic a)) = 0
    rw [frontier_Iic]
    exact measure_singleton a
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    standardizedBinomialLaw_tendsto hN
  have hA := (ENNReal.continuousAt_toReal (measure_ne_top (normalLaw : Measure ℝ) (Iic a))).tendsto.comp h
  refine hA.congr' (Eventually.of_forall fun m => ?_) |>.trans ?_
  · simp only [Function.comp_apply, ← measureReal_def, standardizedBinomialLaw_cdf]
  · simp only [normalLaw, ProbabilityMeasure.coe_mk, ← measureReal_def, standardNormalCdf, cdf_eq_real]
    exact le_rfl

open Lean in
run_cmd do
  for ax in ← collectAxioms ``standardizedBinomialCdf_tendsto_standardNormal do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in binomial normal limit"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
