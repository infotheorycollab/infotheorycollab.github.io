import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzScalarLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Defs
import Mathlib.MeasureTheory.Integral.Pi

/-! The exact Gaussian risk of the uncoded prefix. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory Real
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The linear estimate from the analog prefix has exact Gaussian MSE
N/(P+N) per source symbol at every block length. -/
theorem gaussianUncoded_risk (k : ℕ) {P N : ℝ} (hP : 0 < P) (hN : 0 < N) :
    let μ := (awgnNoise k 1).prod (awgnNoise k N)
    let Φ (p : (Fin k → ℝ) × (Fin k → ℝ)) :=
      vecNormSq (p.1 - (sqrt P / (P + N)) • (sqrt P • p.1 + p.2))
    Integrable Φ μ ∧ (∫ p, Φ p ∂μ) = (k : ℝ) * (N / (P + N)) := by
  intro μ Φ
  let ν := (gaussianReal 0 1).prod (gaussianReal 0 N.toNNReal)
  let a := N / (P + N)
  let b := -(sqrt P / (P + N))
  let d := NNReal.mk a (div_nonneg hN.le (add_pos hP hN).le)
  have hd : (d : ℝ) = a := rfl
  let f (z : ℝ × ℝ) := a * z.1 + b * z.2
  let err (p : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) := f (p.1 i, p.2 i)
  have hV : (NNReal.mk (a ^ 2) (sq_nonneg a)) + (NNReal.mk (b ^ 2) (sq_nonneg b)) * N.toNNReal = d := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, hd, Real.coe_toNNReal _ hN.le, a, b,
      neg_pow_two, div_pow, sq_sqrt hP.le]
    field_simp [(add_pos hP hN).ne']
    ring
  have hLaw : ν.map f = gaussianReal 0 d := by
    have h := cascade_gaussian_scalar_pair_linear 1 N.toNNReal a b
    rw [mul_one, hV] at h
    exact h
  have hf : Measurable f := (measurable_fst.const_mul a).add (measurable_snd.const_mul b)
  obtain ⟨hL, hR⟩ := cascade_rms_gaussian hf d hLaw
  have hRisk : (∫ z, (f z)^2 ∂ν) = a := by
    have h := congrArg (fun x : ℝ => x ^ 2) hR
    unfold cascadeRms at h
    rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _), sq_sqrt d.coe_nonneg] at h
    exact h.trans hd
  have hMP (i : Fin k) :
      MeasurePreserving (fun z : (Fin k → ℝ) × (Fin k → ℝ) => (z.1 i, z.2 i)) μ ν :=
    (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i).prod
      (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 N.toNNReal) i)
  have hI (i : Fin k) : Integrable (fun p => (err p i)^2) μ :=
    (hMP i).integrable_comp_of_integrable hL.integrable_sq
  have hEq : Φ = fun p => ∑ i, (err p i)^2 := by
    funext p
    unfold Φ vecNormSq
    refine Finset.sum_congr rfl fun i _ => congrArg (fun x : ℝ => x ^ 2) ?_
    change p.1 i - (sqrt P / (P + N)) * (sqrt P * p.1 i + p.2 i) = a * p.1 i + b * p.2 i
    dsimp only [a, b]
    field_simp [(add_pos hP hN).ne']
    nlinarith only [congrArg (fun z : ℝ => z * p.1 i) (sq_sqrt hP.le)]
  rw [hEq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ => hI i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hI i)]
  have hEi (i : Fin k) : (∫ p, (err p i)^2 ∂μ) = a := by
    let e (p : (Fin k → ℝ) × (Fin k → ℝ)) := (p.1 i, p.2 i)
    have he : MeasurePreserving e μ ν := hMP i
    have hf₂ : Measurable (fun z : ℝ × ℝ => (f z)^2) := hf.pow_const 2
    have h := integral_map (μ := μ) he.measurable.aemeasurable hf₂.aestronglyMeasurable
    rw [he.map_eq, hRisk] at h
    exact h.symm
  simp_rw [hEi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
