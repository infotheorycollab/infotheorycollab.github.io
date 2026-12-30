import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.NormalScore
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Conditional normal scores

For a joint law `J` of a history and a scalar with standard normal marginal, the conditional
normal score is independent of the history and correlates with the scalar at least as strongly as
`exp (-I)`, where `I` is the divergence from the product with `N(0,1)`. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- Inner integrals against a kernel are integrable. -/
theorem integrable_inner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [SFinite μ] {κ : Kernel X Y} [IsSFiniteKernel κ] {f : X × Y → ℝ}
    (h : Integrable f (μ ⊗ₘ κ)) : Integrable (fun a => ∫ b, f (a, b) ∂κ a) μ := by
  rw [Measure.compProd] at h
  simpa using h.integral_compProd

variable {A : Type*} [MeasurableSpace A]

/-- The mean information that the history `A` carries about the scalar, relative to `N(0,1)`. -/
def letterInfo (J : Measure (A × ℝ)) : ℝ := (klDiv J (J.fst.prod stdNormal)).toReal

/-- The conditional normal score. -/
def condScore (J : Measure (A × ℝ)) [IsFiniteMeasure J] (p : A × ℝ) : ℝ :=
  normalScore (J.condKernel p.1) p.2

variable (J : Measure (A × ℝ)) [IsProbabilityMeasure J]

theorem measurable_condScore : Measurable (condScore J) := by
  refine measurable_stdQuantile.comp ?_
  have h : (fun p : A × ℝ => cdf (J.condKernel p.1) p.2) =
      fun p => (J.condKernel p.1 {y | y ≤ p.2}).toReal := by
    ext p; rw [cdf_eq_real]; rfl
  change Measurable (fun p : A × ℝ => cdf (J.condKernel p.1) p.2)
  rw [h]
  refine Measurable.ennreal_toReal ?_
  have := Kernel.measurable_kernel_prodMk_left (κ := Kernel.prodMkRight ℝ J.condKernel)
    (t := {q : (A × ℝ) × ℝ | q.2 ≤ q.1.2})
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  simpa using this

theorem klDiv_eq_lintegral_condKernel :
    klDiv J (J.fst.prod stdNormal) = ∫⁻ a, klDiv (J.condKernel a) stdNormal ∂J.fst := by
  have h := klDiv_common_marginal_eq_lintegral J.condKernel (Kernel.const A stdNormal) J.fst
  rwa [Measure.disintegrate, Measure.compProd_const] at h

variable {J}

theorem ae_klDiv_condKernel_ne_top (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞) :
    ∀ᵐ a ∂J.fst, klDiv (J.condKernel a) stdNormal ≠ ∞ := by
  rw [klDiv_eq_lintegral_condKernel] at hkl
  have hm : Measurable fun a => klDiv (J.condKernel a) stdNormal := by
    simpa using measurable_conditional_kl J.condKernel (Kernel.const A stdNormal)
  exact (ae_lt_top hm hkl).mono fun _ h => h.ne

theorem ae_nullSingletonClass (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞) :
    ∀ᵐ a ∂J.fst, NullSingletonClass (J.condKernel a) :=
  (ae_klDiv_condKernel_ne_top hkl).mono fun _ h => noAtoms_of_ac (klDiv_ne_top_iff.mp h).1

/-- The conditional information has mean `letterInfo J`. -/
theorem integral_klDiv_condKernel (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞) :
    Integrable (fun a => (klDiv (J.condKernel a) stdNormal).toReal) J.fst ∧
      ∫ a, (klDiv (J.condKernel a) stdNormal).toReal ∂J.fst = letterInfo J := by
  have hm : Measurable fun a => klDiv (J.condKernel a) stdNormal := by
    simpa using measurable_conditional_kl J.condKernel (Kernel.const A stdNormal)
  have h := hkl
  rw [klDiv_eq_lintegral_condKernel] at h
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable h, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm h), letterInfo, klDiv_eq_lintegral_condKernel]

section StandardMarginal

variable (hX : J.snd = stdNormal)
include hX

theorem integrable_snd_sq : Integrable (fun p : A × ℝ => p.2 ^ 2) J := by
  have h := integrable_sq_stdNormal
  rw [← hX] at h
  exact h.comp_measurable measurable_snd

theorem integral_snd_sq : ∫ p, p.2 ^ 2 ∂J = 1 := by
  rw [← integral_sq_stdNormal, ← hX, Measure.snd, integral_map measurable_snd.aemeasurable
    (by fun_prop)]

/-- Second moments of the conditional laws. -/
theorem integral_condKernel_sq :
    (∀ᵐ a ∂J.fst, Integrable (fun x : ℝ => x ^ 2) (J.condKernel a)) ∧
    Integrable (fun a => ∫ x, x ^ 2 ∂J.condKernel a) J.fst ∧
    ∫ a, ∫ x, x ^ 2 ∂J.condKernel a ∂J.fst = 1 := by
  have h := integrable_snd_sq hX
  have h2 := h
  rw [← J.disintegrate J.condKernel] at h2
  have h3 := (Measure.integrable_compProd_iff (by fun_prop)).mp h2
  refine ⟨h3.1, integrable_inner h2, ?_⟩
  rw [← Measure.integral_compProd h2, Measure.disintegrate, integral_snd_sq hX]

variable (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞)
include hkl

omit hX in
/-- The conditional score is standard normal and independent of the history. -/
theorem map_condScore : J.map (fun p => (p.1, condScore J p)) = J.fst.prod stdNormal := by
  have hm : Measurable fun p : A × ℝ => (p.1, condScore J p) :=
    measurable_fst.prodMk (measurable_condScore J)
  have hp : IsProbabilityMeasure (J.map fun p => (p.1, condScore J p)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have hdis := congrArg (fun ρ : Measure (A × ℝ) =>
    ρ ((fun p => (p.1, condScore J p)) ⁻¹' s ×ˢ t)) (J.disintegrate J.condKernel)
  rw [Measure.map_apply hm (hs.prod ht), ← hdis, Measure.compProd_apply (hm (hs.prod ht))]
  have h (a : A) (ha : NullSingletonClass (J.condKernel a)) :
      J.condKernel a (Prod.mk a ⁻¹' ((fun p => (p.1, condScore J p)) ⁻¹' s ×ˢ t)) =
        s.indicator (fun _ => stdNormal t) a := by
    by_cases has : a ∈ s
    · rw [indicator_of_mem has, ← map_normalScore (J.condKernel a),
        Measure.map_apply (measurable_normalScore _) ht]
      congr 1
      ext x; simp [has, condScore]
    · rw [indicator_of_notMem has]
      have he : Prod.mk a ⁻¹' ((fun p => (p.1, condScore J p)) ⁻¹' s ×ˢ t) = ∅ := by
        ext x; simp [has]
      rw [he, measure_empty]
  rw [lintegral_congr_ae ((ae_nullSingletonClass hkl).mono h), lintegral_indicator hs,
    setLIntegral_const, mul_comm]

omit hX in
theorem condScore_sq : Integrable (fun p => condScore J p ^ 2) J ∧
    ∫ p, condScore J p ^ 2 ∂J = 1 := by
  have hs : J.map (condScore J) = stdNormal := by
    have h := congrArg Measure.snd (map_condScore hkl)
    rw [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd
      (measurable_fst.prodMk (measurable_condScore J))] at h
    exact h
  constructor
  · have h := integrable_sq_stdNormal
    rw [← hs] at h
    exact h.comp_measurable (measurable_condScore J)
  · rw [← integral_sq_stdNormal, ← hs,
      integral_map (measurable_condScore J).aemeasurable (by fun_prop)]

theorem integrable_mul_condScore : Integrable (fun p => p.2 * condScore J p) J := by
  have hm := measurable_condScore J
  refine ((integrable_snd_sq hX).add (condScore_sq hkl).1).mono' (by fun_prop)
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|p.2| - |condScore J p|), sq_abs p.2, sq_abs (condScore J p),
    abs_nonneg p.2, abs_nonneg (condScore J p)]

/-- **Conditional monotone coupling inequality.** -/
theorem exp_neg_letterInfo_le : exp (-letterInfo J) ≤ ∫ p, p.2 * condScore J p ∂J := by
  let δ := letterInfo J
  obtain ⟨hs1, hs2, hs3⟩ := integral_condKernel_sq hX
  obtain ⟨hd1, hd2⟩ := integral_klDiv_condKernel hkl
  have hI := integrable_mul_condScore hX hkl
  have hI' : Integrable (fun p => p.2 * condScore J p) (J.fst ⊗ₘ J.condKernel) := by
    rw [J.disintegrate]; exact hI
  have hval : ∫ p, p.2 * condScore J p ∂J =
      ∫ a, ∫ x, x * normalScore (J.condKernel a) x ∂J.condKernel a ∂J.fst := by
    have h := Measure.integral_compProd hI'
    rw [Measure.disintegrate] at h
    exact h
  rw [hval]
  let e : A → ℝ := fun a =>
    exp (-δ) * (1 + ((∫ x, x ^ 2 ∂J.condKernel a) / 2 - 1 / 2 -
      (klDiv (J.condKernel a) stdNormal).toReal + δ))
  have he : Integrable e J.fst :=
    ((integrable_const _).add ((((hs2.div_const 2).sub (integrable_const _)).sub hd1).add
      (integrable_const _))).const_mul _
  have hev : ∫ a, e a ∂J.fst = exp (-δ) := by
    have h1 : ∫ a, (1 + ((∫ x, x ^ 2 ∂J.condKernel a) / 2 - 1 / 2 -
        (klDiv (J.condKernel a) stdNormal).toReal + δ)) ∂J.fst = 1 := by
      have e1 := integral_add (μ := J.fst) (integrable_const (1 : ℝ))
        ((((hs2.div_const 2).sub (integrable_const (1/2))).sub hd1).add (integrable_const δ))
      have e2 := integral_add ((((hs2.div_const 2).sub (integrable_const (1/2))).sub hd1))
        (integrable_const (μ := J.fst) δ)
      have e3 := integral_sub ((hs2.div_const 2).sub (integrable_const (1/2 : ℝ))) hd1
      have e4 := integral_sub (hs2.div_const 2) (integrable_const (μ := J.fst) (1/2 : ℝ))
      simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4
      rw [e1, e2, e3, e4, integral_div, hs3, hd2]
      simp [δ]
    rw [integral_const_mul, h1, mul_one]
  rw [← hev]
  refine integral_mono_ae he (integrable_inner hI') ?_
  filter_upwards [hs1, ae_klDiv_condKernel_ne_top hkl, ae_nullSingletonClass hkl] with a h1 h2 h3
  refine le_trans ?_ (exp_le_integral_mul_normalScore (J.condKernel a) h1 h2)
  have h := add_one_le_exp ((∫ x, x ^ 2 ∂J.condKernel a) / 2 - 1 / 2 -
      (klDiv (J.condKernel a) stdNormal).toReal + δ)
  calc e a ≤ exp (-δ) * exp ((∫ x, x ^ 2 ∂J.condKernel a) / 2 - 1 / 2 -
      (klDiv (J.condKernel a) stdNormal).toReal + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end StandardMarginal

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
