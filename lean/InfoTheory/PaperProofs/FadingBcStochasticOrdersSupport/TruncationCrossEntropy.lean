import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashMeasures
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FiniteMessageKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! An affine majorant for the information carried by the binary
truncation flag. The reference probability q can be chosen globally,
even for conditional laws whose tail probability is zero or one. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {Y : Type*} [MeasurableSpace Y]

private theorem mixture_domination (ν ρ : Measure Y)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {q : ℝ} (hq : 0 < q)
    (h : ENNReal.ofReal q • ν ≤ ρ) :
    klDiv ν ρ ≤ ENNReal.ofReal (-Real.log q) := by
  have hq₀ := (ENNReal.ofReal_pos.mpr hq).ne'
  have hdom : ν ≤ (ENNReal.ofReal q)⁻¹ • ρ := by
    refine Measure.le_iff'.mpr fun s => ?_
    rw [smul_apply,smul_eq_mul]
    have hh := Measure.le_iff'.mp h s
    rw [smul_apply,smul_eq_mul] at hh
    have hinv := mul_le_mul_right hh (ENNReal.ofReal q)⁻¹
    rwa [← mul_assoc,ENNReal.inv_mul_cancel hq₀ ENNReal.ofReal_ne_top,one_mul] at hinv
  have hu := DirtyPaperWiretapCapacity.klDiv_le_log_of_domination ν ρ
    (ENNReal.inv_ne_top.mpr hq₀) hdom
  rwa [ENNReal.toReal_inv,ENNReal.toReal_ofReal hq.le,Real.log_inv] at hu

/-- Arbitrary observed binary flag, with actual success probability p
and comparison probability q. -/
theorem fading_binary_cross_entropy {p q : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hq : 0 < q) (hq' : q < 1) (κ : Kernel Bool Y) [IsMarkovKernel κ] :
    jointInformation (flashBinaryLaw p ⊗ₘ κ) ≤
      ENNReal.ofReal (-(1-p)*Real.log (1-q)-p*Real.log q) := by
  letI := flashBinaryLaw_probability p h₀ h₁
  let Q := flashOutput q κ
  have hq₀ := sub_pos.mpr hq'
  haveI : IsProbabilityMeasure Q := by
    constructor
    simp [Q, flashOutput, ← ENNReal.ofReal_add hq₀.le hq.le]
  have hfalse := mixture_domination (κ false) Q hq₀ (by
    refine Measure.le_iff'.mpr fun s => ?_
    rw [show Q = flashOutput q κ from rfl,flashOutput,add_apply]
    exact le_self_add)
  have htrue := mixture_domination (κ true) Q hq (by
    refine Measure.le_iff'.mpr fun s => ?_
    rw [show Q = flashOutput q κ from rfl,flashOutput,add_apply]
    exact le_add_self)
  have hneg₀ := neg_nonneg.mpr (Real.log_nonpos hq₀.le (sub_le_self _ hq.le))
  have hneg₁ := neg_nonneg.mpr (Real.log_nonpos hq.le hq'.le)
  refine (MimoIcConstantDof.jointMutualInformation_le_klDiv_prod
    (flashBinaryLaw p ⊗ₘ κ) Q).trans ?_
  change klDiv _ ((flashBinaryLaw p ⊗ₘ κ).fst.prod Q) ≤ _
  rw [Measure.fst_compProd,← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral,flashBinaryLaw_lintegral,
    Kernel.const_apply, Kernel.const_apply]
  refine (add_le_add (mul_le_mul_right hfalse _) (mul_le_mul_right htrue _)).trans ?_
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h₁), ← ENNReal.ofReal_mul h₀,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr h₁) hneg₀) (mul_nonneg h₀ hneg₁)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

open Lean in
run_cmd do
  let decl := ``fading_binary_cross_entropy
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
