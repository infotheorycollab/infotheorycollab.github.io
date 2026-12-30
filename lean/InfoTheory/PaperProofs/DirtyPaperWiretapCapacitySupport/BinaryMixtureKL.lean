import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.NestedFlash
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! Relative information decomposition for adjoining a binary mixture label. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

open InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The mixture of the false and true conditional laws of a binary label. -/
noncomputable def binaryLawMix (p : ℝ) (P Q : Measure X) : Measure X :=
  ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Q

theorem binaryLawMix_probability (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (binaryLawMix p P Q) := by
  refine ⟨?_⟩
  rw [binaryLawMix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀, sub_add_cancel, ENNReal.ofReal_one]

theorem binaryLawMix_map (p : ℝ) (P Q : Measure X) {f : X → Y} (hf : Measurable f) :
    (binaryLawMix p P Q).map f = binaryLawMix p (P.map f) (Q.map f) := by
  rw [binaryLawMix, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, binaryLawMix]

private theorem binary_averaged_kl (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    let W := Kernel.ofFunOfCountable (fun b : Bool => if b then Q else P)
    ENNReal.ofReal (1 - p) * klDiv P R + ENNReal.ofReal p * klDiv Q R =
      klDiv (binaryLawMix p P Q) R + jointInformation (flashBinaryLaw p ⊗ₘ W) := by
  let W := Kernel.ofFunOfCountable (fun b : Bool => if b then Q else P)
  have hW : IsMarkovKernel W := by
    constructor
    intro b
    cases b
    · exact inferInstanceAs (IsProbabilityMeasure P)
    · exact inferInstanceAs (IsProbabilityMeasure Q)
  have hB := flashBinaryLaw_probability p hp₀ hp₁
  let J := flashBinaryLaw p ⊗ₘ W
  have hJ : J.snd = binaryLawMix p P Q := by
    rw [show J = flashBinaryLaw p ⊗ₘ W from rfl, Measure.snd_compProd]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable W), flashBinaryLaw_lintegral]
    have hfalse : W false = P := rfl
    have htrue : W true = Q := rfl
    simp [hfalse, htrue, binaryLawMix, Measure.add_apply, Measure.smul_apply]
  have hJfst : J.fst = flashBinaryLaw p := Measure.fst_compProd _ _
  have hcon := InfoTheory.PaperProofs.MimoIcConstantDof.jointMutualInformation_add_klDiv_output J R
  change jointInformation J + klDiv J.snd R = klDiv J (J.fst.prod R) at hcon
  change _ = _ + jointInformation J
  rw [← hJ, add_comm (klDiv J.snd R) (jointInformation J), hcon, hJfst, ← Measure.compProd_const,
    show J = flashBinaryLaw p ⊗ₘ W from rfl,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral, flashBinaryLaw_lintegral]
  have hfalse : W false = P := rfl
  have htrue : W true = Q := rfl
  rw [hfalse, htrue, Kernel.const_apply, Kernel.const_apply]

/-- Averaged relative entropy to a reference decomposes into the divergence
of the mixture and the information carried by the binary label. -/
theorem binary_mixture_kl_chain (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    let T := binaryLawMix p P Q
    ENNReal.ofReal (1 - p) * klDiv P R + ENNReal.ofReal p * klDiv Q R =
      klDiv T R + (ENNReal.ofReal (1 - p) * klDiv P T + ENNReal.ofReal p * klDiv Q T) := by
  let T := binaryLawMix p P Q
  have hT := binaryLawMix_probability p hp₀ hp₁ P Q
  have h := binary_averaged_kl p hp₀ hp₁ P Q T
  simp only [show binaryLawMix p P Q = T from rfl, klDiv_self, zero_add] at h
  change ENNReal.ofReal (1-p) * klDiv P R + ENNReal.ofReal p * klDiv Q R =
    klDiv T R + (ENNReal.ofReal (1-p) * klDiv P T + ENNReal.ofReal p * klDiv Q T)
  rw [h]
  exact binary_averaged_kl p hp₀ hp₁ P Q R

/-- The reference output can be replaced by the actual output marginal at
the exact cost of their relative entropy. -/
theorem klDiv_product_replace_output [StandardBorelSpace X]
    (J : Measure (X × Y)) [IsProbabilityMeasure J]
    (U : Measure X) [IsProbabilityMeasure U] (R : Measure Y) [IsProbabilityMeasure R] :
    klDiv J (U.prod R) = klDiv J (U.prod J.snd) + klDiv J.snd R := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure U
  let S := J.map Prod.swap
  have hS : S.fst = J.snd := Measure.fst_map_swap
  have h := klDiv_compProd_eq_add S.fst R S.condKernel (Kernel.const Y U)
  have hswap (V : Measure Y) [IsProbabilityMeasure V] :
      klDiv S (V.prod U) = klDiv J (U.prod V) := by
    rw [← Measure.prod_swap]
    exact flash_klDiv_map_equiv _ _ (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X)
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const, hS,
    hswap, hswap, add_comm] at h
  exact h

open Lean in
run_cmd do
  for result in #[``binaryLawMix_probability, ``binaryLawMix_map, ``binary_mixture_kl_chain,
      ``klDiv_product_replace_output] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
