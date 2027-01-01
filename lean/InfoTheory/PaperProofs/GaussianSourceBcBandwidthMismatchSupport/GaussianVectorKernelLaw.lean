import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianVectorInformationContraction
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDegradation

/-! Transport of the coordinatewise Gaussian channel to recursive vector blocks. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianDhtAffineBridge

private theorem awgnNoise_split_succ_preserving (n : ℕ) :
    MeasurePreserving (fun x : Fin (n + 1) → ℝ => (x 0, fun j : Fin n => x j.succ))
      (awgnNoise (n + 1) 1) (stdNormal.prod (awgnNoise n 1)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => stdNormal) 0

/-- The usual finite Gaussian product law is the recursive Gaussian vector
law used by the information-contraction theorem. -/
theorem toVec_awgnNoise_preserving : ∀ n : ℕ, MeasurePreserving (toVec n) (awgnNoise n 1) (vecLaw n)
  | 0 => by
    refine ⟨measurable_toVec 0, ?_⟩
    change (awgnNoise 0 1).map (fun _ => ()) = Measure.dirac ()
    rw [Measure.map_const, measure_univ, one_smul]
  | n + 1 => by
    exact ((MeasurePreserving.id stdNormal).prod (toVec_awgnNoise_preserving n)).comp
      (awgnNoise_split_succ_preserving n)

private theorem corrKernel_eq_map_stdNormal (a x : ℝ) :
    corrKernel a x = stdNormal.map (fun z => a * x + sqrt (1 - a ^ 2) * z) := by
  unfold corrKernel affineKernel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

/-- Applying independent coordinatewise Gaussian channels is equivalent to
adding an independent isotropic Gaussian vector, after encoding the vector. -/
theorem vecKernel_corr_eq_map_awgnNoise :
    ∀ (n : ℕ) (a : ℝ) (x : Fin n → ℝ),
    vecKernel (fun _ => corrKernel a) n (toVec n x) =
      (awgnNoise n 1).map (fun z => toVec n (a • x + sqrt (1 - a ^ 2) • z))
  | 0, a, x => by
    change (Kernel.id : Kernel Unit Unit) () = (awgnNoise 0 1).map (fun _ => ())
    rw [Kernel.id_apply, Measure.map_const, measure_univ, one_smul]
  | n + 1, a, x => by
    let f (z : ℝ) := a * x 0 + sqrt (1 - a ^ 2) * z
    let g (z : Fin n → ℝ) := toVec n (a • (fun i : Fin n => x i.succ) + sqrt (1 - a ^ 2) • z)
    have hf : Measurable f := by unfold f; fun_prop
    have hScale : Measurable (fun z : Fin n → ℝ => sqrt (1 - a ^ 2) • z) :=
      measurable_const_smul _
    have hg : Measurable g := (measurable_toVec n).comp (measurable_const.add hScale)
    change (corrKernel a ∥ₖ vecKernel (fun _ => corrKernel a) n)
      ((x 0, toVec n fun i => x i.succ) : ℝ × Vec n) = _
    rw [Kernel.parallelComp_apply, corrKernel_eq_map_stdNormal,
      vecKernel_corr_eq_map_awgnNoise n a (fun i => x i.succ)]
    change (stdNormal.map f).prod ((awgnNoise n 1).map g) = _
    rw [Measure.map_prod_map _ _ hf hg, ← (awgnNoise_split_succ_preserving n).map_eq,
      Measure.map_map (hf.prodMap hg) (awgnNoise_split_succ_preserving n).measurable]
    rfl

/-- The finite-vector Gaussian channel in product-space coordinates, with a
passive side observation carried through unchanged. -/
theorem pushLast_vecKernel_corr_eq_map {A : Type*} [MeasurableSpace A] {n : ℕ}
    (J : Measure (A × (Fin n → ℝ))) [IsProbabilityMeasure J] (a : ℝ) :
    pushLast (vecKernel (fun _ => corrKernel a) n) (J.map (Prod.map id (toVec n))) =
      (J.prod (awgnNoise n 1)).map
        (fun p => (p.1.1, toVec n (a • p.1.2 + sqrt (1 - a ^ 2) • p.2))) := by
  have hTo : Measurable (Prod.map (id : A → A) (toVec n)) := measurable_id.prodMap (measurable_toVec n)
  haveI : IsProbabilityMeasure (J.map (Prod.map id (toVec n))) :=
    (Measure.isProbabilityMeasure_map_iff hTo.aemeasurable).mpr inferInstance
  let g (p : (A × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    (p.1.1, toVec n (a • p.1.2 + sqrt (1 - a ^ 2) • p.2))
  have hScale (b : ℝ) : Measurable (fun z : Fin n → ℝ => b • z) := measurable_const_smul b
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_toVec n).comp
      (((hScale a).comp (measurable_snd.comp measurable_fst)).add
        ((hScale (sqrt (1 - a ^ 2))).comp measurable_snd)))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_pushLast _ _ hf, lintegral_map hf hg]
  change _ = ∫⁻ p, (f ∘ g) p ∂(J.prod (awgnNoise n 1))
  rw [lintegral_prod _ (hf.comp hg).aemeasurable]
  have hMeas : Measurable (fun p : A × Vec n => ∫⁻ y,
      f (p.1, y) ∂vecKernel (fun _ => corrKernel a) n p.2) :=
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := (vecKernel (fun _ => corrKernel a) n).comap Prod.snd measurable_snd)
  rw [lintegral_map hMeas hTo]
  refine lintegral_congr fun p => ?_
  change (∫⁻ y, f (p.1, y) ∂vecKernel (fun _ => corrKernel a) n (toVec n p.2)) = _
  have hChannel : Measurable (fun z : Fin n → ℝ =>
      toVec n (a • p.2 + sqrt (1 - a ^ 2) • z)) :=
    (measurable_toVec n).comp (measurable_const.add (hScale (sqrt (1 - a ^ 2))))
  rw [vecKernel_corr_eq_map_awgnNoise]
  have hEval : Measurable (fun y : Vec n => f (p.1, y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact lintegral_map hEval hChannel

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
