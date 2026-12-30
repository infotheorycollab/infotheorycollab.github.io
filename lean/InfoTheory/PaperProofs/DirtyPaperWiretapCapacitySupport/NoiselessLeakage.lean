import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.OperationalConverse
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarKL
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashCircular
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.GaussianScaling
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! An absolute leakage bound for a single-coordinate perturbation of a
message-independent Gaussian wiretap input state. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.GaussianDhtAffineBridge
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev Vector (n : ℕ) := Fin n → ℝ

private theorem oneCoordinate_gaussian_kl {n : ℕ} (x s : Vector (n + 1))
    (hrest : ∀ i : Fin n, x i.succ = s i.succ) {B : ℝ} (hB : 0 < B) :
    klDiv (blockGaussianLaw 1 B.toNNReal x) (blockGaussianLaw 1 B.toNNReal s) =
      ENNReal.ofReal ((x 0 - s 0) ^ 2 / (2 * B)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let X (i : Fin (n + 1)) := gaussianReal (x i) B.toNNReal
  let S (i : Fin (n + 1)) := gaussianReal (s i) B.toNNReal
  have hX : blockGaussianLaw 1 B.toNNReal x = Measure.pi X := by
    simp [blockGaussianLaw, X]
  have hS : blockGaussianLaw 1 B.toNNReal s = Measure.pi S := by
    simp [blockGaussianLaw, S]
  have htail : (fun i : Fin n => X i.succ) = fun i => S i.succ := by
    funext i
    simp [X, S, hrest i]
  rw [hX, hS, ← FadingBcStochasticOrders.flash_klDiv_map_equiv _ _ e,
    show (Measure.pi X).map e = (X 0).prod (Measure.pi fun i => X i.succ) from
      (measurePreserving_piFinSuccAbove X 0).map_eq,
    show (Measure.pi S).map e = (S 0).prod (Measure.pi fun i => S i.succ) from
      (measurePreserving_piFinSuccAbove S 0).map_eq,
    htail, ← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  have hb : 0 < B.toNNReal := Real.toNNReal_pos.mpr hB
  rw [show X 0 = gaussianReal (x 0) B.toNNReal from rfl,
    show S 0 = gaussianReal (s 0) B.toNNReal from rfl,
    CascadeRateDistortion.cascade_gaussian_scalar_kl _ _ hb hb, Real.coe_toNNReal _ hB.le,
    div_self hB.ne', Real.log_one]
  congr 1
  field_simp <;> ring

private theorem gaussianBlockKernel_translate {n : ℕ} (s : Vector n) (B : ℝ) :
    gaussianBlockKernel n 1 B.toNNReal s =
      (RdpFisherWassersteinLaw.heatNoise n B).map (fun z => s + z) := by
  have hm (i : Fin n) :
      AEMeasurable (fun z : ℝ => s i + z) (gaussianReal 0 B.toNNReal) :=
    (show Measurable (fun z : ℝ => s i + z) from measurable_const.add measurable_id).aemeasurable
  rw [gaussianBlockKernel_apply, RdpFisherWassersteinLaw.heatNoise, blockGaussianLaw,
    show (fun z : Vector n => s + z) = (fun z i => s i + z i) from rfl,
    Measure.pi_map_pi hm]
  simp [gaussianReal_map_const_add]

private theorem augmentedGaussian_map {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → Vector n} (hf : Measurable f)
    (B : ℝ) :
    P ⊗ₘ (gaussianBlockKernel n 1 B.toNNReal).comap f hf =
      (P.prod (RdpFisherWassersteinLaw.heatNoise n B)).map (fun p => (p.1, f p.1 + p.2)) := by
  ext t ht
  have hmap : Measurable (fun p : Ω × Vector n => (p.1, f p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  rw [Measure.compProd_apply ht, Measure.map_apply hmap ht, Measure.prod_apply (hmap ht)]
  apply lintegral_congr
  intro a
  have hshift : Measurable (fun z : Vector n => f a + z) := measurable_const.add measurable_id
  rw [Kernel.comap_apply, gaussianBlockKernel_translate,
    Measure.map_apply hshift (measurable_prodMk_left ht)]
  rfl

/-- The actual message/output information is uniformly bounded by the largest
single-coordinate input energy divided by twice the receiver noise variance.
The reference channel adds the same noise to the unmodified state. -/
theorem noiselessModulation_eveInformation {M : Type*} [MeasurableSpace M] [StandardBorelSpace M]
    {n : ℕ} (π : Measure M) [IsProbabilityMeasure π]
    (ν : Measure (Vector (n + 1))) [IsProbabilityMeasure ν]
    {x : M × Vector (n + 1) → Vector (n + 1)} (hx : Measurable x)
    (hrest : ∀ p (i : Fin n), x p i.succ = p.2 i.succ)
    {d B : ℝ} (hB : 0 < B) (hbound : ∀ p, |x p 0 - p.2 0| ≤ d) :
    let J := ((π.prod ν).prod (RdpFisherWassersteinLaw.heatNoise (n + 1) B)).map
      (fun p => (p.1.1, x p.1 + p.2))
    blockMutualInformation J ≤ ENNReal.ofReal (d ^ 2 / (2 * B)) := by
  intro J
  let W := gaussianBlockKernel (n + 1) 1 B.toNNReal
  let P := π.prod ν
  let L := P ⊗ₘ W.comap x hx
  let R := P ⊗ₘ W.comap Prod.snd measurable_snd
  let F : (M × Vector (n + 1)) × Vector (n + 1) → M × Vector (n + 1) :=
    fun p => (p.1.1, p.2)
  have hF : Measurable F := measurable_fst.fst.prodMk measurable_snd
  have hshift : Measurable (fun p : (M × Vector (n + 1)) × Vector (n + 1) =>
      (p.1, x p.1 + p.2)) :=
    measurable_fst.prodMk ((hx.comp measurable_fst).add measurable_snd)
  have hJ : L.map F = J := by
    rw [show L = _ from augmentedGaussian_map P hx B, Measure.map_map hF hshift] <;> rfl
  have hR : R.map F = π.prod
      ((ν.prod (RdpFisherWassersteinLaw.heatNoise (n + 1) B)).map
        (fun p => p.1 + p.2)) := by
    let η := RdpFisherWassersteinLaw.heatNoise (n + 1) B
    let add : Vector (n + 1) × Vector (n + 1) → Vector (n + 1) := fun p => p.1 + p.2
    have hadd : Measurable add := measurable_fst.add measurable_snd
    have hπ : (π.map id).prod ((ν.prod η).map add) = π.prod ((ν.prod η).map add) := by
      rw [Measure.map_id]
    change R.map F = π.prod ((ν.prod η).map add)
    rw [show R = _ from augmentedGaussian_map P measurable_snd B, Measure.map_map hF (by fun_prop),
      ← hπ, Measure.map_prod_map _ _ measurable_id hadd, ← Measure.prodAssoc_prod,
      Measure.map_map (measurable_id.prodMap hadd) (MeasurableEquiv.measurable _)]
    rfl
  have hfst : J.fst = π := by
    change (((π.prod ν).prod (RdpFisherWassersteinLaw.heatNoise (n + 1) B)).map
      (fun p => (p.1.1, x p.1 + p.2))).map Prod.fst = π
    rw [Measure.map_map measurable_fst (by fun_prop)]
    change (((π.prod ν).prod (RdpFisherWassersteinLaw.heatNoise (n + 1) B)).map
      (Prod.fst ∘ Prod.fst)) = π
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  haveI : IsProbabilityMeasure J := hJ ▸
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  let O := (ν.prod (RdpFisherWassersteinLaw.heatNoise (n + 1) B)).map (fun p => p.1 + p.2)
  haveI : IsProbabilityMeasure O :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  calc
    blockMutualInformation J ≤ klDiv J (π.prod O) := by
      rw [← hfst]
      exact MimoIcConstantDof.jointMutualInformation_le_klDiv_prod J O
    _ ≤ klDiv L R := by
      rw [← hR, ← hJ]
      exact klDiv_map_le L R hF
    _ ≤ ∫⁻ _ : M × Vector (n + 1), ENNReal.ofReal (d ^ 2 / (2 * B)) ∂P := by
      change klDiv (P ⊗ₘ W.comap x hx) (P ⊗ₘ W.comap Prod.snd measurable_snd) ≤ _
      rw [klDiv_common_marginal_eq_lintegral]
      refine lintegral_mono fun p => ?_
      rw [Kernel.comap_apply, Kernel.comap_apply]
      simp only [W, gaussianBlockKernel_apply]
      rw [oneCoordinate_gaussian_kl (x p) p.2 (hrest p) hB]
      have hsq : (x p 0 - p.2 0) ^ 2 ≤ d ^ 2 := by
        nlinarith [hbound p, abs_nonneg (x p 0 - p.2 0), sq_abs (x p 0 - p.2 0)]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsq (by positivity))
    _ = _ := by simp

end

open Lean in
run_cmd do
  for decl in #[``oneCoordinate_gaussian_kl, ``gaussianBlockKernel_translate, ``augmentedGaussian_map,
      ``noiselessModulation_eveInformation] do
    let axioms ← collectAxioms decl
    let bad := axioms.filter (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound)
    unless bad.isEmpty do
      throwError "{decl} depends on disallowed axioms: {bad}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
