import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalPosterior
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProductObservation
import Mathlib.Topology.Homeomorph.Lemmas

/-! The diagonal likelihood experiment as a product of the two auxiliary channels. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private def appendObservationEquiv (k n : ℕ) :
    ((Fin k → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (k + n) → ℝ) :=
  (Fin.appendHomeomorph (X := ℝ) k n).toMeasurableEquiv

private def diagonalSourceDrift {k n : ℕ} (t : ℝ) (u : Fin (k + n) → ℝ) : Fin k → ℝ :=
  fun i => sqrt t * u (Fin.castAdd n i)

private def diagonalChannelDrift {k n : ℕ} (s : ℝ) (u : Fin (k + n) → ℝ) : Fin n → ℝ :=
  fun i => sqrt s * u (Fin.natAdd k i)

private theorem diagonalSourceDrift_measurable {k n : ℕ} (t : ℝ) :
    Measurable (diagonalSourceDrift (k := k) (n := n) t) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (Fin.castAdd n i)).const_mul _

private theorem diagonalChannelDrift_measurable {k n : ℕ} (s : ℝ) :
    Measurable (diagonalChannelDrift (k := k) (n := n) s) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (Fin.natAdd k i)).const_mul _

/-- With blockwise gains, the diagonal observation is the concatenation of
independent source and channel observations given the same latent vector. -/
theorem gaussianDiagonalObservation_eq_packedProduct {k n : ℕ}
    (μ : Measure (Fin (k + n) → ℝ)) [IsProbabilityMeasure μ] (t s : ℝ) :
    let K := gaussianShiftKernel (diagonalSourceDrift t) (diagonalSourceDrift_measurable t) 1
    let L := gaussianShiftKernel (diagonalChannelDrift s) (diagonalChannelDrift_measurable s) 1
    let e := (MeasurableEquiv.refl (Fin (k + n) → ℝ)).prodCongr (appendObservationEquiv k n)
    gaussianObservationJoint μ (diagonalGaussianDrift (diagSnrVec k n t s)) 1 =
      (μ ⊗ₘ (K ×ₖ L)).map e := by
  intro K L e
  let A := Fin (k + n) → ℝ
  let B := (Fin k → ℝ) × (Fin n → ℝ)
  let u : A → Fin k → ℝ := diagonalSourceDrift t
  let v : A → Fin n → ℝ := diagonalChannelDrift s
  let F (p : A × B) := (p.1, (u p.1 + p.2.1, v p.1 + p.2.2))
  let G (p : A × A) := (p.1, diagonalGaussianDrift (diagSnrVec k n t s) p.1 + p.2)
  have hF : Measurable F := measurable_fst.prodMk
    ((((diagonalSourceDrift_measurable t).comp measurable_fst).add
        (measurable_fst.comp measurable_snd)).prodMk
      (((diagonalChannelDrift_measurable s).comp measurable_fst).add
        (measurable_snd.comp measurable_snd)))
  have hG : Measurable G := measurable_fst.prodMk
    (((diagonalGaussianDrift_measurable _).comp measurable_fst).add measurable_snd)
  have hNoise : MeasurePreserving (fun p : A × B => (p.1, Fin.append p.2.1 p.2.2))
      (μ.prod ((awgnNoise k 1).prod (awgnNoise n 1))) (μ.prod (awgnNoise (k + n) 1)) :=
    (MeasurePreserving.id μ).prod (awgnNoise_append_preserving k n 1)
  have hProduct : μ ⊗ₘ (K ×ₖ L) =
      (μ.prod ((awgnNoise k 1).prod (awgnNoise n 1))).map F :=
    gaussianShiftKernel_prod_compProd_eq_map μ (diagonalSourceDrift_measurable t)
      (diagonalChannelDrift_measurable s) 1 1
  change (μ.prod (awgnNoise (k + n) 1)).map G = _
  rw [hProduct, Measure.map_map e.measurable hF, ← hNoise.map_eq,
    Measure.map_map hG hNoise.measurable]
  congr 1
  funext p
  apply Prod.ext
  · rfl
  · funext i
    refine Fin.addCases (m := k) (n := n) ?_ ?_ i
    · intro j
      change sqrt (diagSnrVec k n t s (Fin.castAdd n j)) * p.1 (Fin.castAdd n j) +
        Fin.append p.2.1 p.2.2 (Fin.castAdd n j) =
        Fin.append (u p.1 + p.2.1) (v p.1 + p.2.2) (Fin.castAdd n j)
      rw [Fin.append_left, Fin.append_left, diagSnrVec_left]
      rfl
    · intro j
      change sqrt (diagSnrVec k n t s (Fin.natAdd k j)) * p.1 (Fin.natAdd k j) +
        Fin.append p.2.1 p.2.2 (Fin.natAdd k j) =
        Fin.append (u p.1 + p.2.1) (v p.1 + p.2.2) (Fin.natAdd k j)
      rw [Fin.append_right, Fin.append_right, diagSnrVec_right]
      rfl

/-- The joint information agrees before and after packing the two output blocks. -/
theorem gaussianDiagonalObservation_information_eq_product {k n : ℕ}
    (μ : Measure (Fin (k + n) → ℝ)) [IsProbabilityMeasure μ] (t s : ℝ) :
    let K := gaussianShiftKernel (diagonalSourceDrift t) (diagonalSourceDrift_measurable t) 1
    let L := gaussianShiftKernel (diagonalChannelDrift s) (diagonalChannelDrift_measurable s) 1
    let J := gaussianObservationJoint μ (diagonalGaussianDrift (diagSnrVec k n t s)) 1
    let Jp := μ ⊗ₘ (K ×ₖ L)
    klDiv J (μ.prod J.snd) = klDiv Jp (μ.prod Jp.snd) := by
  intro K L J Jp
  let e := appendObservationEquiv k n
  let E := (MeasurableEquiv.refl (Fin (k + n) → ℝ)).prodCongr e
  have hJ : J = Jp.map E := gaussianDiagonalObservation_eq_packedProduct μ t s
  have hMarg : J.snd = Jp.snd.map e := by
    rw [hJ]
    change (Jp.map E).map Prod.snd = (Jp.map Prod.snd).map e
    rw [Measure.map_map measurable_snd E.measurable, Measure.map_map e.measurable measurable_snd]
    rfl
  have hRef : (μ.prod Jp.snd).map E = μ.prod J.snd := by
    change (μ.prod Jp.snd).map (Prod.map id e) = _
    rw [hMarg, ← Measure.map_prod_map μ Jp.snd measurable_id e.measurable, Measure.map_id]
  rw [← hRef, hJ]
  exact GaussianDhtAffineBridge.klDiv_map_measurableEquiv Jp (μ.prod Jp.snd) E

private theorem diagonalChannelKernel_zero {k n : ℕ} :
    gaussianShiftKernel (diagonalChannelDrift (k := k) (n := n) 0)
      (diagonalChannelDrift_measurable 0) 1 = Kernel.const _ (awgnNoise n 1) := by
  ext u : 1
  rw [gaussianShiftKernel_apply, Kernel.const_apply]
  have hZero : diagonalChannelDrift (k := k) (n := n) 0 u = 0 := by
    funext i
    simp [diagonalChannelDrift]
  simp [hZero]

/-- The full two-SNR information plus the information between the two
outputs equals the information at zero channel SNR plus the information
of the latent vector through the channel observation alone. -/
theorem gaussianDiagonalObservation_information_add_output {k n : ℕ}
    (μ : Measure (Fin (k + n) → ℝ)) [IsProbabilityMeasure μ] (t s : ℝ) :
    let K := gaussianShiftKernel (diagonalSourceDrift t) (diagonalSourceDrift_measurable t) 1
    let L := gaussianShiftKernel (diagonalChannelDrift s) (diagonalChannelDrift_measurable s) 1
    let A := gaussianObservationJoint μ (diagonalGaussianDrift (diagSnrVec k n t s)) 1
    let A₀ := gaussianObservationJoint μ (diagonalGaussianDrift (diagSnrVec k n t 0)) 1
    let J := μ ⊗ₘ (K ×ₖ L)
    let J₂ := μ ⊗ₘ L
    klDiv A (μ.prod A.snd) + klDiv J.snd (J.snd.fst.prod J.snd.snd) =
      klDiv A₀ (μ.prod A₀.snd) + klDiv J₂ (μ.prod J₂.snd) := by
  intro K L A A₀ J J₂
  let J₁ := μ ⊗ₘ K
  have hK : J.snd.fst = J₁.snd := by
    change ((μ ⊗ₘ (K ×ₖ L)).snd).fst = (μ ⊗ₘ K).snd
    rw [Measure.snd_compProd, Measure.snd_compProd, Measure.fst, Measure.map_comp μ _ measurable_fst,
      ← Kernel.fst_eq, Kernel.fst_prod]
  have hL : J.snd.snd = J₂.snd := by
    change ((μ ⊗ₘ (K ×ₖ L)).snd).snd = (μ ⊗ₘ L).snd
    rw [Measure.snd_compProd, Measure.snd_compProd, Measure.snd, Measure.map_comp μ _ measurable_snd,
      ← Kernel.snd_eq, Kernel.snd_prod]
  have hPack : klDiv A (μ.prod A.snd) = klDiv J (μ.prod J.snd) :=
    gaussianDiagonalObservation_information_eq_product μ t s
  have hZero : klDiv A₀ (μ.prod A₀.snd) = klDiv J₁ (μ.prod J₁.snd) := by
    have h := gaussianDiagonalObservation_information_eq_product μ t 0
    dsimp only at h
    rw [diagonalChannelKernel_zero] at h
    exact h.trans (jointInformation_with_independentOutput μ K (awgnNoise n 1))
  rw [hPack, hZero, hK, hL]
  exact conditionallyIndependentObservations_information_add μ K L

/-- On the original augmented sample, the auxiliary pair has the product
channel law conditional on the packed latent source and strong output. -/
theorem dualSnrPackedObservation_eq_productChannel {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    let ν := code.prob.map (dualSnrDiagonalInput code)
    let K := gaussianShiftKernel (diagonalSourceDrift t) (diagonalSourceDrift_measurable t) 1
    let L := gaussianShiftKernel (diagonalChannelDrift s) (diagonalChannelDrift_measurable s) 1
    (dualSnrMeasure code).map (fun ω =>
      (dualSnrDiagonalInput code ω.1, dualSnrObservation (code := code) t s ω)) = ν ⊗ₘ (K ×ₖ L) := by
  intro ν K L
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let A := Fin (k + n) → ℝ
  let B := (Fin k → ℝ) × (Fin n → ℝ)
  let U := dualSnrDiagonalInput code
  let W := (awgnNoise k 1).prod (awgnNoise n 1)
  let F (p : A × B) := (p.1, (diagonalSourceDrift t p.1 + p.2.1,
    diagonalChannelDrift s p.1 + p.2.2))
  have hU : Measurable U := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hProd : MeasurePreserving (fun p : DualSnrSample code => (U p.1, p.2))
      (dualSnrMeasure code) (ν.prod W) :=
    (show MeasurePreserving U code.prob ν from ⟨hU, rfl⟩).prod (MeasurePreserving.id W)
  have hF : Measurable F := measurable_fst.prodMk
    ((((diagonalSourceDrift_measurable t).comp measurable_fst).add
        (measurable_fst.comp measurable_snd)).prodMk
      (((diagonalChannelDrift_measurable s).comp measurable_fst).add
        (measurable_snd.comp measurable_snd)))
  have hLaw : ν ⊗ₘ (K ×ₖ L) = (ν.prod W).map F :=
    gaussianShiftKernel_prod_compProd_eq_map ν (diagonalSourceDrift_measurable t)
      (diagonalChannelDrift_measurable s) 1 1
  rw [hLaw, ← hProd.map_eq, Measure.map_map hF hProd.measurable]
  congr 1
  funext p
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> funext i <;>
      simp [F, U, diagonalSourceDrift, diagonalChannelDrift, dualSnrDiagonalInput,
        dualSnrObservation, dualSnrStrongOutput]

/-- The full two-SNR information splits into an increment through the
actual strong-output channel and a correction for the actual side observation. -/
theorem dualSnrDiagonalInformation_add_observationInformation {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    let ν := code.prob.map (dualSnrDiagonalInput code)
    let A := gaussianObservationJoint ν (diagonalGaussianDrift (diagSnrVec k n t s)) 1
    let A₀ := gaussianObservationJoint ν (diagonalGaussianDrift (diagSnrVec k n t 0)) 1
    let J := (dualSnrMeasure code).map (dualSnrObservation (code := code) t s)
    let J₂ := (dualSnrMeasure code).map (fun ω =>
      (dualSnrStrongOutput (code := code) ω, (dualSnrObservation (code := code) 0 s ω).2))
    klDiv A (ν.prod A.snd) + klDiv J (J.fst.prod J.snd) =
      klDiv A₀ (ν.prod A₀.snd) + klDiv J₂ (J₂.fst.prod J₂.snd) := by
  intro ν A A₀ J J₂
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let U := dualSnrDiagonalInput code
  let g (u : Fin (k + n) → ℝ) : Fin n → ℝ := fun i => u (Fin.natAdd k i)
  let G := dualSnrStrongOutput (code := code)
  let K : Kernel (Fin (k + n) → ℝ) (Fin k → ℝ) :=
    gaussianShiftKernel (diagonalSourceDrift (k := k) (n := n) t) (diagonalSourceDrift_measurable t) 1
  let L : Kernel (Fin (k + n) → ℝ) (Fin n → ℝ) :=
    gaussianShiftKernel (diagonalChannelDrift (k := k) (n := n) s) (diagonalChannelDrift_measurable s) 1
  let R := gaussianShiftKernel (fun y : Fin n → ℝ => sqrt s • y) (measurable_const_smul _) 1
  have hU := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.natAdd k i)
  have hG : G = g ∘ U ∘ Prod.fst := by
    funext ω i
    simp [G, g, U, dualSnrDiagonalInput, dualSnrStrongOutput]
  have hW : (ν ⊗ₘ (K ×ₖ L)).snd = J := calc
    _ = ((dualSnrMeasure code).map (fun ω => (U ω.1, dualSnrObservation (code := code) t s ω))).snd :=
      congrArg Measure.snd (dualSnrPackedObservation_eq_productChannel code t s).symm
    _ = _ := Measure.snd_map_prodMk (hU.comp measurable_fst) (dualSnrObservation_measurable code t s)
  have hL : L = R.comap g hg := by
    ext u : 1
    rw [Kernel.comap_apply]
    change gaussianShiftKernel (diagonalChannelDrift s) (diagonalChannelDrift_measurable s) 1 u =
      gaussianShiftKernel (fun y : Fin n → ℝ => sqrt s • y) (measurable_const_smul _) 1 (g u)
    rw [gaussianShiftKernel_apply, gaussianShiftKernel_apply]
    rfl
  have hJ₂ : ν.map g ⊗ₘ R = J₂ := by
    haveI : IsProbabilityMeasure (ν.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have hN : MeasurePreserving (Prod.snd : ((Fin k → ℝ) × (Fin n → ℝ)) → _)
        ((awgnNoise k 1).prod (awgnNoise n 1)) (awgnNoise n 1) := measurePreserving_snd
    have hMP := (show MeasurePreserving (g ∘ U) code.prob (ν.map g) from
      ⟨hg.comp hU, (Measure.map_map hg hU).symm⟩).prod hN
    have hRead : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (p.1, sqrt s • p.1 + p.2)) :=
      measurable_fst.prodMk (((measurable_const_smul (sqrt s)).comp measurable_fst).add measurable_snd)
    rw [show ν.map g ⊗ₘ R = gaussianObservationJoint (ν.map g) (fun y => sqrt s • y) 1 from
      gaussianShiftKernel_compProd_eq_gaussianObservation _ (measurable_const_smul _) 1]
    unfold gaussianObservationJoint
    rw [← hMP.map_eq, Measure.map_map hRead hMP.measurable]
    change (dualSnrMeasure code).map (fun ω => _) = _
    congr 1
    funext ω
    apply Prod.ext
    · exact (congrFun hG ω).symm
    · change sqrt s • (g (U ω.1)) + ω.2.2 = sqrt s • G ω + ω.2.2
      rw [congrFun hG ω]
      rfl
  have hInfo : klDiv (ν ⊗ₘ L) (ν.prod (ν ⊗ₘ L).snd) = klDiv J₂ (J₂.fst.prod J₂.snd) := calc
    _ = klDiv (ν ⊗ₘ L) ((ν ⊗ₘ L).fst.prod (ν ⊗ₘ L).snd) := by
      rw [Measure.fst_compProd]
    _ = _ := by
      rw [hL]
      have h := jointInformation_compProd_comap ν R hg
      rw [hJ₂] at h
      exact h
  have h := gaussianDiagonalObservation_information_add_output ν t s
  change klDiv A (ν.prod A.snd) + klDiv (ν ⊗ₘ (K ×ₖ L)).snd
    ((ν ⊗ₘ (K ×ₖ L)).snd.fst.prod (ν ⊗ₘ (K ×ₖ L)).snd.snd) =
      klDiv A₀ (ν.prod A₀.snd) + klDiv (ν ⊗ₘ L) (ν.prod (ν ⊗ₘ L).snd) at h
  rwa [hW, hInfo] at h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
