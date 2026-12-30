import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.NLetterModel
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UnconditionalPairEntropy

/-! Changing one coordinate in the relay-past/destination-future history. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof

private def coordinateSplit {E : Type*} [MeasurableSpace E] {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → E) ≃ᵐ (Fin n → E) × E :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) i).trans MeasurableEquiv.prodComm

private theorem coordinateSplit_map_pi {E : Type*} [MeasurableSpace E] {n : ℕ}
    (Q : Measure E) [IsProbabilityMeasure Q] (i : Fin (n + 1)) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ Q)).map (coordinateSplit i) =
      (Measure.pi (fun _ : Fin n ↦ Q)).prod Q := by
  unfold coordinateSplit
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map MeasurableEquiv.prodComm.measurable
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) i).measurable,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) i).map_eq]
  exact Measure.prod_swap

/-- Conditioning a block coordinate on all the remaining coordinates has
finite reference divergence whenever the whole block does. -/
theorem block_coordinate_referenceKL_finite {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {n : ℕ} (i : Fin (n + 1))
    (Q : Measure E) [IsProbabilityMeasure Q] (P : Measure (Fin (n + 1) → E))
    [IsProbabilityMeasure P] (hKL : klDiv P (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) ≠ ⊤) :
    conditionalReferenceKL (P.map (fun z ↦ (fun j ↦ z (i.succAbove j), z i))) Q ≠ ⊤ := by
  let e : (Fin (n + 1) → E) ≃ᵐ (Fin n → E) × E := coordinateSplit i
  let θ := Measure.pi (fun _ : Fin n ↦ Q)
  let J := P.map e
  have : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have h := klDiv_map_le P (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) e.measurable
  rw [show (Measure.pi (fun _ : Fin (n + 1) ↦ Q)).map e = θ.prod Q from coordinateSplit_map_pi Q i] at h
  have hFinite : klDiv J (θ.prod Q) ≠ ⊤ := ne_top_of_le_ne_top hKL h
  have hChain := klDiv_compProd_eq_add J.fst θ J.condKernel (Kernel.const (Fin n → E) Q)
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at hChain
  exact (ENNReal.add_ne_top.mp (hChain ▸ hFinite)).2

/-- The entropy difference when only one block coordinate changes. The other
coordinates can have arbitrary dependence on the changed coordinate. -/
theorem block_entropy_difference_of_replacement {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {n : ℕ} (i : Fin (n + 1))
    (Q : Measure E) [IsProbabilityMeasure Q] (c : E → ℝ) (hc : Measurable c)
    (P P' : Measure (Fin (n + 1) → E)) [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hInt : ∀ j, Integrable (fun z ↦ c (z j)) P)
    (hInt' : ∀ j, Integrable (fun z ↦ c (z j)) P')
    (hKL : klDiv P (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) ≠ ⊤)
    (hKL' : klDiv P' (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) ≠ ⊤)
    (hRest : P.map (fun z j ↦ z (i.succAbove j)) = P'.map (fun z j ↦ z (i.succAbove j))) :
    let entropy (T : Measure (Fin (n + 1) → E)) :=
      (∫ z, ∑ j, c (z j) ∂T) - (klDiv T (Measure.pi (fun _ : Fin (n + 1) ↦ Q))).toReal
    entropy P - entropy P' =
      conditionalReferenceEntropy (P.map (fun z ↦ (fun j ↦ z (i.succAbove j), z i))) Q c -
        conditionalReferenceEntropy (P'.map (fun z ↦ (fun j ↦ z (i.succAbove j), z i))) Q c := by
  intro entropy
  let e : (Fin (n + 1) → E) ≃ᵐ (Fin n → E) × E := coordinateSplit i
  let γ := Measure.pi (fun _ : Fin (n + 1) ↦ Q)
  let θ := Measure.pi (fun _ : Fin n ↦ Q)
  let sumCost : (Fin n → E) → ℝ := fun z ↦ ∑ k, c (z k)
  have hCost : Measurable sumCost :=
    Finset.measurable_sum _ (fun k _ ↦ hc.comp (measurable_pi_apply k))
  have hKLMap (T : Measure (Fin (n + 1) → E)) [IsProbabilityMeasure T] :
      klDiv (T.map e) (θ.prod Q) = klDiv T γ := by
    rw [← coordinateSplit_map_pi Q i]
    have hUp := klDiv_map_le T γ e.measurable
    have hDown := klDiv_map_le (T.map e) (γ.map e) e.symm.measurable
    rw [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at hDown
    exact le_antisymm hUp hDown
  have hDecompose (T : Measure (Fin (n + 1) → E)) [IsProbabilityMeasure T]
      (hTInt : ∀ j, Integrable (fun z ↦ c (z j)) T) (hTKL : klDiv T γ ≠ ⊤) :
      entropy T = ((∫ z, sumCost z ∂(T.map e).fst) - (klDiv (T.map e).fst θ).toReal) +
        conditionalReferenceEntropy (T.map e) Q c := by
    have : IsProbabilityMeasure (T.map e) :=
      (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
    have hIX : Integrable (fun z : (Fin n → E) × E ↦ sumCost z.1) (T.map e) := by
      apply (integrable_map_measure (hCost.comp measurable_fst).aestronglyMeasurable e.measurable.aemeasurable).mpr
      change Integrable (fun z ↦ ∑ k : Fin n, c (z (i.succAbove k))) T
      exact integrable_finsetSum Finset.univ fun k _ ↦ hTInt (i.succAbove k)
    have hIY : Integrable (fun z : (Fin n → E) × E ↦ c z.2) (T.map e) :=
      (integrable_map_measure (hc.comp measurable_snd).aestronglyMeasurable e.measurable.aemeasurable).mpr (hTInt i)
    have h := unconditional_reference_pair_chain (T.map e) θ Q sumCost c hCost hc hIX hIY
      (by rwa [hKLMap])
    have hMeas : Measurable (fun z : (Fin n → E) × E ↦ sumCost z.1 + c z.2) :=
      (hCost.comp measurable_fst).add (hc.comp measurable_snd)
    have hCostSum (z : Fin (n + 1) → E) : sumCost (e z).1 + c (e z).2 = ∑ j, c (z j) := by
      change (∑ j, c (z (i.succAbove j))) + c (z i) = ∑ j, c (z j)
      rw [Fin.sum_univ_succAbove (fun j ↦ c (z j)) i, add_comm]
    rw [hKLMap, integral_map e.measurable.aemeasurable hMeas.aestronglyMeasurable,
      integral_congr_ae (ae_of_all _ hCostSum)] at h
    exact h
  have heMap : (e : (Fin (n + 1) → E) → (Fin n → E) × E) =
      fun z ↦ (fun j ↦ z (i.succAbove j), z i) := rfl
  have hFst : (P.map e).fst = (P'.map e).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable,
      Measure.fst, Measure.map_map measurable_fst e.measurable, heMap]
    exact hRest
  rw [hDecompose P hInt hKL, hDecompose P' hInt' hKL', hFst, heMap]
  ring

/-- The relay coordinates before the boundary followed by the destination coordinates
at and after the boundary. -/
def mixedBlockOutput {Ω E : Type*} {n : ℕ} (relay destination : Ω → Fin n → E) (k : ℕ)
    (p : Ω) (j : Fin n) : E :=
  if j.val < k then relay p j else destination p j

/-- The mixed history at time `i`, encoded by deleting the selected coordinate. -/
def mixedBlockRest {Ω E : Type*} {n : ℕ} (relay destination : Ω → Fin (n + 1) → E)
    (i : Fin (n + 1)) (p : Ω) (j : Fin n) : E :=
  mixedBlockOutput relay destination i.val p (i.succAbove j)

/-- Selecting coordinates from two independent blocks with the same product
law preserves the product reference. -/
theorem mixed_block_reference_map {E : Type*} [MeasurableSpace E] {n : ℕ}
    (Q : Measure E) [IsProbabilityMeasure Q] (k : ℕ) :
    let B := Measure.pi (fun _ : Fin n ↦ Q)
    (B.prod B).map (mixedBlockOutput Prod.fst Prod.snd k) = B := by
  intro B
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)
  let select (i : Fin n) (p : E × E) := if i.val < k then p.1 else p.2
  have hSelect (i : Fin n) : Measurable (select i) := by
    unfold select
    split_ifs
    · exact measurable_fst
    · exact measurable_snd
  have hQ (i : Fin n) : (Q.prod Q).map (select i) = Q := by
    unfold select
    split_ifs
    · exact Measure.fst_prod
    · exact Measure.snd_prod
  let G (p : Fin n → E × E) (i : Fin n) : E := select i (p i)
  have hG : Measurable G := measurable_pi_iff.mpr fun i ↦ (hSelect i).comp (measurable_pi_apply i)
  have hE : MeasurePreserving e (Measure.pi (fun _ : Fin n ↦ Q.prod Q)) (B.prod B) :=
    measurePreserving_arrowProdEquivProdArrow E E (Fin n) (fun _ ↦ Q) (fun _ ↦ Q)
  have : ∀ i : Fin n, SigmaFinite ((Q.prod Q).map (select i)) := fun i ↦ by rw [hQ]; infer_instance
  have hFunction : (mixedBlockOutput (n := n) (E := E) Prod.fst Prod.snd k) = G ∘ e.symm := by
    funext p i
    rfl
  rw [hFunction, ← Measure.map_map hG e.symm.measurable, hE.symm.map_eq,
    Measure.pi_map_pi (fun i ↦ (hSelect i).aemeasurable)]
  simp_rw [hQ]
  rfl

/-- Each mixed history has finite divergence when the full paired output law
has finite divergence to the product reference. -/
theorem mixed_block_kl_finite {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (relay destination : Ω → Fin n → E)
    (hr : Measurable relay) (hd : Measurable destination) (Q : Measure E) [IsProbabilityMeasure Q]
    (hKL : let B := Measure.pi (fun _ : Fin n ↦ Q)
      klDiv (μ.map (fun p ↦ (relay p, destination p))) (B.prod B) ≠ ⊤) (k : ℕ) :
    klDiv (μ.map (mixedBlockOutput relay destination k)) (Measure.pi (fun _ : Fin n ↦ Q)) ≠ ⊤ := by
  let B := Measure.pi (fun _ : Fin n ↦ Q)
  let f : (Fin n → E) × (Fin n → E) → Fin n → E := mixedBlockOutput Prod.fst Prod.snd k
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ by
    change Measurable (fun p : (Fin n → E) × (Fin n → E) ↦ if i.val < k then p.1 i else p.2 i)
    by_cases hi : i.val < k
    · simp only [hi, ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [hi, ite_false]
      exact (measurable_pi_apply i).comp measurable_snd
  have h := klDiv_map_le (μ.map (fun p ↦ (relay p, destination p))) (B.prod B) hf
  rw [Measure.map_map hf (hr.prodMk hd)] at h
  have href : (B.prod B).map f = B := mixed_block_reference_map Q k
  rw [href] at h
  exact ne_top_of_le_ne_top hKL h

/-- The exact mixed-history entropy identity with a product output reference. -/
theorem mixed_block_entropy_chain {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (relay destination : Ω → Fin (n + 1) → E)
    (hr : Measurable relay) (hd : Measurable destination)
    (Q : Measure E) [IsProbabilityMeasure Q] (c : E → ℝ) (hc : Measurable c)
    (hRInt : ∀ j, Integrable (fun p ↦ c (relay p j)) μ)
    (hDInt : ∀ j, Integrable (fun p ↦ c (destination p j)) μ)
    (hKL : ∀ k, klDiv (μ.map (mixedBlockOutput relay destination k))
      (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) ≠ ⊤) :
    let H (f : Ω → Fin (n + 1) → E) := (∫ z, ∑ j, c (z j) ∂(μ.map f)) -
      (klDiv (μ.map f) (Measure.pi (fun _ : Fin (n + 1) ↦ Q))).toReal
    H destination - H relay = ∑ i : Fin (n + 1),
      (conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay destination i p, destination p i))) Q c -
        conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay destination i p, relay p i))) Q c) := by
  intro H
  let F := mixedBlockOutput relay destination
  have hMeas (k : ℕ) : Measurable (F k) := by
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun p ↦ if j.val < k then relay p j else destination p j)
    by_cases h : j.val < k
    · simp only [h, ite_true]
      exact (measurable_pi_apply j).comp hr
    · simp only [h, ite_false]
      exact (measurable_pi_apply j).comp hd
  have hMapInt (k : ℕ) (j : Fin (n + 1)) : Integrable (fun z ↦ c (z j)) (μ.map (F k)) := by
    apply (integrable_map_measure (hc.comp (measurable_pi_apply j)).aestronglyMeasurable
      (hMeas k).aemeasurable).mpr
    change Integrable (fun p ↦ c (if j.val < k then relay p j else destination p j)) μ
    by_cases h : j.val < k
    · simpa only [h, ite_true] using hRInt j
    · simpa only [h, ite_false] using hDInt j
  have hBase : F 0 = destination := by
    funext p j
    simp [F, mixedBlockOutput]
  have hEnd : F (n + 1) = relay := by
    funext p j
    simp [F, mixedBlockOutput, j.isLt]
  let D (i : Fin (n + 1)) :=
    conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay destination i p, destination p i))) Q c -
      conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay destination i p, relay p i))) Q c
  have hStep (i : Fin (n + 1)) : H (F i.val) - H (F (i.val + 1)) = D i := by
    let P := μ.map (F i.val)
    let P' := μ.map (F (i.val + 1))
    have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (hMeas _).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff (hMeas _).aemeasurable).mpr inferInstance
    have hRest (p : Ω) (j : Fin n) : F i.val p (i.succAbove j) = F (i.val + 1) p (i.succAbove j) := by
      have hNe : (i.succAbove j).val ≠ i.val := fun h ↦ Fin.succAbove_ne i j (Fin.ext h)
      have hCut : (i.succAbove j).val < i.val + 1 ↔ (i.succAbove j).val < i.val := by omega
      simp [F, mixedBlockOutput, hCut]
    have hRestMap : P.map (fun z j ↦ z (i.succAbove j)) = P'.map (fun z j ↦ z (i.succAbove j)) := by
      have hR : Measurable (fun (z : Fin (n + 1) → E) (j : Fin n) ↦ z (i.succAbove j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)
      dsimp only [P, P']
      rw [Measure.map_map hR (hMeas _), Measure.map_map hR (hMeas _)]
      congr 1
      exact funext fun p ↦ funext (hRest p)
    have h := block_entropy_difference_of_replacement i Q c hc P P' (hMapInt _) (hMapInt _)
      (hKL _) (hKL _) hRestMap
    have hSplit : Measurable (fun z : Fin (n + 1) → E ↦ (fun j ↦ z (i.succAbove j), z i)) :=
      (coordinateSplit i : (Fin (n + 1) → E) ≃ᵐ (Fin n → E) × E).measurable
    have hD : (fun z : Fin (n + 1) → E ↦ (fun j ↦ z (i.succAbove j), z i)) ∘ F i.val =
        fun p ↦ (mixedBlockRest relay destination i p, destination p i) := by
      funext p
      exact Prod.ext rfl (by simp [F, mixedBlockOutput])
    have hR : (fun z : Fin (n + 1) → E ↦ (fun j ↦ z (i.succAbove j), z i)) ∘ F (i.val + 1) =
        fun p ↦ (mixedBlockRest relay destination i p, relay p i) := by
      funext p
      exact Prod.ext (funext (fun j ↦ (hRest p j).symm)) (by simp [F, mixedBlockOutput])
    dsimp only [P, P'] at h
    rw [Measure.map_map hSplit (hMeas _), Measure.map_map hSplit (hMeas _), hD, hR] at h
    exact h
  calc
    H destination - H relay = H (F 0) - H (F (n + 1)) := by rw [hBase, hEnd]
    _ = ∑ i ∈ Finset.range (n + 1), (H (F i) - H (F (i + 1))) :=
      (Finset.sum_range_sub' (fun i ↦ H (F i)) (n + 1)).symm
    _ = ∑ i : Fin (n + 1), D i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ hStep i

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
