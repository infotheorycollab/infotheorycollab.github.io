import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockMoments
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The normalized state and the independent random seed used by binning. -/

open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The encoder uses its own Gaussian dummy state when the physical state
has variance zero. Otherwise it normalizes the physical state. -/
def normalizeState {n : ℕ} (Q : ℝ) (S dummy : V n) : V n :=
  if Q = 0 then dummy else (Real.sqrt Q)⁻¹ • S

theorem normalizeState_measurable {n : ℕ} (Q : ℝ) :
    Measurable (fun p : V n × V n => normalizeState Q p.1 p.2) := by
  by_cases h : Q = 0
  · simpa [normalizeState, h] using (measurable_snd : Measurable (Prod.snd : V n × V n → V n))
  · simpa [normalizeState, h] using
      (show Measurable (fun p : V n × V n => (Real.sqrt Q)⁻¹ • p.1) by fun_prop)

/-- In both state branches the normalized state is standard Gaussian and
is independent of the seed used to sample the posterior index. -/
theorem normalizeState_seed_law {E : Type*} [MeasurableSpace E] {n : ℕ} {Q : ℝ}
    (hQ : 0 ≤ Q) (σ : Measure E) [IsProbabilityMeasure σ] :
    ((heatNoise n Q).prod (σ.prod (heatNoise n 1))).map
      (fun z => (normalizeState Q z.1 z.2.2,z.2.1)) = (heatNoise n 1).prod σ := by
  by_cases hz : Q = 0
  · change ((heatNoise n Q).prod (σ.prod (heatNoise n 1))).map _ = _
    simp only [normalizeState, hz, if_true]
    change ((heatNoise n 0).prod (σ.prod (heatNoise n 1))).map (Prod.swap ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_swap measurable_snd,
      show ((heatNoise n 0).prod (σ.prod (heatNoise n 1))).map Prod.snd =
        σ.prod (heatNoise n 1) from measurePreserving_snd.map_eq]
    exact Measure.prod_swap
  · have h := lt_of_le_of_ne hQ (Ne.symm hz)
    simp only [normalizeState, hz, if_false]
    let f := fun x : V n => (Real.sqrt Q)⁻¹ • x
    have hf : Measurable f := by unfold f; fun_prop
    change ((heatNoise n Q).prod (σ.prod (heatNoise n 1))).map (Prod.map f Prod.fst) = _
    rw [← Measure.map_prod_map _ _ hf measurable_fst,
      show (σ.prod (heatNoise n 1)).map Prod.fst = σ from measurePreserving_fst.map_eq]
    have hs : (heatNoise n Q).map f = heatNoise n 1 := by
      change (heatNoise n Q).map (fun z i => (Real.sqrt Q)⁻¹*z i) = _
      rw [scale_noise n h, inv_pow, Real.sq_sqrt hQ, inv_mul_cancel₀ hz]
    rw [hs]

/-- Reordering the independent coordinates of the code preserves the
uniform message together with the normalized Gaussian state and seed. -/
theorem normalizeMessageState_seed_law {M E : Type*} [MeasurableSpace M] [MeasurableSpace E]
    {n : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (U : Measure M) [IsProbabilityMeasure U]
    (σ : Measure E) [IsProbabilityMeasure σ] :
    ((σ.prod (heatNoise n 1)).prod (U.prod (heatNoise n Q))).map
      (fun p => ((p.2.1,normalizeState Q p.2.2 p.1.2),p.1.1)) =
      (U.prod (heatNoise n 1)).prod σ := by
  let H := V n
  let P := σ.prod (heatNoise n 1)
  let S := heatNoise n Q
  let N := heatNoise n 1
  let f : H × (E × H) → H × E := fun p => (normalizeState Q p.1 p.2.2,p.2.1)
  have hf : Measurable f := ((normalizeState_measurable Q).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
    (measurable_fst.comp measurable_snd)
  have hnorm : MeasurePreserving f (S.prod P) (N.prod σ) :=
    ⟨hf, normalizeState_seed_law hQ σ⟩
  have hswap : MeasurePreserving (Prod.swap : (E × H) × (M × H) → (M × H) × (E × H))
      (P.prod (U.prod S)) ((U.prod S).prod P) := Measure.measurePreserving_swap
  have hab := measurePreserving_prodAssoc U S P
  have hbc : MeasurePreserving (Prod.map id f) (U.prod (S.prod P)) (U.prod (N.prod σ)) := by
    refine ⟨by fun_prop,?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hnorm.map_eq]
  have hcd := (measurePreserving_prodAssoc U N σ).symm
  exact (hcd.comp (hbc.comp (hab.comp hswap))).map_eq

open Lean in
run_cmd do
  for decl in #[``normalizeState, ``normalizeState_measurable, ``normalizeState_seed_law, ``normalizeMessageState_seed_law] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
