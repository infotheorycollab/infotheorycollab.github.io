import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IndependentNoiseNormalization
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorSeed

/-! The normalized law of the independent encoder primitives. -/

open MeasureTheory ProbabilityTheory Function unitInterval
open scoped ProbabilityTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The physical primitive sample of the independent-seed code. -/
abbrev BookSample (M : Type*) (n : ℕ) :=
  ((I × V n) × (M × V n)) × (V n × V n)

private def normalizeSource {M : Type*} {n : ℕ} (Q : ℝ)
    (s : (I × V n) × (M × V n)) : (M × V n) × I :=
  ((s.2.1,normalizeState Q s.2.2 s.1.2),s.1.1)

private theorem measurable_normalizeSource {M : Type*} [MeasurableSpace M] {n : ℕ} (Q : ℝ) :
    Measurable (normalizeSource (M := M) (n := n) Q) := by
  have hPair : Measurable (fun p : (I × V n) × (M × V n) => (p.2.2,p.1.2)) := by fun_prop
  have h := (normalizeState_measurable (n := n) Q).comp hPair
  exact ((measurable_fst.comp measurable_snd).prodMk h).prodMk
    (measurable_fst.comp measurable_fst)

/-- Keep the message, normalized state, sampled row and standard receiver
noises of the actual intermediate experiment. -/
def bookPrimitives {M J : Type*} {n : ℕ} (Q A B : ℝ) (draw : M × V n → I → J)
    (z : BookSample M n) : ((M × V n) × J) × (V n × V n) :=
  let x := normalizeSource Q z.1
  ((x.1,draw x.1 x.2),((Real.sqrt A)⁻¹ • z.2.1,(Real.sqrt B)⁻¹ • z.2.2))

theorem measurable_bookPrimitives {M J : Type*} [MeasurableSpace M] [MeasurableSpace J]
    {n : ℕ} (Q A B : ℝ) {draw : M × V n → I → J} (hd : Measurable (uncurry draw)) :
    Measurable (bookPrimitives Q A B draw) := by
  have hs : Measurable (fun p : (M × V n) × I => (p.1,draw p.1 p.2)) :=
    measurable_fst.prodMk hd
  have hn : Measurable (fun p : V n × V n =>
      ((Real.sqrt A)⁻¹ • p.1,(Real.sqrt B)⁻¹ • p.2)) := by fun_prop
  exact ((hs.comp (measurable_normalizeSource Q)).comp measurable_fst).prodMk
    (hn.comp measurable_snd)

theorem bookPrimitives_law {M J : Type*} [MeasurableSpace M] [MeasurableSpace J]
    {n : ℕ} {Q A B : ℝ} (hQ : 0 ≤ Q) (hA : 0 < A) (hB : 0 < B)
    (U : Measure M) [IsProbabilityMeasure U] (K : Kernel (M × V n) J) [IsMarkovKernel K]
    (draw : M × V n → I → J) (hd : Measurable (uncurry draw)) (hK : ∀ x, volume.map (draw x) = K x) :
    (((volume.prod (heatNoise n 1)).prod (U.prod (heatNoise n Q))).prod
      ((heatNoise n A).prod (heatNoise n B))).map (bookPrimitives Q A B draw) =
    ((U.prod (heatNoise n 1)) ⊗ₘ K).prod ((heatNoise n 1).prod (heatNoise n 1)) := by
  let S := ((volume : Measure I).prod (heatNoise n 1)).prod (U.prod (heatNoise n Q))
  let N := (heatNoise n A).prod (heatNoise n B)
  let nf := fun p : V n × V n => ((Real.sqrt A)⁻¹ • p.1,(Real.sqrt B)⁻¹ • p.2)
  let sf := fun p : (M × V n) × I => (p.1,draw p.1 p.2)
  have hNorm := measurable_normalizeSource (M := M) (n := n) Q
  have hs : Measurable sf := measurable_fst.prodMk hd
  have hn : Measurable nf := by unfold nf; fun_prop
  have hn' : N.map nf = (heatNoise n 1).prod (heatNoise n 1) := by
    change N.map (Prod.map (fun z => (Real.sqrt A)⁻¹ • z) (fun z => (Real.sqrt B)⁻¹ • z)) = _
    unfold N
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussian_standardize hA,
      gaussian_standardize hB]
  change (S.prod N).map (Prod.map (sf ∘ normalizeSource Q) nf) = _
  rw [← Measure.map_prod_map S N (hs.comp hNorm) hn, hn',
    ← Measure.map_map hs hNorm, show S.map (normalizeSource Q) = _ from
      normalizeMessageState_seed_law hQ U volume, kernel_seed_law K draw hd hK]

open Lean in
run_cmd do
  for decl in #[``bookPrimitives, ``measurable_bookPrimitives, ``bookPrimitives_law] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
