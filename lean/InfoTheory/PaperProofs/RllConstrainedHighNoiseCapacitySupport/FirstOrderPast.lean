import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HistoryExtension
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderStationary

/-! Finite-history verification of the transition rule on every
bi-infinite realization of the first-order window laws. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory InfoTheory.Bridge Finset
noncomputable section

lemma integral_realized {S : StationaryInput} {μ : ProbabilityMeasure Paths}
    (hμ : Realizes S μ) (a : ℤ) (n : ℕ) (f : Words n → ℝ) :
    (∫ x, f (readWindow a n x) ∂(μ : Measure Paths)) = av (S.law n) f := by
  have hf : Measurable f := measurable_of_countable _
  rw [← integral_map (continuous_readWindow a n).measurable.aemeasurable hf.aestronglyMeasurable,
    hμ,integral_fintype Integrable.of_finite]
  unfold av
  refine sum_congr rfl fun x _ => ?_
  simp [Measure.real,toMeasure_singleton,ENNReal.toReal_ofReal ((S.law n).nonneg x)]

lemma recent_word_event (a : ℤ) (n : ℕ) {s : Set Paths}
    (hs : MeasurableSet[recentSigma a (n+1)] s) :
    ∃ D : Set (Words (n+1)), s = readWindow (a-n) (n+1) ⁻¹' D := by
  obtain ⟨D,_,rfl⟩ := hs
  let rev := fun w : Words (n+1) => fun j : Fin (n+1) => w ⟨n-j.val,by omega⟩
  refine ⟨rev ⁻¹' D,?_⟩
  have he : (fun x : Paths => fun j : Fin (n+1) => x (a-j.val)) =
      rev ∘ readWindow (a-n) (n+1) := by
    funext x j
    change x (a-j.val) = x (a-n+↑(n-j.val:ℕ))
    congr 1
    omega
  rw [he]
  rfl

variable {Q : FirstOrder} {μ : ProbabilityMeasure Paths}

lemma first_order_recent (hμ : Realizes Q.source μ) (a : ℤ) (b : Bool)
    (n : ℕ) (s : Set Paths) (hs : MeasurableSet[recentSigma a (n+1)] s) :
    (∫ x in s, Q.row (x a) b ∂(μ : Measure Paths)) =
      ∫ x in s, nextEvent a b x ∂(μ : Measure Paths) := by
  classical
  have hm := history_le a _ (recent_le_history a _ _ hs)
  obtain ⟨D,he⟩ := recent_word_event a n hs
  let f := D.indicator (fun w : Words (n+1) => Q.row (w (Fin.last n)) b)
  let g := fun w : Words (n+2) =>
    D.indicator (fun _ => if w (Fin.last (n+1)) = b then (1:ℝ) else 0) (front (n+1) w)
  have hf : s.indicator (fun x => Q.row (x a) b) = f ∘ readWindow (a-n) (n+1) := by
    funext x
    simp [Set.indicator,he,f,readWindow]
  have hg : s.indicator (nextEvent a b) = g ∘ readWindow (a-n) (n+2) := by
    funext x
    have h1 : front (n+1) (readWindow (a-n) (n+2) x) = readWindow (a-n) (n+1) x := rfl
    simp only [Function.comp_apply,g,h1,Set.indicator,he,Set.mem_preimage,nextEvent,
      readWindow,Fin.val_last,show a-n+↑(n+1:ℕ) = a+1 by omega]
  rw [← integral_indicator hm,← integral_indicator hm,hf,hg]
  simp only [Function.comp_apply,integral_realized hμ]
  change av (Q.law (n+1)) f = av (Q.law (n+2)) g
  rw [Q.av_snoc]
  unfold av
  refine sum_congr rfl fun w _ => ?_
  have hh (c : Bool) : front (n+1) (Fin.snoc w c) = w := by
    funext j
    simp [front]
  by_cases hw : w ∈ D <;> cases b <;> simp [f,g,hh,Set.indicator,hw]

end
run_cmd do
  for result in #[``integral_realized, ``recent_word_event, ``first_order_recent] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
