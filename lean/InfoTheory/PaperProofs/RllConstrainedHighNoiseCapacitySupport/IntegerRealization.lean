import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CapacityConverse
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Stationary finite-window systems are realized by probability measures
on two-sided binary sequences. Closed cylinder constraints have the finite
intersection property, since a single large finite window contains any
finite list of prescribed windows. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory InfoTheory.Bridge
noncomputable section

abbrev Paths := ℤ → Bool

def readWindow (a : ℤ) (n : ℕ) (x : Paths) : Words n :=
  fun j => x (a+j.val)

lemma continuous_readWindow (a : ℤ) (n : ℕ) : Continuous (readWindow a n) :=
  continuous_pi fun _ => continuous_apply _

def centerPad (N : ℕ) (x : Words (2*N)) : Paths :=
  fun i => bitAt (i+N).toNat x

def asProbability {n : ℕ} (P : ProbDist (Words n)) : ProbabilityMeasure (Words n) :=
  ⟨toMeasure P, inferInstance⟩

lemma read_center (N : ℕ) (a : ℤ) (n : ℕ) (h : a.natAbs + n ≤ N) :
    readWindow a n ∘ centerPad N =
      fun x j => bitAt ((a+N).toNat + j.val) x := by
  funext x j
  simp only [Function.comp_apply, readWindow, centerPad]
  rw [show (a+j.val+N).toNat = (a+N).toNat + j.val by omega]

variable (S : StationaryInput)

theorem center_marginal (N : ℕ) (a : ℤ) (n : ℕ) (h : a.natAbs+n ≤ N) :
    ((asProbability (S.law (2*N))).map (centerPad N)).map (readWindow a n) =
      asProbability (S.law n) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((toMeasure (S.law (2*N))).map (centerPad N)).map (readWindow a n) =
    toMeasure (S.law n)
  rw [Measure.map_map (continuous_readWindow a n).measurable (measurable_of_countable _),
    read_center N a n h, ← toMeasure_map, S.window _ _ _ (by omega)]

def Realizes (μ : ProbabilityMeasure Paths) : Prop :=
  ∀ a n, (μ : Measure Paths).map (readWindow a n) = toMeasure (S.law n)

theorem stationary_realization : ∃ μ : ProbabilityMeasure Paths, Realizes S μ := by
  let D := fun (i : ℤ × ℕ) =>
    {μ : ProbabilityMeasure Paths | μ.map (readWindow i.1 i.2) = asProbability (S.law i.2)}
  have hc (i) : IsClosed (D i) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_readWindow i.1 i.2)) continuous_const
  have hf (s : Finset (ℤ × ℕ)) : (⋂ i ∈ s, D i).Nonempty := by
    let N := s.sup (fun i => i.1.natAbs+i.2)
    refine ⟨(asProbability (S.law (2*N))).map (centerPad N), ?_⟩
    refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_
    exact center_marginal S N i.1 i.2 (Finset.le_sup (f := fun j => j.1.natAbs+j.2) hi)
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hc hf
  refine ⟨μ,fun a n => ?_⟩
  have he : μ.map (readWindow a n) = asProbability (S.law n) := Set.mem_iInter.mp hμ (a,n)
  exact congrArg (fun Q : ProbabilityMeasure (Words n) => (Q : Measure (Words n))) he

theorem realized_legal (hL : S.Legal) (μ : ProbabilityMeasure Paths) (hμ : Realizes S μ) :
    ∀ᵐ x ∂(μ : Measure Paths), ∀ a : ℤ, x a = true → x (a+1) = false := by
  rw [ae_all_iff]
  intro a
  let bad : Words 2 := fun _ => true
  have hz : (S.law 2).pmf bad = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) ((S.law 2).nonneg bad)
    have hh := hL 2 bad h 0 (by decide) (by simp [bitAt,bad])
    simp [bitAt,bad] at hh
  have he := congrArg (fun Q : Measure (Words 2) => Q {bad}) (hμ a 2)
  rw [Measure.map_apply (continuous_readWindow a 2).measurable (measurableSet_singleton _),
    toMeasure_singleton, hz, ENNReal.ofReal_zero] at he
  rw [ae_iff]
  refine measure_mono_null ?_ he
  intro x hx
  change ¬(x a = true → x (a+1) = false) at hx
  push Not at hx
  change readWindow a 2 x = bad
  funext i
  fin_cases i <;> simp [readWindow, bad, hx.1, Bool.eq_true_of_not_eq_false hx.2]

end
run_cmd do
  for result in #[``continuous_readWindow, ``read_center, ``center_marginal,
      ``stationary_realization, ``realized_legal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
