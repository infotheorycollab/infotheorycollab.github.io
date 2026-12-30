import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.IntegerCapacity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! The finite-order subclass in Lemma 1(b). Conditional probabilities
are expressed as conditional expectations of event indicators. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

def historySigma (a : ℤ) : MeasurableSpace Paths :=
  MeasurableSpace.comap (fun x : Paths => fun j : ℕ => x (a-j)) inferInstance

def recentSigma (a : ℤ) (m : ℕ) : MeasurableSpace Paths :=
  MeasurableSpace.comap (fun x : Paths => fun j : Fin m => x (a-j.val)) inferInstance

def nextEvent (a : ℤ) (b : Bool) (x : Paths) : ℝ :=
  if x (a+1) = b then 1 else 0

def MarkovOrder (μ : ProbabilityMeasure Paths) (m : ℕ) : Prop :=
  ∀ (a : ℤ) (b : Bool),
    (μ : Measure Paths)[nextEvent a b | historySigma a] =ᵐ[(μ : Measure Paths)]
      (μ : Measure Paths)[nextEvent a b | recentSigma a m]

def allZero : ProbabilityMeasure Paths :=
  ⟨Measure.dirac (fun _ => false), inferInstance⟩

lemma zero_order (m : ℕ) : MarkovOrder allZero m := by
  intro a b
  have h1 : historySigma a ≤ (inferInstance : MeasurableSpace Paths) :=
    (show Measurable (fun x : Paths => fun j : ℕ => x (a-j)) from
      Measurable.of_eval (fun _ => measurable_pi_apply _)).comap_le
  have h2 : recentSigma a m ≤ (inferInstance : MeasurableSpace Paths) :=
    (show Measurable (fun x : Paths => fun j : Fin m => x (a-j.val)) from
      Measurable.of_eval (fun _ => measurable_pi_apply _)).comap_le
  let c := nextEvent a b (fun _ => false)
  have hc : nextEvent a b =ᵐ[(allZero : Measure Paths)] fun _ => c := by
    unfold Filter.EventuallyEq
    change ∀ᵐ x ∂Measure.dirac (fun _ : ℤ => false), nextEvent a b x = c
    rw [ae_dirac_eq]
    exact rfl
  have ht := condExp_congr_ae (m := historySigma a) hc
  have hr := condExp_congr_ae (m := recentSigma a m) hc
  rw [condExp_const h1] at ht
  rw [condExp_const h2] at hr
  exact ht.trans hr.symm

variable {B : Type} [Fintype B] (W : DMC Bool B)

def markovRates (m : ℕ) : Set ℝ :=
  {R | ∃ μ : ProbabilityMeasure Paths, ShiftStationary μ ∧ LegalPaths μ ∧ MarkovOrder μ m ∧
    Tendsto (fun n : ℕ => blockNats W (windowLaw μ n) / n) atTop (𝓝 R)}

def markovCapacity (m : ℕ) := sSup (markovRates W m)

theorem markov_capacity_le (h : StationaryReduction W) (m : ℕ) :
    markovCapacity W m ≤ constrainedCapacity W := by
  obtain ⟨hmax,hr⟩ := integer_capacity W h
  have hs : ShiftStationary allZero := by
    intro a n
    change (Measure.dirac (fun _ : ℤ => false)).map (readWindow a n) =
      (Measure.dirac (fun _ : ℤ => false)).map (readWindow 0 n)
    rw [Measure.map_dirac' (continuous_readWindow a n).measurable,
      Measure.map_dirac' (continuous_readWindow 0 n).measurable]
    rfl
  have hl : LegalPaths allZero := by
    unfold LegalPaths allZero
    simp [ae_dirac_eq]
  obtain ⟨R,hR,_⟩ := hr allZero hs hl
  apply csSup_le (show (markovRates W m).Nonempty from ⟨R,allZero,hs,hl,zero_order m,hR⟩)
  rintro r ⟨μ,hμ,hL,_,ht⟩
  exact hmax.1 ⟨μ,hμ,hL,ht⟩

end
run_cmd do
  for result in #[``zero_order, ``markov_capacity_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
