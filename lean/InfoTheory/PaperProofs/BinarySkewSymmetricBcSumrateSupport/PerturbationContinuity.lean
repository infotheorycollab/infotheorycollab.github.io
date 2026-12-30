import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CitedInputs

/-! # Continuity of actual deterministic Marton dual charts -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private theorem continuous_negPLogP : Continuous negPLogP := by
  have heq : negPLogP = fun x => -(max x 0 * Real.log (max x 0)) / Real.log 2 := by
    funext x
    by_cases hx : x ≤ 0
    · simp [negPLogP, hx]
    · simp only [negPLogP, hx, ite_false, max_eq_left (le_of_not_ge hx), log2]
      ring
  rw [heq]
  exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg.div_const _

theorem continuous_entropy_of_pmf {Θ A : Type*} [TopologicalSpace Θ] [Fintype A]
    (P : Θ → ProbDist A) (h : ∀ a, Continuous (fun t => (P t).pmf a)) :
    Continuous (fun t => shannonEntropy (P t)) := by
  unfold shannonEntropy
  exact continuous_finsetSum _ (fun a _ => continuous_negPLogP.comp (h a))

theorem continuous_mapped_pmf {Θ A B : Type*} [TopologicalSpace Θ]
    [Fintype A] [Fintype B] (P : Θ → ProbDist A)
    (h : ∀ a, Continuous (fun t => (P t).pmf a)) (f : A → B) (b : B) :
    Continuous (fun t => ((P t).map f).pmf b) := by
  classical
  unfold ProbDist.map
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases ha : f a = b
  · simpa only [if_pos ha] using h a
  · simpa only [if_neg ha] using (continuous_const : Continuous (fun _ : Θ => (0 : ℝ)))

theorem continuous_mi_of_pmf {Θ A B : Type*} [TopologicalSpace Θ]
    [Fintype A] [Fintype B] (P : Θ → ProbDist (A × B))
    (h : ∀ a, Continuous (fun t => (P t).pmf a)) :
    Continuous (fun t => mutualInfo (P t)) := by
  have h₁ := continuous_entropy_of_pmf (fun t => (P t).fst) (fun a =>
    continuous_finsetSum Finset.univ (fun b _ => h (a, b)))
  have h₂ := continuous_entropy_of_pmf (fun t => (P t).snd) (fun b =>
    continuous_finsetSum Finset.univ (fun a _ => h (a, b)))
  exact (h₁.add h₂).sub (continuous_entropy_of_pmf P h)

/-- Channel transitions, weight, and input tilt may vary continuously together.
Continuity holds even when some transition or auxiliary probabilities vanish. -/
theorem continuous_dualFuncG_of_coordinates {Θ X Y Z U V : Type*}
    [TopologicalSpace Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ)
    (P : Θ → ProbDist (U × V × X))
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hb : ∀ x, Continuous (fun t => b t x)) (hP : ∀ q, Continuous (fun t => (P t).pmf q)) :
    Continuous (fun t => dualFuncG (T t) (α t) (b t) (P t)) := by
  let J := fun t => bcDualJoint (T t) (P t)
  have hJ (q : (U × V × X) × (Y × Z)) : Continuous (fun t => (J t).pmf q) :=
    (hP q.1).mul (hT q.1.2.2 q.2)
  have hY := continuous_entropy_of_pmf (fun t => (J t).map (fun q => q.2.1))
    (continuous_mapped_pmf J hJ (fun q => q.2.1))
  have hZ := continuous_entropy_of_pmf (fun t => (J t).map (fun q => q.2.2))
    (continuous_mapped_pmf J hJ (fun q => q.2.2))
  have hUY := continuous_mi_of_pmf (fun t => (J t).map (fun q => (q.1.1, q.2.1)))
    (continuous_mapped_pmf J hJ (fun q => (q.1.1, q.2.1)))
  have hVZ := continuous_mi_of_pmf (fun t => (J t).map (fun q => (q.1.2.1, q.2.2)))
    (continuous_mapped_pmf J hJ (fun q => (q.1.2.1, q.2.2)))
  have hUV := continuous_mi_of_pmf (fun t => (P t).map (fun q => (q.1, q.2.1)))
    (continuous_mapped_pmf P hP (fun q => (q.1, q.2.1)))
  have hTilt := continuous_finsetSum Finset.univ (fun q _ => (hP q).mul (hb q.2.2))
  exact (((((hα.neg.mul hY).sub ((continuous_const.sub hα).mul hZ)).add hUY).add hVZ).sub hUV).add hTilt

/-- A finite probability simplex presented as its compact coordinate space. -/
abbrev ChartLaw (A : Type*) [Fintype A] := stdSimplex ℝ A

def ChartLaw.toProbDist {A : Type*} [Fintype A] (p : ChartLaw A) : ProbDist A where
  pmf := p.val
  nonneg := p.property.1
  sum_one := p.property.2

def ProbDist.toChartLaw {A : Type*} [Fintype A] (p : ProbDist A) : ChartLaw A :=
  ⟨p.pmf, p.nonneg, p.sum_one⟩

/-- A chart objective with its deterministic encoder kept fixed. -/
noncomputable def deterministicChartValue {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (f : U → V → X)
    (p : ChartLaw (U × V)) : ℝ :=
  dualFuncG T α b ((ChartLaw.toProbDist p).map (fun uv => (uv.1, uv.2, f uv.1 uv.2)))

/-- The objective is jointly continuous in any coordinate-continuous channel family
and a law on the fixed chart. -/
theorem continuous_deterministicChartValue {Θ X Y Z U V : Type*}
    [TopologicalSpace Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ) (f : U → V → X)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hb : ∀ x, Continuous (fun t => b t x)) :
    Continuous (fun z : Θ × ChartLaw (U × V) => deterministicChartValue (T z.1) (α z.1) (b z.1) f z.2) := by
  unfold deterministicChartValue
  apply continuous_dualFuncG_of_coordinates
  · exact fun x y => (hT x y).comp continuous_fst
  · exact hα.comp continuous_fst
  · exact fun x => (hb x).comp continuous_fst
  · apply continuous_mapped_pmf
    intro uv
    exact (continuous_apply uv).comp (continuous_subtype_val.comp continuous_snd)

/-- Maximizing over the probability simplex of a fixed deterministic chart preserves continuity. -/
theorem continuous_deterministicChartSup {Θ X Y Z U V : Type*}
    [TopologicalSpace Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ) (f : U → V → X)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hb : ∀ x, Continuous (fun t => b t x)) :
    Continuous (fun t => sSup (Set.range (deterministicChartValue (T t) (α t) (b t) f))) := by
  simpa only [Set.image_univ] using
    (isCompact_univ : IsCompact (Set.univ : Set (ChartLaw (U × V)))).continuous_sSup
      (continuous_deterministicChartValue T α b f hT hα hb)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_dualFuncG_of_coordinates,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_deterministicChartValue,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_deterministicChartSup] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
