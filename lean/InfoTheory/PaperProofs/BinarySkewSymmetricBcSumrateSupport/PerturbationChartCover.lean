import Mathlib.Order.Filter.Finite
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationChartMax
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationDual
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationStability

/-! # Assembly of the local dual estimates on the finite family of canonical charts -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- The law simplex depends on the dimensions of the canonical deterministic chart. -/
abbrev CanonicalChartLaw {X : Type*} [Fintype X] (d : CanonicalDetChart X) :=
  ChartLaw (Fin (d.val.1.1.val + 1) × Fin (d.val.1.2.val + 1))

/-- Local upper bounds on the active faces and cones, together with a strict
center gap on their complement, imply the dual equality near the center.
The chart estimates apply to the actual finite-alphabet Marton dual. -/
theorem eventually_dualFuncB_bcProd_eq_of_chart_cover
    {Θ X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [TopologicalSpace Θ]
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty Z₁] [Nonempty X₂] [Nonempty Y₂] [Nonempty Z₂]
    (T₁ : Θ → BroadcastChannel X₁ Y₁ Z₁) (T₂ : Θ → BroadcastChannel X₂ Y₂ Z₂)
    (α : Θ → ℝ) (b₁ : Θ → X₁ → ℝ) (b₂ : Θ → X₂ → ℝ) (center : Θ)
    (hAGN : ∀ t, AnantharamGohariNair19Thm3 (bcProd (T₁ t) (T₂ t)))
    (hWeight : ∀ t, α t ∈ Set.Icc 0 1)
    (hT₁ : ∀ x y, Continuous (fun t => (T₁ t).trans x y))
    (hT₂ : ∀ x y, Continuous (fun t => (T₂ t).trans x y))
    (hα : Continuous α) (hb₁ : ∀ x, Continuous (fun t => b₁ t x))
    (hb₂ : ∀ x, Continuous (fun t => b₂ t x))
    (hB : Continuous (fun t => dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t)))
    (N : ∀ d : CanonicalDetChart (X₁ × X₂), Set (CanonicalChartLaw d))
    (hOpen : ∀ d, IsOpen (N d))
    (hStrict : ∀ (d : CanonicalDetChart (X₁ × X₂)) (p : CanonicalChartLaw d), p ∉ N d →
      deterministicChartValue (bcProd (T₁ center) (T₂ center)) (α center)
        (fun x => b₁ center x.1 + b₂ center x.2) d.val.2 p <
      dualFuncB (T₁ center) (α center) (b₁ center) + dualFuncB (T₂ center) (α center) (b₂ center))
    (hLocal : ∀ d : CanonicalDetChart (X₁ × X₂), ∀ᶠ t in 𝓝 center, ∀ p ∈ N d,
      deterministicChartValue (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2) d.val.2 p ≤
      dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t)) :
    ∀ᶠ t in 𝓝 center,
      dualFuncB (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2) =
      dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t) := by
  let f (d : CanonicalDetChart (X₁ × X₂)) (t : Θ) (p : CanonicalChartLaw d) :=
    deterministicChartValue (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2) d.val.2 p
  let g (t : Θ) := dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t)
  have hChart (d : CanonicalDetChart (X₁ × X₂)) :
      ∀ᶠ t in 𝓝 center, ∀ p, f d t p ≤ g t := by
    have hf : Continuous (fun z : Θ × CanonicalChartLaw d => f d z.1 z.2) :=
      continuous_deterministicChartValue (fun t => bcProd (T₁ t) (T₂ t)) α
        (fun t x => b₁ t x.1 + b₂ t x.2) d.val.2
        (fun x y => (hT₁ x.1 (y.1.1, y.2.1)).mul (hT₂ x.2 (y.1.2, y.2.2)))
        hα (fun x => (hb₁ x.1).add (hb₂ x.2))
    obtain ⟨U, hU, hCenter, hComp⟩ :=
      compact_strict_gap_persists (f d) g center ((hOpen d).isClosed_compl.isCompact) hf hB
        (hStrict d)
    filter_upwards [hU.mem_nhds hCenter, hLocal d] with t ht hN p
    by_cases hp : p ∈ N d
    · exact hN p hp
    · exact (hComp t ht p hp).le
  filter_upwards [eventually_all.2 hChart] with t ht
  obtain ⟨d, p, hOpt⟩ := dualFuncB_attained_on_canonicalChart (bcProd (T₁ t) (T₂ t)) (hAGN t)
    (hWeight t).1 (hWeight t).2 (fun x => b₁ t x.1 + b₂ t x.2)
  apply le_antisymm
  · rw [hOpt]
    exact ht d p
  · exact dualFuncB_bcProd_superadd (T₁ t) (T₂ t) (hWeight t).1 (hWeight t).2 (b₁ t) (b₂ t)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncB_bcProd_eq_of_chart_cover
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
