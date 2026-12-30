import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Lean.Util.CollectAxioms

/-! Positive-mass finite partitions compatible almost everywhere with simple functions. -/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory Set Filter

/-- The fibers of a simple function can be made into an everywhere
partition of positive-mass cells. All null fibers are appended to one
positive-mass cell, preserving each cell's representative almost everywhere. -/
theorem exists_positive_simple_partition {Ω : Type*} {E : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : SimpleFunc Ω E) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Set Ω) (c : ι → E),
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = Set.univ ∧ (∀ i, μ (A i) ≠ 0) ∧
      (∀ i, g =ᵐ[μ.restrict (A i)] fun _ => c i) := by
  classical
  let raw (i : g.range) : Set Ω := g ⁻¹' {i.val}
  have hRawCover : (⋃ i : g.range, raw i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.2 ⟨⟨g x,g.mem_range_self x⟩,rfl⟩
  have hAnchor : ∃ i : g.range, μ (raw i) ≠ 0 := by
    by_contra! h
    have hZ : μ (⋃ i : g.range, raw i) = 0 := measure_iUnion_null h
    rw [hRawCover,measure_univ] at hZ
    exact one_ne_zero hZ
  obtain ⟨a,ha⟩ := hAnchor
  let Pos := {i : g.range // μ (raw i) ≠ 0}
  let Null := {i : g.range // μ (raw i) = 0}
  let anchor : Pos := ⟨a,ha⟩
  let N : Set Ω := ⋃ i : Null, raw i.val
  let A (i : Pos) : Set Ω := if i=anchor then raw i.val ∪ N else raw i.val
  have hNMeas : MeasurableSet N :=
    MeasurableSet.iUnion fun i : Null => g.measurableSet_preimage {i.val.val}
  have hNNull : μ N = 0 := measure_iUnion_null fun i : Null => i.property
  have hMem {x : Ω} {i : Pos} : x ∈ A i ↔ x ∈ raw i.val ∨ i=anchor ∧ x ∈ N := by
    by_cases h : i=anchor <;> simp [A,h]
  have hMeas (i : Pos) : MeasurableSet (A i) := by
    by_cases h : i=anchor
    · simpa only [A,if_pos h] using (g.measurableSet_preimage {i.val.val}).union hNMeas
    · simpa only [A,if_neg h] using g.measurableSet_preimage {i.val.val}
  have hRawNotNull {x : Ω} {i : Pos} (hx : x ∈ raw i.val) : x ∉ N := by
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 h
    have hEq : i.val = j.val := Subtype.ext ((Set.mem_singleton_iff.1 hx).symm.trans
      (Set.mem_singleton_iff.1 hj))
    exact i.property (hEq.symm ▸ j.property)
  refine ⟨Pos,inferInstance,A,fun i => i.val.val,hMeas,?_,?_,?_,?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    rcases hMem.1 hi with hi | ⟨hi,hiN⟩ <;> rcases hMem.1 hj with hj | ⟨hj,hjN⟩
    · exact hij (Subtype.ext (Subtype.ext ((Set.mem_singleton_iff.1 hi).symm.trans
        (Set.mem_singleton_iff.1 hj))))
    · exact hRawNotNull hi hjN
    · exact hRawNotNull hj hiN
    · exact hij (hi.trans hj.symm)
  · apply Set.eq_univ_of_forall
    intro x
    let u : g.range := ⟨g x,g.mem_range_self x⟩
    by_cases h : μ (raw u) = 0
    · exact Set.mem_iUnion.2 ⟨anchor,hMem.2 (Or.inr ⟨rfl,Set.mem_iUnion.2 ⟨⟨u,h⟩,rfl⟩⟩)⟩
    · exact Set.mem_iUnion.2 ⟨⟨u,h⟩,hMem.2 (Or.inl rfl)⟩
  · intro i hi
    have h := measure_mono (μ := μ) (show raw i.val ⊆ A i from fun _ hx => hMem.2 (Or.inl hx))
    rw [hi] at h
    exact i.property (nonpos_iff_eq_zero.1 h)
  · intro i
    have hAvoid : ∀ᵐ x ∂μ.restrict (A i), x ∉ N := by
      rw [ae_iff]
      apply nonpos_iff_eq_zero.1
      simpa only [not_not,Set.setOf_mem_eq,hNNull] using
        (Measure.restrict_apply_le (μ := μ) (A i) N)
    filter_upwards [hAvoid,ae_restrict_mem (hMeas i)] with x hxN hxA
    rcases hMem.1 hxA with hx | ⟨_,hx⟩
    · exact Set.mem_singleton_iff.1 hx
    · exact (hxN hx).elim

open Lean in
run_cmd do
  for ax in ← collectAxioms ``exists_positive_simple_partition do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in positive simple partition"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
