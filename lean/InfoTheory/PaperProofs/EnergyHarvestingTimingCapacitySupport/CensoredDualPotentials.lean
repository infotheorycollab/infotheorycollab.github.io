import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredDualCertificate
import Mathlib.LinearAlgebra.Projection

/-! The conservation and output multipliers in the censored Bellman form. -/

noncomputable section

open Classical
open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {n : ℕ}

private def conservationBasis (n i : ℕ) : Fin (n + 1) → ℝ :=
  if hi : i ≤ n then Pi.single ⟨i, by omega⟩ 1 else 0

private def outputBasis (n j : ℕ) : Fin (n + 1) → ℝ :=
  if hj : 1 ≤ j ∧ j ≤ n + 1 then Pi.single ⟨j - 1, by omega⟩ 1 else 0

private theorem conservationBasis_apply (n i : ℕ) (r : Fin (n + 1)) :
    conservationBasis n i r = if (r : ℕ) = i then 1 else 0 := by
  by_cases h : (r : ℕ) = i
  · have hi : i ≤ n := by have := r.isLt; omega
    have he : (⟨i, by omega⟩ : Fin (n + 1)) = r := Fin.ext h.symm
    simp [conservationBasis, hi, h, he]
  · by_cases hi : i ≤ n
    · have he : r ≠ (⟨i, by omega⟩ : Fin (n + 1)) := fun hz => h (congrArg Fin.val hz)
      simp [conservationBasis, hi, h, Pi.single_eq_of_ne he]
    · simp [conservationBasis, hi, h]

private theorem outputBasis_apply (n j : ℕ) (r : Fin (n + 1)) :
    outputBasis n j r = if (r : ℕ) + 1 = j then 1 else 0 := by
  by_cases h : (r : ℕ) + 1 = j
  · have hj : 1 ≤ j ∧ j ≤ n + 1 := by have := r.isLt; omega
    have he : (⟨j - 1, by omega⟩ : Fin (n + 1)) = r := Fin.ext (show j - 1 = (r : ℕ) by omega)
    simp [outputBasis, hj, h, he]
  · by_cases hj : 1 ≤ j ∧ j ≤ n + 1
    · have he : r ≠ (⟨j - 1, by omega⟩ : Fin (n + 1)) := fun hz => h (by
        have hv := congrArg Fin.val hz
        change (r : ℕ) = j - 1 at hv
        omega)
      simp [outputBasis, hj, h, Pi.single_eq_of_ne he]
    · simp [outputBasis, hj, h]

private theorem edgeEval_unitEdge (i j : ℕ) (e : Edge n) :
    edgeEval n i j (unitEdge e) = if i = (e.1.1 : ℕ) ∧ j = (e.1.2 : ℕ) then 1 else 0 := by
  by_cases h : i = (e.1.1 : ℕ) ∧ j = (e.1.2 : ℕ)
  · rcases h with ⟨rfl, rfl⟩
    have he : (e.1.1 : ℕ) < e.1.2 ∧ (e.1.2 : ℕ) ≤ n + 1 := ⟨e.2, by have := e.1.2.isLt; omega⟩
    simp [edgeEval, he, unitEdge]
  · by_cases h₀ : i < j ∧ j ≤ n + 1
    · have hne : (⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h₀.1⟩ : Edge n) ≠ e := by
        intro he
        exact h ⟨congrArg (fun a : Edge n => a.1.1.val) he, congrArg (fun a : Edge n => a.1.2.val) he⟩
      simp [edgeEval, unitEdge, h₀, h, Pi.single_eq_of_ne hne]
    · simp [edgeEval, h₀, h]

private theorem constraintEval_unitEdge (e : Edge n) :
    constraintEval q n (unitEdge e) =
      (conservationBasis n (e.1.1 : ℕ) - conservationBasis n (e.1.2 : ℕ),
        censoredWeight q n (e.1.1 : ℕ) (e.1.2 : ℕ) • outputBasis n (e.1.2 : ℕ)) := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  let e : Edge n := ⟨(i, j), hij⟩
  have hFin : i < j := hij
  have hi' : (i : ℕ) < (j : ℕ) := hij
  have hj' : (j : ℕ) ≤ n + 1 := by have := j.isLt; omega
  apply Prod.ext
  · funext r
    change conservationEval n (r : ℕ) (unitEdge e) =
      conservationBasis n (i : ℕ) r - conservationBasis n (j : ℕ) r
    simp only [conservationEval, LinearMap.sub_apply, LinearMap.sum_apply, edgeEval_unitEdge,
      conservationBasis_apply, e]
    have hrow : (∑ s ∈ Finset.Icc ((r : ℕ) + 1) (n + 1),
        if (r : ℕ) = (i : ℕ) ∧ s = (j : ℕ) then (1 : ℝ) else 0) = if (r : ℕ) = i then 1 else 0 := by
      by_cases h : (r : ℕ) = i
      · have hjmem : (j : ℕ) ∈ Finset.Icc ((r : ℕ) + 1) (n + 1) := Finset.mem_Icc.mpr ⟨by omega, hj'⟩
        simp [h, hFin, hj']
      · simp [h]
    have hcol : (∑ s ∈ Finset.range (r : ℕ), if s = (i : ℕ) ∧ (r : ℕ) = (j : ℕ) then (1 : ℝ) else 0) =
        if (r : ℕ) = j then 1 else 0 := by
      by_cases h : (r : ℕ) = j
      · have himem : (i : ℕ) ∈ Finset.range (r : ℕ) := Finset.mem_range.mpr (by omega)
        simp [h, hFin]
      · simp [h]
    rw [hrow, hcol]
  · funext r
    change outputEval q n ((r : ℕ) + 1) (unitEdge e) =
      censoredWeight q n (i : ℕ) (j : ℕ) * outputBasis n (j : ℕ) r
    simp only [outputEval, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, edgeEval_unitEdge,
      outputBasis_apply, e]
    by_cases h : (r : ℕ) + 1 = (j : ℕ)
    · have himem : (i : ℕ) ∈ Finset.range ((r : ℕ) + 1) := Finset.mem_range.mpr (by omega)
      simp [h, hFin, mul_ite]
    · simp [h]

private theorem objectiveEval_unitEdge (e : Edge n) :
    objectiveEval q n (unitEdge e) = -negMulLog (censoredWeight q n e.1.1 e.1.2) := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  have hi' : (i : ℕ) < (j : ℕ) := hij
  have hj' : (j : ℕ) ≤ n + 1 := by have := j.isLt; omega
  have hcol (t : ℕ) :
      (∑ s ∈ Finset.range t, -negMulLog (censoredWeight q n s t) *
        (if s = (i : ℕ) ∧ t = (j : ℕ) then (1 : ℝ) else 0)) =
        if t = (j : ℕ) then -negMulLog (censoredWeight q n (i : ℕ) (j : ℕ)) else 0 := by
    by_cases h : t = (j : ℕ)
    · rw [h]
      simp [mul_ite, Finset.mem_range.mpr hi']
    · simp [h]
  simp only [objectiveEval, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, edgeEval_unitEdge]
  simp_rw [hcol]
  simp [Finset.mem_Icc.mpr ⟨show 1 ≤ (j : ℕ) by omega, hj'⟩]

/-- Every finite censored dual multiplier gives the Bellman form of the edge slacks. -/
theorem exists_bellman_form_of_dual (y : (constraintEval q n).range →ₗ[ℝ] ℝ) :
    ∃ V z : ℕ → ℝ, V (n + 1) = 0 ∧ ∀ e : Edge n,
      edgeSlack q n y e = V e.1.1 - (V e.1.2 + censoredWeight q n e.1.1 e.1.2 *
        (Real.log (censoredWeight q n e.1.1 e.1.2) + z e.1.2)) := by
  let A := constraintEval q n
  obtain ⟨Q, hQ⟩ := A.range.exists_isCompl
  let y' := y.comp (A.range.projectionOnto Q hQ)
  let V (i : ℕ) := y' (conservationBasis n i, 0)
  let z (j : ℕ) := -y' (0, outputBasis n j)
  have hExtend (x : Edge n → ℝ) : y (A.rangeRestrict x) = y' (A x) := by
    change y (A.rangeRestrict x) = y (A.range.projectionOnto Q hQ (A x))
    rw [show A.range.projectionOnto Q hQ (A x) = A.rangeRestrict x from
      Submodule.projectionOnto_apply_left hQ (A.rangeRestrict x)]
  refine ⟨V, z, ?_, ?_⟩
  · have hns : ¬n + 1 ≤ n := by omega
    simp only [V, conservationBasis, dite_eq_right hns]
    change y' 0 = 0
    exact y'.map_zero
  · intro e
    let w := censoredWeight q n (e.1.1 : ℕ) (e.1.2 : ℕ)
    have hdecomp : A (unitEdge e) = (conservationBasis n (e.1.1 : ℕ), 0) -
        (conservationBasis n (e.1.2 : ℕ), 0) + w • (0, outputBasis n (e.1.2 : ℕ)) := by
      rw [show A = constraintEval q n from rfl, constraintEval_unitEdge]
      simp [w]
    change y (A.rangeRestrict (unitEdge e)) - objectiveEval q n (unitEdge e) = _
    rw [hExtend, hdecomp, map_add, map_sub, map_smul, objectiveEval_unitEdge]
    simp only [V, z, smul_eq_mul, negMulLog, w]
    ring

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``CensoredFlow.exists_bellman_form_of_dual
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "CensoredFlow.exists_bellman_form_of_dual depends on disallowed axioms: {extra}"
