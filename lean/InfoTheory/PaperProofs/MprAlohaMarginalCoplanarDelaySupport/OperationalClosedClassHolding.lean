import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import Lean.Util.CollectAxioms

/-! Holding steps in closed communicating classes of the physical queue kernel. -/

open Set Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- A finite path whose steps have positive probability. -/
abbrev MprQueueReachable {Q : Type*} (K : Q → PMF Q) : Q → Q → Prop :=
  Relation.ReflTransGen (fun x y => y ∈ (K x).support)

private theorem mpr_reachable_coordinate_le {N : ℕ} (K : (Fin N → ℕ) → PMF (Fin N → ℕ))
    (i : Fin N) (hmono : ∀ x y, y ∈ (K x).support → x i ≤ y i)
    {x y : Fin N → ℕ} (hreach : MprQueueReachable K x y) : x i ≤ y i := by
  induction hreach with
  | refl => exact le_rfl
  | tail hxy hyz hle => exact hle.trans (hmono _ _ hyz)

/-- Minimize the total on the coordinates that a supported move can all
weakly decrease. The remaining, nondecreasing coordinates are constant on
the communicating class. -/
theorem mpr_minimum_closed_class_holding {N : ℕ}
    (K : (Fin N → ℕ) → PMF (Fin N → ℕ)) (C : Set (Fin N → ℕ)) (d : Finset (Fin N))
    (hn : C.Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y ∈ (K x).support, y ∈ C)
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, MprQueueReachable K x y)
    (hmono : ∀ x y, y ∈ (K x).support → ∀ i ∈ d, x i ≤ y i)
    (hdown : ∀ x, ∃ y ∈ (K x).support, ∀ i ∉ d, y i ≤ x i) :
    ∃ x ∈ C, x ∈ (K x).support := by
  classical
  let mass := fun q : Fin N → ℕ => ∑ i ∈ Finset.univ \ d, q i
  have hex : ∃ n : ℕ, ∃ x ∈ C, mass x = n := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨mass x, x, hx, rfl⟩
  obtain ⟨x, hx, hmin⟩ := Nat.find_spec hex
  obtain ⟨y, hy, hle⟩ := hdown x
  have hyC := hclosed x hx y hy
  have hymin : mass x ≤ mass y := by
    rw [hmin]
    exact Nat.find_min' hex ⟨y, hyC, rfl⟩
  have hEq : y = x := by
    funext i
    by_cases hd : i ∈ d
    · have hyx := hcomm y hyC x hx
      exact le_antisymm (mpr_reachable_coordinate_le K i (fun a b hab => hmono a b hab i hd) hyx)
        (hmono x y hy i hd)
    · apply le_antisymm (hle i hd)
      by_contra! hs
      have hsum : mass y < mass x :=
        Finset.sum_lt_sum (fun j hj => hle j (Finset.mem_sdiff.mp hj).2)
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hd⟩, hs⟩
      exact hymin.not_gt hsum
  exact ⟨x, hx, hEq ▸ hy⟩

/-- A positive-mass arrival batch that is zero outside the coordinates with
arrivals always at least one gives a holding step in every closed class. -/
theorem mpr_queue_closed_class_holding {N : ℕ} (D : MprChannel N)
    (A : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (C : Set (Fin N → ℕ)) (d : Finset (Fin N))
    (hn : C.Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y ∈ (mprQueueKernel D A p hp x).support, y ∈ C)
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, MprQueueReachable (mprQueueKernel D A p hp) x y)
    (hmono : ∀ a ∈ A.support, ∀ i ∈ d, 1 ≤ a i)
    (a₀ : Fin N → ℕ) (ha₀ : a₀ ∈ A.support) (hz : ∀ i ∉ d, a₀ i = 0) :
    ∃ x ∈ C, x ∈ (mprQueueKernel D A p hp x).support := by
  apply mpr_minimum_closed_class_holding (mprQueueKernel D A p hp) C d hn hclosed hcomm
  · intro x y hy i hi
    unfold mprQueueKernel at hy
    obtain ⟨B, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨R, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hh := hmono a ha i hi
    unfold queueStep
    split_ifs <;> omega
  · intro x
    obtain ⟨B, hB⟩ := (mprAttemptsPMF p hp).support_nonempty
    obtain ⟨R, hR⟩ := (mprReceptionPMF D (mprTransmitSet x B)).support_nonempty
    refine ⟨queueStep x R a₀, ?_, ?_⟩
    · exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨B, hB,
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨R, hR,
          (PMF.mem_support_map_iff _ _ _).mpr ⟨a₀, ha₀, rfl⟩⟩⟩
    · intro i hi
      unfold queueStep
      simp [hz i hi]

/-- All-zero arrivals of positive mass suffice, regardless of reception ties. -/
theorem mpr_queue_closed_class_holding_of_no_arrival {N : ℕ} (D : MprChannel N)
    (A : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (C : Set (Fin N → ℕ)) (hn : C.Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y ∈ (mprQueueKernel D A p hp x).support, y ∈ C)
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, MprQueueReachable (mprQueueKernel D A p hp) x y)
    (hzero : (0 : Fin N → ℕ) ∈ A.support) :
    ∃ x ∈ C, x ∈ (mprQueueKernel D A p hp x).support :=
  mpr_queue_closed_class_holding D A p hp C ∅ hn hclosed hcomm
    (fun _ _ _ hi => False.elim (by simpa using hi)) 0 hzero (fun _ _ => rfl)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_minimum_closed_class_holding, ``mpr_queue_closed_class_holding,
      ``mpr_queue_closed_class_holding_of_no_arrival] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
