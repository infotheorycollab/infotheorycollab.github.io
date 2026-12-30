import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSlotLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalDynamics
import Lean.Util.CollectAxioms

/-! The finite-horizon joint law of the fully recorded queue path. -/

noncomputable section

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Current state of a recorded history, whose newest slot is stored first. -/
def mprHistoryQueue {N : ℕ} (initial : Fin N → ℕ) : List (MprSlot N) → (Fin N → ℕ)
  | [] => initial
  | z :: _ => mprSlotNext z

/-- Finite-horizon operational law retaining all slot randomness and queue states. -/
def mprHistoryLaw {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (initial : Fin N → ℕ) : ℕ → PMF (List (MprSlot N))
  | 0 => PMF.pure []
  | n + 1 => (mprHistoryLaw C arrivals p hp initial n).bind fun h =>
      (mprSlotLaw C arrivals (PMF.pure (mprHistoryQueue initial h)) p hp).map
        (fun z => z :: h)

/-- The new slot is sampled conditionally on the recorded past. -/
theorem mprHistoryLaw_succ_tagged {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (initial : Fin N → ℕ) (n : ℕ) :
    mprHistoryLaw C arrivals p hp initial (n + 1) =
      (mprTaggedBind (mprHistoryLaw C arrivals p hp initial n)
        (fun h => mprSlotLaw C arrivals (PMF.pure (mprHistoryQueue initial h)) p hp)).map
        (fun z => z.2 :: z.1) := by
  simp only [mprHistoryLaw, mprTaggedBind, PMF.map_bind, PMF.map_comp] <;> rfl

/-- The joint law is supported on histories of the specified length. -/
theorem mprHistoryLaw_support_length {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (initial : Fin N → ℕ)
    (n : ℕ) (h : List (MprSlot N)) (hh : h ∈ (mprHistoryLaw C arrivals p hp initial n).support) :
    h.length = n := by
  induction n generalizing h with
  | zero =>
    have he : h = [] := by
      simpa only [mprHistoryLaw, PMF.mem_support_pure_iff] using hh
    simp [he]
  | succ n ih =>
    rw [mprHistoryLaw, PMF.mem_support_bind_iff] at hh
    obtain ⟨old, hold, hnew⟩ := hh
    rw [PMF.mem_support_map_iff] at hnew
    obtain ⟨z, _, rfl⟩ := hnew
    simp [ih old hold]

/-- Ordinary queue evolution from an arbitrary state. -/
def mprQueueLawFrom {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (initial : Fin N → ℕ) : ℕ → PMF (Fin N → ℕ)
  | 0 => PMF.pure initial
  | n + 1 => (mprQueueLawFrom C arrivals p hp initial n).bind (mprQueueKernel C arrivals p hp)

@[simp] theorem mprQueueLawFrom_zero {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    mprQueueLawFrom C arrivals p hp 0 n = mprQueueIterate C arrivals p hp n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mprQueueLawFrom, mprQueueIterate, ih]

/-- The terminal state of the fully recorded path has the ordinary queue law. -/
theorem mprHistoryLaw_map_queue {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (initial : Fin N → ℕ) (n : ℕ) :
    (mprHistoryLaw C arrivals p hp initial n).map (mprHistoryQueue initial) =
      mprQueueLawFrom C arrivals p hp initial n := by
  induction n with
  | zero => simp [mprHistoryLaw, mprHistoryQueue, mprQueueLawFrom, PMF.pure_map]
  | succ n ih =>
    rw [mprHistoryLaw, PMF.map_bind, mprQueueLawFrom, ← ih, PMF.bind_map]
    simp only [PMF.map_comp]
    change (_ : PMF (Fin N → ℕ)) = _
    apply congrArg (mprHistoryLaw C arrivals p hp initial n).bind
    funext h
    change (mprSlotLaw C arrivals (PMF.pure (mprHistoryQueue initial h)) p hp).map
      mprSlotNext = mprQueueKernel C arrivals p hp (mprHistoryQueue initial h)
    rw [mprSlotLaw_map_next, PMF.pure_bind]

/-- Removing the latest slots from a recorded path gives the earlier path law. -/
theorem mprHistoryLaw_map_drop {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (initial : Fin N → ℕ) (m n : ℕ) :
    (mprHistoryLaw C arrivals p hp initial (n + m)).map (List.drop m) =
      mprHistoryLaw C arrivals p hp initial n := by
  induction m with
  | zero =>
    change (mprHistoryLaw C arrivals p hp initial n).map id = _
    rw [PMF.map_id]
  | succ m ih =>
    simp only [Nat.add_succ, mprHistoryLaw, PMF.map_bind, PMF.map_comp]
    change ((mprHistoryLaw C arrivals p hp initial (n + m)).bind fun h =>
      (mprSlotLaw C arrivals (PMF.pure (mprHistoryQueue initial h)) p hp).map
        (Function.const (MprSlot N) (h.drop m))) = _
    simp only [PMF.map_const, PMF.bind_pure_comp]
    exact ih

/-- The past and the current slot, as observed in any later finite horizon,
have the tagged one-slot law. -/
theorem mprHistoryLaw_map_past_slot {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (initial : Fin N → ℕ) (n m : ℕ) :
    (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).map
      (fun h => ((h.drop m).tail, (h.drop m).headD default)) =
      mprTaggedBind (mprHistoryLaw C arrivals p hp initial n)
        (fun h => mprSlotLaw C arrivals (PMF.pure (mprHistoryQueue initial h)) p hp) := by
  let f : List (MprSlot N) → List (MprSlot N) × MprSlot N := fun h => (h.tail, h.headD default)
  change (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).map (f ∘ List.drop m) = _
  rw [← PMF.map_comp, mprHistoryLaw_map_drop, mprHistoryLaw_succ_tagged,
    PMF.map_comp]
  change (_ : PMF (List (MprSlot N) × MprSlot N)).map id = _
  simp only [PMF.map_id]

open Lean Elab Command in
run_cmd do
  for declaration in #[``mprHistoryLaw_succ_tagged, ``mprHistoryLaw_support_length,
      ``mprQueueLawFrom_zero, ``mprHistoryLaw_map_queue,
      ``mprHistoryLaw_map_drop, ``mprHistoryLaw_map_past_slot] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
