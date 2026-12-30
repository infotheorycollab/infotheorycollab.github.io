import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalFiniteHistory
import Lean.Util.CollectAxioms

/-! Real-valued, pathwise queue balance on the support of the recorded path. -/

noncomputable section

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The queue vector at the (n)-th time of a path of horizon (L). -/
def mprRecordedQueue {N : ℕ} (initial : Fin N → ℕ) (L n : ℕ)
    (h : List (MprSlot N)) : Fin N → ℕ :=
  mprHistoryQueue initial (h.drop (L - n))

/-- The recorded slot following queue vector (n). -/
def mprRecordedSlot {N : ℕ} (L n : ℕ) (h : List (MprSlot N)) : MprSlot N :=
  (h.drop (L - (n + 1))).headD default

private theorem mprSlotLaw_support_receive {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (z : MprSlot N)
    (hz : z ∈ (mprSlotLaw C arrivals π p hp).support) (i : Fin N)
    (hi : i ∈ mprSlotReceive z) : 0 < mprSlotQueue z i := by
  obtain ⟨⟨⟨Q, B⟩, R⟩, A⟩ := z
  have hR : R ∈ (mprReceptionPMF C (mprTransmitSet Q B)).support := by
    rw [PMF.mem_support_iff] at hz ⊢
    exact fun hzero => hz (by simp [mprSlotLaw, hzero])
  exact ((mem_mprTransmitSet Q B i).mp (mprReceptionPMF_support C _ _ hR hi)).1

/-- On every live path the recorded state at time zero is the prescribed start. -/
theorem mprRecordedQueue_zero {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (initial : Fin N → ℕ) (L : ℕ)
    (h : List (MprSlot N)) (hh : h ∈ (mprHistoryLaw C arrivals p hp initial L).support) :
    mprRecordedQueue initial L 0 h = initial := by
  simp only [mprRecordedQueue, Nat.sub_zero,
    ← mprHistoryLaw_support_length C arrivals p hp initial L h hh,
    List.drop_length, mprHistoryQueue]

/-- Every actual update obeys the real queue conservation law, with no
truncation error when the receiver records a departure. -/
theorem mprRecordedQueue_succ {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (initial : Fin N → ℕ) (L n : ℕ)
    (hn : n < L) (h : List (MprSlot N))
    (hh : h ∈ (mprHistoryLaw C arrivals p hp initial L).support) (i : Fin N) :
    (mprRecordedQueue initial L (n+1) h i : ℝ) =
      (mprRecordedQueue initial L n h i : ℝ) +
        (mprSlotArrival (mprRecordedSlot L n h) i : ℝ) -
          (if i ∈ mprSlotReceive (mprRecordedSlot L n h) then 1 else 0) := by
  let m := L - (n + 1)
  have hL : n + 1 + m = L := by
    dsimp only [m]
    omega
  let a := (h.drop m).tail
  let z := (h.drop m).headD default
  let g (l : List (MprSlot N)) := ((l.drop m).tail, (l.drop m).headD default)
  have hmapped : (a,z) ∈ ((mprHistoryLaw C arrivals p hp initial L).map g).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨h, hh, rfl⟩
  rw [← hL] at hmapped
  simp only [g] at hmapped
  rw [mprHistoryLaw_map_past_slot, PMF.mem_support_iff, mprTaggedBind_apply] at hmapped
  have hz : z ∈ (mprSlotLaw C arrivals
      (PMF.pure (mprHistoryQueue initial a)) p hp).support := by
    rw [PMF.mem_support_iff]
    exact right_ne_zero_of_mul hmapped
  have hqueue := mprSlotLaw_pure_support_queue C arrivals p hp _ z hz
  have hbefore : mprRecordedQueue initial L n h = mprSlotQueue z := by
    have hd : L - n = m + 1 := by
      dsimp only [m]
      omega
    rw [mprRecordedQueue, hd, List.drop_add_one_eq_tail_drop]
    change mprHistoryQueue initial a = mprSlotQueue z
    exact hqueue.symm
  have hafter : mprRecordedQueue initial L (n + 1) h = mprSlotNext z := by
    have hlong := mprHistoryLaw_support_length C arrivals p hp initial L h hh
    have hnonempty : h.drop m ≠ [] := by
      intro hempty
      have hl := congrArg List.length hempty
      simp only [List.length_drop, List.length_nil, hlong, m] at hl
      omega
    change mprHistoryQueue initial (h.drop m) = mprSlotNext ((h.drop m).headD default)
    cases he : h.drop m with
    | nil => exact (hnonempty he).elim
    | cons => rfl
  rw [hbefore, hafter]
  change ((queueStep (mprSlotQueue z) (mprSlotReceive z) (mprSlotArrival z) i : ℕ) : ℝ) = _
  change _ = (mprSlotQueue z i : ℝ) + mprSlotArrival z i -
    (if i ∈ mprSlotReceive z then 1 else 0)
  by_cases hi : i ∈ mprSlotReceive z
  · have hpositive := mprSlotLaw_support_receive C arrivals _ p hp z hz i hi
    rw [queueStep, if_pos hi, if_pos hi, Nat.cast_add,
      Nat.cast_sub hpositive]
    push_cast
    ring
  · simp [queueStep, hi]

/-- A path's realized backlog cannot grow by more than its accumulated arrivals. -/
theorem mprRecordedQueue_le_arrivals {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (initial : Fin N → ℕ) (L n : ℕ)
    (hn : n ≤ L) (h : List (MprSlot N))
    (hh : h ∈ (mprHistoryLaw C arrivals p hp initial L).support) (i : Fin N) :
    (mprRecordedQueue initial L n h i : ℝ) ≤ (initial i : ℝ) +
      ∑ k ∈ Finset.range n, (mprSlotArrival (mprRecordedSlot L k h) i : ℝ) := by
  induction n with
  | zero => simp [mprRecordedQueue_zero C arrivals p hp initial L h hh]
  | succ n ih =>
    have hstep := mprRecordedQueue_succ C arrivals p hp initial L n hn h hh i
    rw [hstep, Finset.sum_range_succ]
    have hind := ih (Nat.le_of_succ_le hn)
    have hnonneg : 0 ≤ (if i ∈ mprSlotReceive (mprRecordedSlot L n h) then (1 : ℝ) else 0) := by
      split <;> norm_num
    linarith only [hind, hnonneg]

open Lean Elab Command in
run_cmd do
  for n in #[``mprRecordedQueue_zero, ``mprRecordedQueue_succ, ``mprRecordedQueue_le_arrivals] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
