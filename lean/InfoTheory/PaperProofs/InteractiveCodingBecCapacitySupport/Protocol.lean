import Mathlib.Data.Fin.Tuple.Basic
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- The complete noiseless alternating protocol, starting with Alice. -/
structure AlternatingProtocol (X Y : Type*) (T : ℕ) where
  alice : (t : Fin T) → X → (Fin t.val → Bool) → Bool
  bob : (t : Fin T) → Y → (Fin t.val → Bool) → Bool

def AlternatingProtocol.prefix {X Y : Type*} {T : ℕ}
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) :
    (k : ℕ) → k ≤ T → Fin k → Bool
  | 0, _ => Fin.elim0
  | k + 1, h =>
    let previous := p.prefix x y k (Nat.le_of_succ_le h)
    let t : Fin T := ⟨k, Nat.lt_of_succ_le h⟩
    Fin.lastCases (if k % 2 = 0 then p.alice t x previous else p.bob t y previous) previous

def AlternatingProtocol.transcript {X Y : Type*} {T : ℕ}
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) : Fin T → Bool :=
  p.prefix x y T le_rfl

/-- A schedule takes value false for Alice and true for Bob. A local history has one
entry per previous slot, fixed to none at the party's own transmissions. -/
structure OrderedStrategy (X Y : Type*) (T N : ℕ) where
  schedule : Fin N → Bool
  alice : (t : Fin N) → X → (Fin t.val → Option Bool) → Bool
  bob : (t : Fin N) → Y → (Fin t.val → Option Bool) → Bool
  decodeAlice : X → (Fin N → Option Bool) → (Fin T → Bool)
  decodeBob : Y → (Fin N → Option Bool) → (Fin T → Bool)

/-- Each party has access to only the slots on which it was the listener. -/
def heard {N k : ℕ} (s : Fin N → Bool) (party : Bool) (hk : k ≤ N)
    (observations : Fin k → Option Bool) : Fin k → Option Bool :=
  fun i => if s (Fin.castLE hk i) = party then none else observations i

/-- The observation at a slot is none on erasure. The mask takes value true on erasure. -/
def OrderedStrategy.run {X Y : Type*} {T N : ℕ} (s : OrderedStrategy X Y T N)
    (x : X) (y : Y) (mask : Fin N → Bool) :
    (k : ℕ) → k ≤ N → Fin k → Option Bool
  | 0, _ => Fin.elim0
  | k + 1, h =>
    let hk := Nat.le_of_succ_le h
    let previous := s.run x y mask k hk
    let t : Fin N := ⟨k, Nat.lt_of_succ_le h⟩
    let bit := if s.schedule t then s.bob t y (heard s.schedule true hk previous)
      else s.alice t x (heard s.schedule false hk previous)
    Fin.lastCases (if mask t then none else some bit) previous

@[simp] theorem OrderedStrategy.run_castSucc {X Y : Type*} {T N k : ℕ}
    (s : OrderedStrategy X Y T N) (x : X) (y : Y) (mask : Fin N → Bool)
    (h : k + 1 ≤ N) (i : Fin k) :
    s.run x y mask (k + 1) h i.castSucc = s.run x y mask k (Nat.le_of_succ_le h) i := by
  rw [OrderedStrategy.run]
  exact Fin.lastCases_castSucc i

theorem OrderedStrategy.run_castLE {X Y : Type*} {T N k m : ℕ}
    (s : OrderedStrategy X Y T N) (x : X) (y : Y) (mask : Fin N → Bool)
    (hkm : k ≤ m) (hm : m ≤ N) (i : Fin k) :
    s.run x y mask m hm (Fin.castLE hkm i) = s.run x y mask k (hkm.trans hm) i := by
  induction m with
  | zero => exact Fin.elim0 (Fin.castLE hkm i)
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with he | hl
    · subst k
      rfl
    · exact (s.run_castSucc x y mask hm (Fin.castLE (Nat.le_of_lt_succ hl) i)).trans
        (ih (Nat.le_of_lt_succ hl) (Nat.le_of_succ_le hm))

def OrderedStrategy.send {X Y : Type*} {T N : ℕ} (s : OrderedStrategy X Y T N)
    (x : X) (y : Y) (t : Fin N) (prior : Fin t.val → Option Bool) : Bool :=
  if s.schedule t then s.bob t y (heard s.schedule true t.isLt.le prior)
    else s.alice t x (heard s.schedule false t.isLt.le prior)

theorem OrderedStrategy.run_last {X Y : Type*} {T N : ℕ}
    (s : OrderedStrategy X Y T N) (x : X) (y : Y) (mask : Fin N → Bool) (t : Fin N) :
    s.run x y mask (t.val + 1) t.isLt (Fin.last t.val) =
      if mask t then none else some (s.send x y t (s.run x y mask t.val t.isLt.le)) := by
  rw [OrderedStrategy.run]
  exact Fin.lastCases_last

def OrderedStrategy.outputs {X Y : Type*} {T N : ℕ} (s : OrderedStrategy X Y T N)
    (x : X) (y : Y) (mask : Fin N → Bool) : (Fin T → Bool) × (Fin T → Bool) :=
  let obs := s.run x y mask N le_rfl
  (s.decodeAlice x (heard s.schedule false le_rfl obs),
    s.decodeBob y (heard s.schedule true le_rfl obs))

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
