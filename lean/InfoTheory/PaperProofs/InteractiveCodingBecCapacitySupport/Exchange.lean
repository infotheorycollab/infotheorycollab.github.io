import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreePath
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

def exchange (m : ℕ) : AlternatingProtocol (Fin m → Bool) (Fin m → Bool) (2 * m) where
  alice t x _ := x ⟨t.val / 2, by omega⟩
  bob t y _ := y ⟨t.val / 2, by omega⟩

def evenSlot {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by omega⟩

def oddSlot {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩

@[simp] theorem exchange_even {m : ℕ} (x y : Fin m → Bool) (i : Fin m) :
    (exchange m).transcript x y (evenSlot i) = x i := by
  rw [AlternatingProtocol.transcript_step]
  have h : (2 * i.val) % 2 = 0 := by omega
  simp only [evenSlot, h, ↓reduceIte, exchange]
  congr 1
  apply Fin.ext
  change (2 * i.val) / 2 = i.val
  omega

@[simp] theorem exchange_odd {m : ℕ} (x y : Fin m → Bool) (i : Fin m) :
    (exchange m).transcript x y (oddSlot i) = y i := by
  rw [AlternatingProtocol.transcript_step]
  have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
  simp only [oddSlot, h, ↓reduceIte, exchange]
  congr 1
  apply Fin.ext
  change (2 * i.val + 1) / 2 = i.val
  omega

abbrev Audible {N : ℕ} (schedule mask : Fin N → Bool) (party : Bool) :=
  {i : Fin N // schedule i ≠ party ∧ mask i = false}

private theorem zero_or_some {X Y : Type*} {T N : ℕ}
    (s : OrderedStrategy X Y T N) (x : X) (y : Y) (e : Fin N → Bool) (i : Fin N) :
    if e i then s.run x y e N le_rfl i = none
    else s.run x y e N le_rfl i = some ((s.run x y e N le_rfl i).getD false) := by
  have h := s.run_castLE x y e i.isLt le_rfl (Fin.last i.val)
  change s.run x y e N le_rfl i = _ at h
  rw [s.run_last x y e i] at h
  rw [h]
  cases e i <;> rfl

private theorem audible_determines {X Y : Type*} {T N : ℕ} (s : OrderedStrategy X Y T N)
    (x x' : X) (y y' : Y) (e : Fin N → Bool) (party : Bool)
    (h : ∀ i : Audible s.schedule e party,
      (s.run x y e N le_rfl i.val).getD false = (s.run x' y' e N le_rfl i.val).getD false) :
    heard s.schedule party le_rfl (s.run x y e N le_rfl) =
      heard s.schedule party le_rfl (s.run x' y' e N le_rfl) := by
  funext i
  by_cases hi : s.schedule i = party
  · simp [heard, hi]
  · have ha := zero_or_some s x y e i
    have hb := zero_or_some s x' y' e i
    simp only [heard, Fin.castLE_refl, hi, ↓reduceIte]
    cases he : e i
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at ha hb
      exact ha.trans ((congrArg some (h ⟨i, hi, he⟩)).trans hb.symm)
    · simp only [he, ↓reduceIte] at ha hb
      exact ha.trans hb.symm

/-- For fixed Bob input, the correctly decoded Alice inputs inject into the
Boolean words on Bob's unerased listening slots. -/
theorem exchange_alice_count {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N)
    (y : Fin m → Bool) (e : Fin N → Bool) :
    Fintype.card {x : Fin m → Bool // (s.outputs x y e).2 = (exchange m).transcript x y}
      ≤ 2 ^ Fintype.card (Audible s.schedule e true) := by
  classical
  let good := {x : Fin m → Bool // (s.outputs x y e).2 = (exchange m).transcript x y}
  let f (x : good) (i : Audible s.schedule e true) :=
    (s.run x.val y e N le_rfl i.val).getD false
  have hf : Function.Injective f := by
    intro x x' eq
    have hh := audible_determines s x.val x'.val y y e true (congrFun eq)
    have hz := x.property.symm.trans ((congrArg (s.decodeBob y) hh).trans x'.property)
    apply Subtype.ext
    funext i
    simpa using congrFun hz (evenSlot i)
  simpa [good, Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem exchange_bob_count {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N)
    (x : Fin m → Bool) (e : Fin N → Bool) :
    Fintype.card {y : Fin m → Bool // (s.outputs x y e).1 = (exchange m).transcript x y}
      ≤ 2 ^ Fintype.card (Audible s.schedule e false) := by
  classical
  let good := {y : Fin m → Bool // (s.outputs x y e).1 = (exchange m).transcript x y}
  let f (y : good) (i : Audible s.schedule e false) :=
    (s.run x y.val e N le_rfl i.val).getD false
  have hf : Function.Injective f := by
    intro y y' eq
    have hh := audible_determines s x x y.val y'.val e false (congrFun eq)
    have hz := y.property.symm.trans ((congrArg (s.decodeAlice x) hh).trans y'.property)
    apply Subtype.ext
    funext i
    simpa using congrFun hz (oddSlot i)
  simpa [good, Fintype.card_fun] using Fintype.card_le_of_injective f hf

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
