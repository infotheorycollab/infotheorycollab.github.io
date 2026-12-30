import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.GenieProtocol
import Mathlib.Data.Set.Prod

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

def NoiselessStrategy.transcript {X Y : Type*} {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy X Y T N mask) (x : X) (y : Y) (t : Delivered mask) : Bool :=
  if s.schedule t then s.bob t y (fun i => s.transcript x y i.val)
  else s.alice t x (fun i => s.transcript x y i.val)
termination_by t.val.val
decreasing_by all_goals exact i.property

theorem NoiselessStrategy.transcript_follows {X Y : Type*} {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy X Y T N mask) (x : X) (y : Y) :
    s.Follows x y (s.transcript x y) := fun t => by rw [NoiselessStrategy.transcript]

/-- Fixing a prefix constrains only the input of the scheduled speaker at each
slot in that prefix. -/
theorem NoiselessStrategy.prefix_rectangle {X Y : Type*} {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy X Y T N mask) {k : ℕ} (bits : DeliveredBefore mask k → Bool) :
    ∃ A : Set X, ∃ B : Set Y,
      {xy : X × Y | ∀ i : DeliveredBefore mask k, s.transcript xy.1 xy.2 i.val = bits i} =
        A ×ˢ B := by
  let A := {x : X | ∀ t : DeliveredBefore mask k, s.schedule t.val = false →
    s.alice t.val x (fun i => bits ⟨i.val, i.property.trans t.property⟩) = bits t}
  let B := {y : Y | ∀ t : DeliveredBefore mask k, s.schedule t.val = true →
    s.bob t.val y (fun i => bits ⟨i.val, i.property.trans t.property⟩) = bits t}
  refine ⟨A, B, ?_⟩
  ext xy
  rcases xy with ⟨x, y⟩
  change (∀ t : DeliveredBefore mask k, s.transcript x y t.val = bits t) ↔ x ∈ A ∧ y ∈ B
  constructor
  · intro h
    have step (t : DeliveredBefore mask k) :=
      (s.transcript_follows x y t.val).symm.trans (h t)
    have prior (t : DeliveredBefore mask k) :
        (fun i : DeliveredBefore mask t.val.val.val => s.transcript x y i.val) =
          (fun i => bits ⟨i.val, i.property.trans t.property⟩) :=
      funext fun i => h ⟨i.val, i.property.trans t.property⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simpa only [ht, Bool.false_eq_true, ↓reduceIte, prior] using step t
    · simpa only [ht, ↓reduceIte, prior] using step t
  · rintro ⟨hA, hB⟩ t
    have key (j : ℕ) : ∀ t : DeliveredBefore mask k, t.val.val.val = j →
        s.transcript x y t.val = bits t := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro t h
        have hprior (i : DeliveredBefore mask t.val.val.val) :
            s.transcript x y i.val = bits ⟨i.val, i.property.trans t.property⟩ :=
          ih i.val.val.val (h ▸ i.property) ⟨i.val, i.property.trans t.property⟩ rfl
        rw [s.transcript_follows x y t.val]
        cases hs : s.schedule t.val
        · simpa only [hs, Bool.false_eq_true, ↓reduceIte, funext hprior] using hA t hs
        · simpa only [hs, ↓reduceIte, funext hprior] using hB t hs
    exact key _ t rfl

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
