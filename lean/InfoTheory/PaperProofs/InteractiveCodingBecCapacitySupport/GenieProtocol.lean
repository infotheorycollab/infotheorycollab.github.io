import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Protocol

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Numbering a surviving slot by its original time preserves its speaking order. -/
abbrev Delivered {N : ℕ} (mask : Fin N → Bool) := {t : Fin N // mask t = false}

abbrev DeliveredBefore {N : ℕ} (mask : Fin N → Bool) (k : ℕ) :=
  {t : Delivered mask // t.val.val < k}

structure NoiselessStrategy (X Y : Type*) (T N : ℕ) (mask : Fin N → Bool) where
  schedule : Delivered mask → Bool
  alice : (t : Delivered mask) → X → (DeliveredBefore mask t.val.val → Bool) → Bool
  bob : (t : Delivered mask) → Y → (DeliveredBefore mask t.val.val → Bool) → Bool
  decodeAlice : X → (Delivered mask → Bool) → (Fin T → Bool)
  decodeBob : Y → (Delivered mask → Bool) → (Fin T → Bool)

def NoiselessStrategy.Follows {X Y : Type*} {T N : ℕ} {mask : Fin N → Bool}
    (p : NoiselessStrategy X Y T N mask) (x : X) (y : Y)
    (trace : Delivered mask → Bool) : Prop :=
  ∀ t, trace t = if p.schedule t then p.bob t y (fun i => trace i.val)
    else p.alice t x (fun i => trace i.val)

theorem NoiselessStrategy.trace_unique {X Y : Type*} {T N : ℕ} {mask : Fin N → Bool}
    (p : NoiselessStrategy X Y T N mask) (x : X) (y : Y)
    {trace other : Delivered mask → Bool} (ht : p.Follows x y trace)
    (ho : p.Follows x y other) : trace = other := by
  funext t
  have h (k : ℕ) : ∀ t : Delivered mask, t.val.val = k → trace t = other t := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t hk
      have eq : (fun i : DeliveredBefore mask t.val.val => trace i.val) =
          fun i => other i.val := by
        funext i
        apply ih i.val.val.val _ i.val rfl
        exact hk ▸ i.property
      rw [ht t, ho t, eq]
  exact h t.val.val t rfl

private def insertErasures {N k : ℕ} (mask : Fin N → Bool) (hk : k ≤ N)
    (bits : DeliveredBefore mask k → Bool) (i : Fin k) : Option Bool :=
  if h : mask (Fin.castLE hk i) = false then
    some (bits ⟨⟨Fin.castLE hk i, h⟩, i.isLt⟩)
  else none

/-- With the mask and coin tapes fixed, make each surviving transmission a function
of the speaker's input and the previous surviving messages. -/
def OrderedStrategy.noiseless {X Y : Type*} {T N : ℕ} (s : OrderedStrategy X Y T N)
    (mask : Fin N → Bool) : NoiselessStrategy X Y T N mask where
  schedule t := s.schedule t.val
  alice t x bits := s.alice t.val x
    (heard s.schedule false t.val.isLt.le (insertErasures mask t.val.isLt.le bits))
  bob t y bits := s.bob t.val y
    (heard s.schedule true t.val.isLt.le (insertErasures mask t.val.isLt.le bits))
  decodeAlice x bits := s.decodeAlice x
    (heard s.schedule false le_rfl (insertErasures mask le_rfl (fun i => bits i.val)))
  decodeBob y bits := s.decodeBob y
    (heard s.schedule true le_rfl (insertErasures mask le_rfl (fun i => bits i.val)))

private def survivingTrace {X Y : Type*} {T N : ℕ} (s : OrderedStrategy X Y T N)
    (x : X) (y : Y) (mask : Fin N → Bool) (t : Delivered mask) : Bool :=
  (s.run x y mask N le_rfl t.val).getD false

private theorem insertErasures_trace {X Y : Type*} {T N k : ℕ} (s : OrderedStrategy X Y T N)
    (x : X) (y : Y) (mask : Fin N → Bool) (hk : k ≤ N) :
    insertErasures mask hk (fun i => survivingTrace s x y mask i.val) = s.run x y mask k hk := by
  funext i
  let t := Fin.castLE hk i
  have h := s.run_castLE x y mask (Nat.succ_le_of_lt t.isLt) le_rfl (Fin.last t.val)
  have efull : s.run x y mask N le_rfl t =
      if mask t then none else some (s.send x y t (s.run x y mask t.val t.isLt.le)) := by
    exact h.trans (s.run_last x y mask t)
  have eprior : s.run x y mask k hk i = s.run x y mask N le_rfl t :=
    (s.run_castLE x y mask hk le_rfl i).symm
  rw [eprior, efull]
  cases hm : mask t <;> simp [insertErasures, survivingTrace, ← show t = Fin.castLE hk i from rfl, hm, efull]

/-- The induced noiseless protocol and the fixed-mask simulation have the same
surviving transcript and the same two decoded outputs, on every input pair. -/
theorem fixed_mask_simulation {X Y : Type*} {T N : ℕ} (s : OrderedStrategy X Y T N)
    (mask : Fin N → Bool) (x : X) (y : Y) :
    ∃ trace : Delivered mask → Bool, (s.noiseless mask).Follows x y trace ∧
      ((s.noiseless mask).decodeAlice x trace, (s.noiseless mask).decodeBob y trace) =
        s.outputs x y mask := by
  refine ⟨survivingTrace s x y mask, ?_, ?_⟩
  · intro t
    have h := s.run_castLE x y mask t.val.isLt le_rfl (Fin.last t.val.val)
    change s.run x y mask N le_rfl t.val = _ at h
    conv_lhs => rw [survivingTrace, h, s.run_last, t.property]
    simp only [OrderedStrategy.noiseless, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    rw [insertErasures_trace]
    rfl
  · simp only [OrderedStrategy.noiseless, OrderedStrategy.outputs, insertErasures_trace]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
