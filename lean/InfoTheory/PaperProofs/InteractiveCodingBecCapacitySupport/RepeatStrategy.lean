import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.BlockIndex
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Protocol

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

def listenerCoin {N : ℕ} (s a b : Fin N → Bool) (t : Fin N) : Bool :=
  if s t then a t else b t

def effectiveMask {N k : ℕ} (s a b : Fin N → Bool) (e : Fin (N * k) → Bool) (t : Fin N) : Bool :=
  allErased (fun i => e (blockSlot t i)) || listenerCoin s a b t

noncomputable def compressPrior {N k : ℕ} (t : Fin (N * k)) (tape : Fin N → Bool)
    (hist : Fin t.val → Option Bool) (i : Fin (slotBlock t).val) : Option Bool :=
  let j : Fin N := Fin.castLE (slotBlock t).isLt.le i
  readCopies (tape j) (fun l => hist ⟨(blockSlot j l).val, blockSlot_before t j l i.isLt⟩)

noncomputable def compressAll {N k : ℕ} (tape : Fin N → Bool)
    (hist : Fin (N * k) → Option Bool) (i : Fin N) : Option Bool :=
  readCopies (tape i) (fun l => hist (blockSlot i l))

/-- Each slot in a repetition block uses only the completed blocks in its
listener history. Additional discards are selected on the listener's own tape. -/
noncomputable def OrderedStrategy.repeatStrategy {X Y : Type*} {T N k : ℕ}
    (s : OrderedStrategy X Y T N) (a b : Fin N → Bool) : OrderedStrategy X Y T (N * k) where
  schedule t := s.schedule (slotBlock t)
  alice t x hist := s.alice (slotBlock t) x (compressPrior t a hist)
  bob t y hist := s.bob (slotBlock t) y (compressPrior t b hist)
  decodeAlice x hist := s.decodeAlice x (compressAll a hist)
  decodeBob y hist := s.decodeBob y (compressAll b hist)

theorem OrderedStrategy.observation {X Y : Type*} {T N k : ℕ}
    (s : OrderedStrategy X Y T N) (x : X) (y : Y) (e : Fin N → Bool)
    (hk : k ≤ N) (i : Fin k) :
    s.run x y e k hk i =
      let t : Fin N := Fin.castLE hk i
      if e t then none else some (s.send x y t (s.run x y e t.val t.isLt.le)) := by
  exact (s.run_castLE x y e i.isLt hk (Fin.last i.val)).trans
    (s.run_last x y e (Fin.castLE hk i))

private theorem combine_copies {N k : ℕ} (s a b : Fin N → Bool) (e : Fin (N * k) → Bool)
    (bit : Fin N → Bool) (i : Fin N) (party : Bool) :
    readCopies ((if party then b else a) i)
        (fun l => if s i = party then none else
          if e (blockSlot i l) then none else some (bit i)) =
      if s i = party then none else
        if effectiveMask s a b e i then none else some (bit i) := by
  by_cases h : s i = party
  · simp [h]
  · rw [if_neg h]
    simp only [h, ↓reduceIte]
    rw [readCopies_repeated]
    cases hs : s i <;> cases party <;> simp_all [listenerCoin, effectiveMask]

/-- Repetition and receiver-local thinning preserve the two decoded outputs
pointwise when the virtual channel uses the collapsed erasure mask. -/
theorem OrderedStrategy.repeat_outputs {X Y : Type*} {T N k : ℕ}
    (s : OrderedStrategy X Y T N) (x : X) (y : Y) (a b : Fin N → Bool)
    (e : Fin (N * k) → Bool) :
    (s.repeatStrategy a b).outputs x y e = s.outputs x y (effectiveMask s.schedule a b e) := by
  let virtual := effectiveMask s.schedule a b e
  let bit (i : Fin N) := s.send x y i (s.run x y virtual i.val i.isLt.le)
  let real := s.repeatStrategy (k := k) a b
  have hreal (j : Fin (N * k)) :
      real.run x y e (N * k) le_rfl j = if e j then none else some (bit (slotBlock j)) := by
    have step (m : ℕ) : ∀ j : Fin (N * k), j.val = m →
        real.run x y e (N * k) le_rfl j = if e j then none else some (bit (slotBlock j)) := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro j hj
        rw [real.observation x y e le_rfl j]
        have hprior (party : Bool) :
            compressPrior j (if party then b else a)
              (heard real.schedule party j.isLt.le (real.run x y e j.val j.isLt.le)) =
            heard s.schedule party (slotBlock j).isLt.le
              (s.run x y virtual (slotBlock j).val (slotBlock j).isLt.le) := by
          funext i
          let t : Fin N := Fin.castLE (slotBlock j).isLt.le i
          have hp (l : Fin k) :
              real.run x y e j.val j.isLt.le ⟨(blockSlot t l).val, blockSlot_before j t l i.isLt⟩ =
                if e (blockSlot t l) then none else some (bit t) := by
            rw [← real.run_castLE x y e j.isLt.le le_rfl]
            have hbefore := blockSlot_before j t l (k := k) i.isLt
            exact (ih _ (hj ▸ hbefore) _ rfl).trans (by
              change (if e (blockSlot t l) then none else some (bit (slotBlock (blockSlot t l)))) = _
              rw [slotBlock_blockSlot])
          have he (l : Fin k) :
              heard real.schedule party j.isLt.le (real.run x y e j.val j.isLt.le)
                  ⟨(blockSlot t l).val, blockSlot_before j t l i.isLt⟩ =
                if s.schedule t = party then none else
                  if e (blockSlot t l) then none else some (bit t) := by
            unfold heard
            rw [hp]
            have hh : real.schedule (blockSlot t l) = s.schedule t :=
              congrArg s.schedule (slotBlock_blockSlot t l)
            change (if real.schedule (blockSlot t l) = party then none else _) = _
            rw [hh]
          change readCopies ((if party then b else a) t)
            (fun l => heard real.schedule party j.isLt.le (real.run x y e j.val j.isLt.le)
              ⟨(blockSlot t l).val, blockSlot_before j t l i.isLt⟩) = _
          rw [funext he]
          rw [combine_copies s.schedule a b e bit t party]
          unfold heard
          rw [s.observation x y virtual (slotBlock j).isLt.le i]
        have hsend : real.send x y j (real.run x y e j.val j.isLt.le) =
            bit (slotBlock j) := by
          unfold OrderedStrategy.send bit
          have ha := hprior false
          have hb := hprior true
          change compressPrior j a _ = _ at ha
          change compressPrior j b _ = _ at hb
          change (if s.schedule (slotBlock j) then s.bob _ y _ else s.alice _ x _) = _
          rw [hb, ha]
          rfl
        change (if e j then none else some (real.send x y j (real.run x y e j.val j.isLt.le))) = _
        rw [hsend]
    exact step j.val j rfl
  have hall (party : Bool) :
      compressAll (if party then b else a)
        (heard real.schedule party le_rfl (real.run x y e (N * k) le_rfl)) =
      heard s.schedule party le_rfl (s.run x y virtual N le_rfl) := by
    funext i
    unfold compressAll heard
    simp only [Fin.castLE_refl, show real.schedule = fun j => s.schedule (slotBlock j) from rfl,
      slotBlock_blockSlot, hreal]
    rw [combine_copies s.schedule a b e bit i party]
    rw [s.observation x y virtual le_rfl i]
    rfl
  change real.outputs x y e = s.outputs x y virtual
  unfold OrderedStrategy.outputs
  exact Prod.ext (congrArg (s.decodeAlice x) (hall false)) (congrArg (s.decodeBob y) (hall true))

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
