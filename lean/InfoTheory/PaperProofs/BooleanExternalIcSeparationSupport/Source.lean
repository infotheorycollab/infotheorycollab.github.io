import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.ExtInfo
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.HiddenLayers
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.LiftedLaw

/-! The zero-error source protocol of low external information (Lemma 6). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

variable (k h : ℕ)

/-- Length of the one-sided source protocol: `4kh` walk bits, `4k+1` gadget bits and one output
bit. -/
abbrev srcLen : ℕ := 4 * k * h + (4 * k + 1) + 1

/-- Lifted inputs with gadget width `q = 4k`. -/
abbrev LiftedAlice := AliceInput k h × Table (Leaf k h) (Fin (4 * k))
abbrev LiftedBob := BobInput k h × Table (Leaf k h) (Fin (4 * k))

/-- A fixed binary encoding of the gadget alphabet by `q+1 = 4k+1` bits. -/
def encGadget : GadgetInput (Fin (4 * k)) ≃ Hist (4 * k + 1) :=
  Fintype.equivOfCardEq (by rw [gadgetInput_card]; simp)

variable {k h}

/-- The label at depth `ℓ` of a full sequence, constant `false` beyond the last layer. -/
def labelAt (r : Fin h → Label k) (ℓ : ℕ) : Label k := if hℓ : ℓ < h then r ⟨ℓ, hℓ⟩ else fun _ => false

/-- The first `m` edge labels written in a transcript. -/
def readLabels {t : ℕ} (T : Hist t) (m : ℕ) : Fin m → Label k := fun ℓ j =>
  msgBit T (4 * k * ℓ + j)

variable (k h) in
/-- The leaf reached by the walk written in a transcript. -/
def readLeaf {t : ℕ} (T : Hist t) : Leaf k h := (leafPath k h).symm (readLabels T h)

variable (k h) in
/-- The gadget symbol sent after the walk. -/
def readMsg {t : ℕ} (T : Hist t) : Hist (4 * k + 1) := fun j => msgBit T (4 * k * h + j)

variable (k h) in
/-- The speaker of each round: even layers and the gadget symbol belong to Alice, odd layers and
the output bit to Bob. -/
def srcOwner (s : ℕ) : Bool :=
  if s < 4 * k * h then decide (Even (s / (4 * k))) else decide (s < 4 * k * h + (4 * k + 1))

variable (k h) in
/-- The source protocol. The parties walk down the tree, following the prescribed edge at the
hidden layers and a fresh uniform edge elsewhere; then Alice sends her gadget symbol at the leaf
reached and Bob answers with the gadget bit, which is the output. -/
def sourceProtocol : BoolProtocol (LiftedAlice k h) (LiftedBob k h) (srcLen k h) Unit
    (Fin h → Label k) (Fin h → Label k) where
  pub := ProbDist.uniform
  privA := ProbDist.uniform
  privB := ProbDist.uniform
  owner _ s _ := srcOwner k h s
  alice _ r x s T :=
    if s < 4 * k * h then
      msgBit (if s / (4 * k) = x.1.1.1 then x.1.2 (readLabels T _) else labelAt r (s / (4 * k)))
        (s % (4 * k))
    else msgBit (encGadget k (x.2 (readLeaf k h T))) (s - 4 * k * h)
  bob _ r y s T :=
    if s < 4 * k * h then
      msgBit (if s / (4 * k) = y.1.1.1 then y.1.2 (readLabels T _) else labelAt r (s / (4 * k)))
        (s % (4 * k))
    else decide (gadgetBit ((encGadget k).symm (readMsg k h T)) (y.2 (readLeaf k h T)) = 1)
  out _ T := T (Fin.last _)

/-- The transcript with walk `w`, gadget symbol `m` and output bit `b`. -/
def assemble (w : Fin h → Label k) (m : Hist (4 * k + 1)) (b : Bool) : Hist (srcLen k h) :=
  fun s => if s.1 < 4 * k * h then msgBit (labelAt w (s.1 / (4 * k))) (s.1 % (4 * k))
    else if s.1 < 4 * k * h + (4 * k + 1) then msgBit m (s.1 - 4 * k * h) else b

section Reading

variable (w : Fin h → Label k) (m : Hist (4 * k + 1)) (b : Bool)

theorem slot_lt {ℓ a s : ℕ} (hℓ : ℓ < a) (ha : 4 * k * a ≤ s) (j : Fin (4 * k)) :
    4 * k * ℓ + j < s := by
  have h1 : 4 * k * (ℓ + 1) ≤ 4 * k * a := Nat.mul_le_mul_left _ hℓ
  have h2 := j.2
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

theorem readLabels_assemble {a s : ℕ} (hs : s ≤ srcLen k h) (ha : 4 * k * a ≤ s) (hah : a ≤ h) :
    readLabels (takeBits (assemble w m b) s hs) a = takeBits w a hah := by
  funext ℓ j
  have h1 := slot_lt ℓ.2 ha j
  have h2 : 4 * k * ℓ + j < 4 * k * h := slot_lt (ℓ.2.trans_le hah) le_rfl j
  have hk : 0 < 4 * k := by have := j.2; omega
  have h3 : (4 * k * ℓ + j) / (4 * k) = ℓ := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]
  have h4 : (4 * k * ℓ + j) % (4 * k) = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have h5 : (ℓ : ℕ) < h := ℓ.2.trans_le hah
  unfold readLabels
  rw [msgBit, dite_eq_left h1]
  change assemble w m b ⟨4 * k * ℓ + j, _⟩ = _
  unfold assemble
  simp only [h2, ↓reduceIte, h3, h4, labelAt, h5, ↓reduceDIte, msgBit, j.2]
  rfl

theorem readLeaf_assemble {s : ℕ} (hs : s ≤ srcLen k h) (ha : 4 * k * h ≤ s) :
    readLeaf k h (takeBits (assemble w m b) s hs) = (leafPath k h).symm w := by
  unfold readLeaf
  rw [readLabels_assemble w m b hs ha le_rfl]
  rfl

theorem readMsg_assemble {s : ℕ} (hs : s ≤ srcLen k h) (ha : 4 * k * h + (4 * k + 1) ≤ s) :
    readMsg k h (takeBits (assemble w m b) s hs) = m := by
  funext j
  have h1 : 4 * k * h + j < s := by omega
  unfold readMsg
  rw [msgBit, dite_eq_left h1]
  change assemble w m b ⟨4 * k * h + j, _⟩ = _
  have h2 : ¬ 4 * k * h + j.1 < 4 * k * h := by omega
  have h3 : 4 * k * h + j.1 < 4 * k * h + (4 * k + 1) := by omega
  unfold assemble
  simp only [h2, h3, ↓reduceIte, Nat.add_sub_cancel_left, msgBit, j.2, ↓reduceDIte]

theorem assemble_last : assemble w m b (Fin.last _) = b := by
  have h1 : ¬ 4 * k * h + (4 * k + 1) < 4 * k * h := by omega
  unfold assemble
  simp only [Fin.val_last, h1, lt_irrefl, ↓reduceIte]

end Reading

/-- The fresh label of the speaker of layer `ℓ`. -/
def freshLabel (r : (Fin h → Label k) × (Fin h → Label k)) (ℓ : ℕ) : Label k :=
  if Even ℓ then labelAt r.1 ℓ else labelAt r.2 ℓ

/-- The walk of the source protocol. -/
def srcWalk (x : AliceInput k h) (y : BobInput k h) (r : (Fin h → Label k) × (Fin h → Label k)) :
    Fin h → Label k := histRun (pathNext x y (freshLabel r)) h

/-- The transcript of the source protocol in closed form. -/
theorem source_run (x : LiftedAlice k h) (y : LiftedBob k h)
    (c : Unit × (Fin h → Label k) × (Fin h → Label k)) :
    (sourceProtocol k h).run c x y (srcLen k h) =
      assemble (srcWalk x.1 y.1 c.2)
        (encGadget k (x.2 ((leafPath k h).symm (srcWalk x.1 y.1 c.2))))
        (decide (gadgetBit (x.2 ((leafPath k h).symm (srcWalk x.1 y.1 c.2)))
          (y.2 ((leafPath k h).symm (srcWalk x.1 y.1 c.2))) = 1)) := by
  set w := srcWalk x.1 y.1 c.2 with hw
  set m := encGadget k (x.2 ((leafPath k h).symm w)) with hm
  set b := decide (gadgetBit (x.2 ((leafPath k h).symm w)) (y.2 ((leafPath k h).symm w)) = 1)
    with hb
  refine (histRun_eq_iff _ _).mpr fun s hs => ?_
  by_cases h1 : s < 4 * k * h
  · have hk : 0 < 4 * k := by
      rcases Nat.eq_zero_or_pos (4 * k) with h0 | h0
      · rw [h0, Nat.zero_mul] at h1
        omega
      · exact h0
    have hℓ : s / (4 * k) < h := Nat.div_lt_of_lt_mul h1
    have hle : 4 * k * (s / (4 * k)) ≤ s := Nat.mul_div_le s (4 * k)
    have hread : ∀ a, a = s / (4 * k) → ∀ hah : a ≤ h,
        readLabels (takeBits (assemble w m b) s hs.le) a = takeBits w a hah :=
      fun a ha hah => readLabels_assemble w m b hs.le (ha ▸ hle) hah
    have hstep : w ⟨s / (4 * k), hℓ⟩ =
        pathNext x.1 y.1 (freshLabel c.2) (s / (4 * k)) (takeBits w (s / (4 * k)) hℓ.le) := by
      rw [hw, srcWalk, histRun_take]
      exact histRun_apply _ hℓ
    have hR : assemble w m b ⟨s, hs⟩ = msgBit (w ⟨s / (4 * k), hℓ⟩) (s % (4 * k)) := by
      simp only [assemble, h1, ↓reduceIte, labelAt, hℓ, ↓reduceDIte]
    rw [hR, hstep]
    unfold Protocol.next pathNext
    simp only [sourceProtocol, srcOwner, h1, ↓reduceIte, decide_eq_true_eq]
    by_cases he : Even (s / (4 * k))
    · have hnb : s / (4 * k) ≠ y.1.1.1 := fun e =>
        Nat.not_even_iff_odd.mpr y.1.1.2 (e ▸ he)
      rw [ite_eq_left he]
      by_cases ha : s / (4 * k) = x.1.1.1
      · rw [ite_eq_left ha, dite_eq_left ha, hread _ ha.symm x.1.1.1.2.le]
        rfl
      · rw [ite_eq_right ha, dite_eq_right ha, dite_eq_right hnb, freshLabel, ite_eq_left he]
    · have hna : s / (4 * k) ≠ x.1.1.1 := fun e => he (e ▸ x.1.1.2)
      rw [ite_eq_right he]
      by_cases ha : s / (4 * k) = y.1.1.1
      · rw [ite_eq_left ha, dite_eq_right hna, dite_eq_left ha, hread _ ha.symm y.1.1.1.2.le]
        rfl
      · rw [ite_eq_right ha, dite_eq_right hna, dite_eq_right ha, freshLabel, ite_eq_right he]
  · unfold Protocol.next
    simp only [sourceProtocol, srcOwner, h1, ↓reduceIte, decide_eq_true_eq,
      readLeaf_assemble w m b hs.le (not_lt.mp h1)]
    by_cases h2 : s < 4 * k * h + (4 * k + 1)
    · simp only [h2, ↓reduceIte, assemble, h1, hm]
    · simp only [h2, ↓reduceIte, assemble, h1,
        readMsg_assemble w m b hs.le (not_lt.mp h2)]
      rw [hm, Equiv.symm_apply_apply]

theorem source_out (x : LiftedAlice k h) (y : LiftedBob k h)
    (c : Unit × (Fin h → Label k) × (Fin h → Label k)) :
    (sourceProtocol k h).out c.1 ((sourceProtocol k h).run c x y (srcLen k h)) =
      decide (gadgetBit (x.2 ((leafPath k h).symm (srcWalk x.1 y.1 c.2)))
          (y.2 ((leafPath k h).symm (srcWalk x.1 y.1 c.2))) = 1) := by
  rw [source_run]
  exact assemble_last _ _ _

/-- Lemma 6, zero distributional error. -/
theorem source_error (η : ProbDist (AliceInput k h × BobInput k h)) :
    (sourceProtocol k h).error (plantedLaw (ι := Fin (4 * k)) η (validLeaves k h))
      (liftedFunction (validLeaves k h) (validLeaves_nonempty k h)) = 0 := by
  unfold BoolProtocol.error
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases ((plantedLaw (ι := Fin (4 * k)) η (validLeaves k h)).nonneg p.1).eq_or_lt with h0 | h0
  · simp only [ProbDist.prod, ← h0, zero_mul]
  · have hval : (leafPath k h).symm (srcWalk p.1.1.1 p.1.2.1 p.2.2) ∈
        validLeaves k h p.1.1.1 p.1.2.1 := by
      rw [mem_validLeaves, Equiv.apply_symm_apply]
      exact walk_follows _ _ _
    rw [source_out, liftedFunction_eq_of_support η (validLeaves k h) (validLeaves_nonempty k h)
      p.1 h0 hval]
    simp

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
