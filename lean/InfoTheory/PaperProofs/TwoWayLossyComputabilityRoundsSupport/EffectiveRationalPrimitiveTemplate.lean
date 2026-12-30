import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalPrimitiveTape
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeTemplate
import Mathlib.Data.Fintype.Sigma

/-! # Timed request emission for the constant-size rational arithmetic LPs -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalPrimitiveTemplate

open StateTransition Turing TimedTransducer

/-- The two variable fields are the signed canonical rational operand words. -/
def operands (left right : List Bool) : Bool → List Bool
  | false => left
  | true => right

private def piece : RationalPrimitiveField → TapeTemplate.Piece Bool
  | .zero => .literal (encodeRational 0)
  | .one => .literal (encodeRational 1)
  | .negOne => .literal (encodeRational (-1))
  | .left => .copy false
  | .negLeft => .copyNegated false
  | .right => .copy true
  | .negRight => .copyNegated true

/-- One literal dimension header and the fourteen coefficient and right-hand-side fields. -/
def template (op : AtanhOperation) (rightIsZero : Bool) : List (TapeTemplate.Piece Bool) :=
  .literal (encodeSizedNat 2 ++ encodeSizedNat 4) ::
    (rationalPrimitiveLPFields op rightIsZero).map piece

@[simp] theorem template_length (op : AtanhOperation) (rightIsZero : Bool) :
    (template op rightIsZero).length = 15 := by
  simp [template, rationalPrimitiveLPFields_length]

private theorem negateWord_eq (bits : List Bool) :
    TapeTemplate.negateWord bits = negateEncodedRationalWord bits := by
  rcases bits with _ | ⟨sign, _ | ⟨flag, tail⟩⟩
  · rfl
  · cases sign <;> rfl
  · cases sign <;> cases flag <;> rfl

private theorem piece_output (left right : List Bool) (f : RationalPrimitiveField) :
    (piece f).output (operands left right) = f.word left right := by
  cases f <;> simp [piece, TapeTemplate.Piece.copy, TapeTemplate.Piece.copyNegated,
    TapeTemplate.Piece.output, RationalPrimitiveField.word, operands, negateWord_eq]

theorem output_eq (op : AtanhOperation) (left right : List Bool) :
    TapeTemplate.output (template op (encodedRationalWordIsZero right)) (operands left right) =
      rationalPrimitiveLPTape op left right := by
  simp only [TapeTemplate.output, template, rationalPrimitiveLPTape, List.flatMap_cons, List.flatMap_map]
  exact congrArg (fun bits => (encodeSizedNat 2 ++ encodeSizedNat 4) ++ bits)
    (List.flatMap_congr (fun field _ => piece_output left right field))

abbrev Label (op : AtanhOperation) :=
  Unit ⊕ (Σ flag : Bool, TapeTemplate.Label (template op flag).length)

abbrev Storage := TapeTemplate.Track Bool
abbrev Code (op : AtanhOperation) := TM2.Stmt (fun _ : Storage => Bool) (Label op) TapeTemplate.Local

private def relabel {Λ Λ' : Type} (f : Λ → Λ') :
    TM2.Stmt (fun _ : Storage => Bool) Λ TapeTemplate.Local →
      TM2.Stmt (fun _ : Storage => Bool) Λ' TapeTemplate.Local
  | .push k val next => .push k val (relabel f next)
  | .peek k val next => .peek k val (relabel f next)
  | .pop k val next => .pop k val (relabel f next)
  | .load val next => .load val (relabel f next)
  | .branch test left right => .branch test (relabel f left) (relabel f right)
  | .goto next => .goto (f ∘ next)
  | .halt => .halt

private def startTemplate (op : AtanhOperation) (flag : Bool) : Code op :=
  .load (fun _ => (none, false)) (.goto (fun _ => .inr ⟨flag, (TapeTemplate.machine (template op flag)).main⟩))

/-- Read the numerator-length flag and restore the sign before choosing the template. -/
private def inspect (op : AtanhOperation) : Code op :=
  .pop (.inl true) (fun _ sign => (sign, false))
    (.peek (.inl true) (fun state flag => (state.1, flag == some false))
      (.branch (fun state => state.1.isSome)
        (.push (.inl true) (fun state => state.1.getD false)
          (.branch Prod.snd (startTemplate op true) (startTemplate op false)))
        (startTemplate op false)))

/-- A fixed finite-stack machine for each rational operation. The initial control
transition selects its LP template by reading the second bit of the right word. -/
def machine (op : AtanhOperation) : FinTM2 where
  K := Storage
  k₀ := TapeTemplate.outputTape
  k₁ := TapeTemplate.outputTape
  Γ := fun _ => Bool
  Λ := Label op
  main := .inl ()
  σ := TapeTemplate.Local
  initialState := (none, false)
  m
    | .inl _ => inspect op
    | .inr ⟨flag, label⟩ =>
      relabel (fun l => .inr ⟨flag, l⟩) ((TapeTemplate.machine (template op flag)).m label)

theorem finiteAlphabet (op : AtanhOperation) (k : (machine op).K) :
    Finite ((machine op).Γ k) :=
  inferInstanceAs (Finite Bool)

private def relabelCfg {Λ Λ' : Type} (f : Λ → Λ')
    (c : TM2.Cfg (fun _ : Storage => Bool) Λ TapeTemplate.Local) :
    TM2.Cfg (fun _ : Storage => Bool) Λ' TapeTemplate.Local :=
  ⟨c.l.map f, c.var, c.stk⟩

private def embed (op : AtanhOperation) (flag : Bool) (c : (TapeTemplate.machine (template op flag)).Cfg) :
    (machine op).Cfg :=
  relabelCfg (fun label => .inr ⟨flag, label⟩) c

/-- Start with both canonical operand tapes loaded and all work tapes empty. -/
def initial (op : AtanhOperation) (left right : List Bool) : (machine op).Cfg where
  l := some (.inl ())
  var := (none, false)
  stk := (TapeTemplate.initial (template op false) (operands left right)).stk

/-- Halt with both operand tapes restored and the request on the output tape. -/
def finished (op : AtanhOperation) (left right out : List Bool) : (machine op).Cfg :=
  embed op false (TapeTemplate.finished (template op false) (operands left right) out)

@[simp] theorem initial_operand (op : AtanhOperation) (left right : List Bool) (field : Bool) :
    (initial op left right).stk (.inl field) = operands left right field := rfl

@[simp] theorem finished_operand (op : AtanhOperation) (left right out : List Bool) (field : Bool) :
    (finished op left right out).stk (.inl field) = operands left right field := rfl

@[simp] theorem finished_output (op : AtanhOperation) (left right out : List Bool) :
    (finished op left right out).stk TapeTemplate.outputTape = out := rfl

private theorem embed_finished (op : AtanhOperation) (flag : Bool) (left right out : List Bool) :
    embed op flag (TapeTemplate.finished (template op flag) (operands left right) out) =
      finished op left right out := by
  cases flag <;> rfl

private theorem stepAux_relabel {Λ Λ' : Type} (f : Λ → Λ')
    (code : TM2.Stmt (fun _ : Storage => Bool) Λ TapeTemplate.Local)
    (state : TapeTemplate.Local) (storage : Storage → List Bool) :
    TM2.stepAux (relabel f code) state storage = relabelCfg f (TM2.stepAux code state storage) := by
  induction code generalizing state storage with
  | push k val next ih => exact ih _ _
  | peek k val next ih => exact ih _ _
  | pop k val next ih => exact ih _ _
  | load val next ih => exact ih _ _
  | branch check left right ihLeft ihRight =>
    cases h : check state <;> simp [relabel, TM2.stepAux, h, ihLeft, ihRight]
  | goto label => rfl
  | halt => rfl

private theorem step_embed (op : AtanhOperation) (flag : Bool)
    {a b : (TapeTemplate.machine (template op flag)).Cfg}
    (h : (TapeTemplate.machine (template op flag)).step a = some b) :
    (machine op).step (embed op flag a) = some (embed op flag b) := by
  rcases a with ⟨label, state, storage⟩
  cases label with
  | none => simp at h
  | some label =>
    simp at h
    have hb := Option.some.inj h
    subst b
    exact congrArg some (stepAux_relabel (fun l => (Sum.inr ⟨flag, l⟩ : Label op))
      ((TapeTemplate.machine (template op flag)).m label) state storage)

private theorem iterate_embed (op : AtanhOperation) (flag : Bool) (n : ℕ)
    {a b : (TapeTemplate.machine (template op flag)).Cfg}
    (h : (flip bind (TapeTemplate.machine (template op flag)).step)^[n] (some a) = some b) :
    (flip bind (machine op).step)^[n] (some (embed op flag a)) = some (embed op flag b) := by
  induction n generalizing b with
  | zero =>
    have hab : a = b := Option.some.inj h
    subst b
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hMid : (flip bind (TapeTemplate.machine (template op flag)).step)^[n] (some a) with
    | none =>
      rw [hMid] at h
      contradiction
    | some mid =>
      rw [hMid] at h
      change (TapeTemplate.machine (template op flag)).step mid = some b at h
      rw [ih hMid]
      exact step_embed op flag h

private def embedRun (op : AtanhOperation) (flag : Bool)
    {a b : (TapeTemplate.machine (template op flag)).Cfg} {time : ℕ}
    (h : EvalsToInTime (TapeTemplate.machine (template op flag)).step a (some b) time) :
    EvalsToInTime (machine op).step (embed op flag a) (some (embed op flag b)) time :=
  ⟨⟨h.steps, iterate_embed op flag _ h.evals_in_steps⟩, h.steps_le_m⟩

private theorem inspectAux (op : AtanhOperation) (storage : Storage → List Bool) :
    TM2.stepAux (inspect op) (none, false) storage =
      ⟨some (.inr ⟨encodedRationalWordIsZero (storage (.inl true)),
        (TapeTemplate.machine (template op (encodedRationalWordIsZero (storage (.inl true))))).main⟩),
        (none, false), storage⟩ := by
  cases h : storage (.inl true) with
  | nil =>
    have restore : Function.update storage (.inl true) [] = storage := by
      rw [← h, Function.update_eq_self]
    simp [inspect, TM2.stepAux, h, startTemplate, encodedRationalWordIsZero, restore]
  | cons sign tail =>
    have restore : Function.update storage (.inl true) (sign :: tail) = storage := by
      rw [← h, Function.update_eq_self]
    cases tail with
    | nil =>
      simp [inspect, TM2.stepAux, h, startTemplate, encodedRationalWordIsZero, Function.update_self,
        Function.update_idem, restore]
    | cons flag tail =>
      cases flag <;> simp [inspect, TM2.stepAux, h, startTemplate, encodedRationalWordIsZero,
        Function.update_self, Function.update_idem, restore]

private theorem inspectStep (op : AtanhOperation) (left right : List Bool) :
    (machine op).step (initial op left right) =
      some (embed op (encodedRationalWordIsZero right)
        (TapeTemplate.initial (template op (encodedRationalWordIsZero right)) (operands left right))) := by
  change some (TM2.stepAux (inspect op) (none, false)
    (TapeTemplate.initial (template op false) (operands left right)).stk) = _
  erw [inspectAux]
  rfl

/-- One inspection step plus the verified emitter time for the selected template. -/
def time (op : AtanhOperation) (left right : List Bool) : ℕ :=
  1 + TapeTemplate.stepBound (template op (encodedRationalWordIsZero right)) (operands left right)

/-- Run the actual machine on the two operand tapes, with an exact request and preserved operands. -/
def outputsInTime (op : AtanhOperation) (left right : List Bool) :
    EvalsToInTime (machine op).step (initial op left right)
      (some (finished op left right (rationalPrimitiveLPTape op left right))) (time op left right) := by
  let flag := encodedRationalWordIsZero right
  have h := embedRun op flag (TapeTemplate.outputsInTime (template op flag) (operands left right))
  rw [embed_finished, output_eq] at h
  exact thenRun (oneStep (inspectStep op left right)) h

theorem time_le (op : AtanhOperation) (left right : List Bool) :
    time op left right ≤ 48 + 3 * (rationalPrimitiveLPTape op left right).length := by
  unfold time
  have h := TapeTemplate.stepBound_le (template op (encodedRationalWordIsZero right)) (operands left right)
  rw [template_length, output_eq] at h
  omega

/-- For canonical words the actual emitted tape is the exact encoded arithmetic LP. -/
def outputsEncodedInTime (op : AtanhOperation) (x y : ℚ) :
    EvalsToInTime (machine op).step (initial op (encodeRational x) (encodeRational y))
      (some (finished op (encodeRational x) (encodeRational y) (rationalPrimitiveLP op x y).encode))
      (time op (encodeRational x) (encodeRational y)) := by
  rw [← rationalPrimitiveLPTape_encode]
  exact outputsInTime op _ _

theorem time_height_le {x y : ℚ} {B : ℕ} (op : AtanhOperation)
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    time op (encodeRational x) (encodeRational y) ≤ 48 + 3 * (14 + 14 * (4 * B + 7)) :=
  (time_le op _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rationalPrimitiveLPTape_length_le op hx hy)) _)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalPrimitiveTemplate
