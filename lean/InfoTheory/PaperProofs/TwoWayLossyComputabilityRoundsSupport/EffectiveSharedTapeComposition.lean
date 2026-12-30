import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition

/-! # Exact timed calls with shared tapes and separate local states -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SharedTapeCall

open StateTransition Turing TimedTransducer

/-- Embed a routine in a larger finite control while sharing its tape family. -/
def liftStatement {K L Λ σ τ : Type} {Γ : K → Type}
    (read : τ → σ) (write : τ → σ → τ) (label : L → Λ) (returnTo : Option Λ) :
    TM2.Stmt Γ L σ → TM2.Stmt Γ Λ τ
  | .push k f body => .push k (f ∘ read) (liftStatement read write label returnTo body)
  | .peek k f body => .peek k (fun t b => write t (f (read t) b)) (liftStatement read write label returnTo body)
  | .pop k f body => .pop k (fun t b => write t (f (read t) b)) (liftStatement read write label returnTo body)
  | .load f body => .load (fun t => write t (f (read t))) (liftStatement read write label returnTo body)
  | .branch f yes no => .branch (f ∘ read)
      (liftStatement read write label returnTo yes) (liftStatement read write label returnTo no)
  | .goto f => .goto (label ∘ f ∘ read)
  | .halt => returnTo.elim .halt (fun next => .goto (fun _ => next))

/-- Relabel the control state and keep the current tape contents. -/
def embedConfig {K L Λ σ τ : Type} {Γ : K → Type}
    (label : L → Λ) (returnTo : Option Λ) (state : σ → τ) (c : TM2.Cfg Γ L σ) :
    TM2.Cfg Γ Λ τ :=
  ⟨c.l.elim returnTo (fun l => some (label l)), state c.var, c.stk⟩

private theorem stepAux_lift {K L Λ σ τ : Type} [DecidableEq K] {Γ : K → Type}
    (read : τ → σ) (write : τ → σ → τ) (label : L → Λ) (returnTo : Option Λ)
    (state : σ → τ) (hRead : ∀ s, read (state s) = s)
    (hWrite : ∀ s t, write (state s) t = state t)
    (code : TM2.Stmt Γ L σ) (s : σ) (tapes : ∀ k, List (Γ k)) :
    TM2.stepAux (liftStatement read write label returnTo code) (state s) tapes =
      embedConfig label returnTo state (TM2.stepAux code s tapes) := by
  induction code generalizing s tapes with
  | push k f body ih =>
    simpa [liftStatement, hRead, Function.comp_apply] using
      (ih s (Function.update tapes k (f s :: tapes k)))
  | peek k f body ih => simpa [liftStatement, hRead, hWrite] using ih (f s (tapes k).head?) tapes
  | pop k f body ih =>
    simpa [liftStatement, hRead, hWrite] using
      (ih (f s (tapes k).head?) (Function.update tapes k (tapes k).tail))
  | load f body ih => simpa [liftStatement, hRead, hWrite] using ih (f s) tapes
  | branch f yes no ihYes ihNo =>
    cases h : f s <;> simp [liftStatement, hRead, Function.comp_apply, h, ihYes, ihNo]
  | goto f => simp [liftStatement, embedConfig, hRead, Function.comp_apply]
  | halt => cases returnTo <;> rfl

private theorem step_lift {K L Λ σ τ : Type} [DecidableEq K] {Γ : K → Type}
    (read : τ → σ) (write : τ → σ → τ) (label : L → Λ) (returnTo : Option Λ)
    (state : σ → τ) (hRead : ∀ s, read (state s) = s)
    (hWrite : ∀ s t, write (state s) t = state t)
    (source : L → TM2.Stmt Γ L σ) (target : Λ → TM2.Stmt Γ Λ τ)
    (link : ∀ l, target (label l) = liftStatement read write label returnTo (source l))
    {a b : TM2.Cfg Γ L σ} (h : TM2.step source a = some b) :
    TM2.step target (embedConfig label returnTo state a) = some (embedConfig label returnTo state b) := by
  obtain ⟨phase, data, tape⟩ := a
  cases phase with
  | none => simp at h
  | some l =>
    have hb : TM2.stepAux (source l) data tape = b := Option.some.inj h
    subst b
    exact congrArg some ((congrArg (fun p => TM2.stepAux p (state data) tape) (link l)).trans
      (stepAux_lift read write label returnTo state hRead hWrite (source l) data tape))

/-- Run one of the two routines on the shared tapes. Each halt either returns
to the other routine's specified label or halts the combined machine. -/
def program {K L R σ τ : Type} {Γ : K → Type}
    (first : L → TM2.Stmt Γ L σ) (second : R → TM2.Stmt Γ R τ)
    (afterFirst : Option R) (afterSecond : Option L) : L ⊕ R → TM2.Stmt Γ (L ⊕ R) (σ × τ) :=
  Sum.elim (fun l => liftStatement Prod.fst (fun p s => (s, p.2)) Sum.inl
    (afterFirst.map Sum.inr) (first l))
    (fun l => liftStatement Prod.snd (fun p s => (p.1, s)) Sum.inr
      (afterSecond.map Sum.inl) (second l))

def firstConfig {K L R σ τ : Type} {Γ : K → Type}
    (afterFirst : Option R) (secondState : τ) (cfg : TM2.Cfg Γ L σ) :
    TM2.Cfg Γ (L ⊕ R) (σ × τ) :=
  embedConfig Sum.inl (afterFirst.map Sum.inr) (fun s => (s, secondState)) cfg

def secondConfig {K L R σ τ : Type} {Γ : K → Type}
    (afterSecond : Option L) (firstState : σ) (cfg : TM2.Cfg Γ R τ) :
    TM2.Cfg Γ (L ⊕ R) (σ × τ) :=
  embedConfig Sum.inr (afterSecond.map Sum.inl) (fun s => (firstState, s)) cfg

/-- A certified run of the first routine preserves the second local state and
operates on the same tapes, including the handoff after a first-routine halt. -/
def firstInTime {K L R σ τ : Type} [DecidableEq K] {Γ : K → Type}
    (first : L → TM2.Stmt Γ L σ) (second : R → TM2.Stmt Γ R τ)
    (afterFirst : Option R) (afterSecond : Option L) (secondState : τ)
    {a b : TM2.Cfg Γ L σ} {time : ℕ} (run : EvalsToInTime (TM2.step first) a (some b) time) :
    EvalsToInTime (TM2.step (program first second afterFirst afterSecond))
      (firstConfig afterFirst secondState a) (some (firstConfig afterFirst secondState b)) time :=
  transportRun (firstConfig afterFirst secondState)
    (step_lift Prod.fst (fun p s => (s, p.2)) Sum.inl (afterFirst.map Sum.inr)
      (fun s => (s, secondState)) (fun _ => rfl) (fun _ _ => rfl) first
      (program first second afterFirst afterSecond) (fun _ => rfl)) run

/-- The second routine shares all input tapes with the first and preserves the
first routine's local state. -/
def secondInTime {K L R σ τ : Type} [DecidableEq K] {Γ : K → Type}
    (first : L → TM2.Stmt Γ L σ) (second : R → TM2.Stmt Γ R τ)
    (afterFirst : Option R) (afterSecond : Option L) (firstState : σ)
    {a b : TM2.Cfg Γ R τ} {time : ℕ} (run : EvalsToInTime (TM2.step second) a (some b) time) :
    EvalsToInTime (TM2.step (program first second afterFirst afterSecond))
      (secondConfig afterSecond firstState a) (some (secondConfig afterSecond firstState b)) time :=
  transportRun (secondConfig afterSecond firstState)
    (step_lift Prod.snd (fun p s => (p.1, s)) Sum.inr (afterSecond.map Sum.inl)
      (fun s => (firstState, s)) (fun _ => rfl) (fun _ _ => rfl) second
      (program first second afterFirst afterSecond) (fun _ => rfl)) run

/-- A returning first call and second initial state agree exactly when the
second starts on the first call's tapes. -/
theorem firstHandoff {K L R σ τ : Type} {Γ : K → Type}
    (entry : R) (afterSecond : Option L) (initialSecond : τ) (finished : TM2.Cfg Γ L σ)
    (halted : finished.l = none) :
    firstConfig (some entry) initialSecond finished =
      secondConfig afterSecond finished.var (⟨some entry, initialSecond, finished.stk⟩ : TM2.Cfg Γ R τ) := by
  simp [firstConfig, secondConfig, embedConfig, halted]

/-- Two exact stages run consecutively on the same tapes without a tape copy.
The first stage's halt is the transition into the second stage. -/
def thenSharedInTime {K L R σ τ : Type} [DecidableEq K] {Γ : K → Type}
    (first : L → TM2.Stmt Γ L σ) (second : R → TM2.Stmt Γ R τ)
    (entry : R) (afterSecond : Option L) (initialSecond : τ)
    {a b : TM2.Cfg Γ L σ} {c : TM2.Cfg Γ R τ} {m n : ℕ} (halted : b.l = none)
    (firstRun : EvalsToInTime (TM2.step first) a (some b) m)
    (secondRun : EvalsToInTime (TM2.step second) ⟨some entry, initialSecond, b.stk⟩ (some c) n) :
    EvalsToInTime (TM2.step (program first second (some entry) afterSecond))
      (firstConfig (some entry) initialSecond a) (some (secondConfig afterSecond b.var c)) (m + n) := by
  have h := firstInTime first second (some entry) afterSecond initialSecond firstRun
  rw [firstHandoff entry afterSecond initialSecond b halted] at h
  exact thenRun h (secondInTime first second (some entry) afterSecond b.var secondRun)

/-- An exact timed run survives a compatible control and local-state embedding. -/
def liftInTime {K L Λ σ τ : Type} [DecidableEq K] {Γ : K → Type}
    (read : τ → σ) (write : τ → σ → τ) (label : L → Λ) (returnTo : Option Λ)
    (state : σ → τ) (hRead : ∀ s, read (state s) = s)
    (hWrite : ∀ s t, write (state s) t = state t)
    (source : L → TM2.Stmt Γ L σ) (target : Λ → TM2.Stmt Γ Λ τ)
    (link : ∀ l, target (label l) = liftStatement read write label returnTo (source l))
    {a b : TM2.Cfg Γ L σ} {time : ℕ} (run : EvalsToInTime (TM2.step source) a (some b) time) :
    EvalsToInTime (TM2.step target) (embedConfig label returnTo state a)
      (some (embedConfig label returnTo state b)) time :=
  transportRun (embedConfig label returnTo state)
    (step_lift read write label returnTo state hRead hWrite source target link) run

/-- Reuse the first routine under a controller whose own labels may implement
additional transitions. The proof uses only the first routine's labels. -/
def firstInTimeOn {K L R σ τ : Type} [DecidableEq K] {Γ : K → Type}
    (first : L → TM2.Stmt Γ L σ) (second : R → TM2.Stmt Γ R τ)
    (afterFirst : Option R) (afterSecond : Option L) (secondState : τ)
    (target : L ⊕ R → TM2.Stmt Γ (L ⊕ R) (σ × τ))
    (link : ∀ l, target (.inl l) = program first second afterFirst afterSecond (.inl l))
    {a b : TM2.Cfg Γ L σ} {time : ℕ} (run : EvalsToInTime (TM2.step first) a (some b) time) :
    EvalsToInTime (TM2.step target)
      (firstConfig afterFirst secondState a) (some (firstConfig afterFirst secondState b)) time :=
  liftInTime Prod.fst (fun p s => (s, p.2)) Sum.inl (afterFirst.map Sum.inr)
    (fun s => (s, secondState)) (fun _ => rfl) (fun _ _ => rfl) first target link run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SharedTapeCall
