import InfoTheory.PaperProofs.StationarySecretKeySupport.Entropy

/-!
# Stationary experiments driven by independent samples

`S` is the joint honest state, `E` the observer's state, `U` one fresh draw
(including any fresh private coins), `Y` the complete public and wiretap
observation, and `T` a putative key symbol. The path space is defined by actual
products, including the independent initial draw. A local view `l : S → L`
can be selected after constructing the path.
-/

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-- Initial value and `n` successive letters, with the newest one on the right. -/
def Tape (I A : Type) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) I (fun _ r => r × A)

instance tapeFinite (I A : Type) [Fintype I] [Fintype A] (n : ℕ) :
    Fintype (Tape I A n) :=
  Nat.rec (motive := fun k => Fintype (Tape I A k)) (inferInstanceAs (Fintype I))
    (fun k ih => @instFintypeProd (Tape I A k) A ih _) n

variable {S E U T Y L : Type} [Fintype S] [Fintype E] [Fintype U] [Fintype T]
  [Fintype Y] [Fintype L]

structure Machine (S E U T Y : Type) [Fintype S] [Fintype E] [Fintype U] where
  init : ProbDist (S × E)
  fresh : ProbDist U
  update : S × U → S
  obs : S × U → Y
  emit : S → T
  remember : E × Y → E

variable (M : Machine S E U T Y)

abbrev Draw (S E U : Type) := (S × E) × U

def law : ProbDist (Draw S E U) := M.init.prod M.fresh

def startS : Draw S E U → S := fun w => w.1.1
def startE : Draw S E U → E := fun w => w.1.2
def newS : Draw S E U → S := fun w => M.update (w.1.1,w.2)
def symbol : Draw S E U → T := M.emit ∘ startS
def publicView : Draw S E U → Y := fun w => M.obs (w.1.1,w.2)
def newE : Draw S E U → E := M.remember ∘ (startE ⊙ publicView M)

def Stationary : Prop := (law M).map (newS M ⊙ newE M) = M.init

def initialCost : ℝ := HC M.init Prod.fst Prod.snd

def gain : ℝ :=
  HC (law M) (newS M ⊙ symbol M) (publicView M ⊙ startE) - initialCost M

def price (l : S → L) : ℝ := HC M.init (M.emit ∘ Prod.fst) (l ∘ Prod.fst)

abbrev Path (S E U : Type) (n : ℕ) := Tape (S × E) U n

/-- No hidden stationarity hypothesis at multiple times. -/
def pathLaw : (n : ℕ) → ProbDist (Path S E U n) :=
  Nat.rec (motive := fun n => ProbDist (Path S E U n)) M.init (fun _ p => p.prod M.fresh)

def advance (w : Draw S E U) : S × E := (newS M w, newE M w)

def state : (n : ℕ) → Path S E U n → S × E :=
  Nat.rec (motive := fun n => Path S E U n → S × E) id
    (fun _ prev w => advance M (prev w.1,w.2))

def origin : (n : ℕ) → Path S E U n → S :=
  Nat.rec (motive := fun n => Path S E U n → S) Prod.fst (fun _ prev => liftPast prev)

def observations : (n : ℕ) → Path S E U n → Tape E Y n :=
  Nat.rec (motive := fun n => Path S E U n → Tape E Y n) Prod.snd
    (fun n prev w => (prev w.1, M.obs ((state M n w.1).1, w.2)))

def history (v : S → L) : (n : ℕ) → Path S E U n → Tape Unit L n :=
  Nat.rec (motive := fun n => Path S E U n → Tape Unit L n) (fun _ => ())
    (fun n prev w => (prev w.1, v (state M n w.1).1))

def keys (n : ℕ) := history M M.emit n
def honest (n : ℕ) := Prod.fst ∘ state M n
def observer (n : ℕ) := Prod.snd ∘ state M n
def past (n : ℕ) := keys M n ⊙ observations M n

def tick (n : ℕ) : Path S E U (n+1) → Draw S E U :=
  fun w => (state M n w.1,w.2)

omit [Fintype T] [Fintype Y] in
theorem state_law (h : Stationary M) (n : ℕ) :
    (pathLaw M n).map (state M n) = M.init := by
  induction n with
  | zero => exact map_ident M.init
  | succ n ih =>
    change ((pathLaw M n).prod M.fresh).map
      ((newS M ⊙ newE M) ∘ fun w => (state M n w.1, w.2)) = _
    rw [← map_comp_eq, push_fresh, ih]
    exact h

omit [Fintype T] [Fintype Y] in
theorem tick_law (h : Stationary M) (n : ℕ) :
    (pathLaw M (n+1)).map (tick M n) = law M := by
  change ((pathLaw M n).prod M.fresh).map (fun w => (state M n w.1, w.2)) = _
  rw [push_fresh, state_law M h]
  rfl

omit [Fintype T] [Fintype Y] in
theorem observer_known (n : ℕ) : Knows (observations M n) (observer M n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih =>
    intro w v e
    change (observations M n w.1, publicView M (tick M n w)) =
      (observations M n v.1, publicView M (tick M n v)) at e
    exact congrArg M.remember (Prod.ext (ih w.1 v.1 (Prod.mk.inj e).1) (Prod.mk.inj e).2)

omit [Fintype T] [Fintype Y] in
theorem past_knows (n : ℕ) : Knows (past M n) (observer M n) :=
  fun i j h => observer_known M n i j (congrArg Prod.snd h)

omit [Fintype T] [Fintype Y] in
theorem state_cost (h : Stationary M) (n : ℕ) :
    HC (pathLaw M n) (honest M n) (observer M n) = initialCost M := by
  unfold honest observer
  rw [HC_transport, state_law M h]
  rfl

omit [Fintype Y] in
theorem price_step (h : Stationary M) (l : S → L) (n : ℕ) :
    HC (pathLaw M n) (M.emit ∘ honest M n) (l ∘ honest M n) = price M l := by
  change HC _ ((M.emit ∘ Prod.fst) ∘ state M n) ((l ∘ Prod.fst) ∘ state M n) = _
  rw [HC_transport, state_law M h]
  rfl

/-- The full potential includes the unannounced terminal state. -/
def potential (n : ℕ) : ℝ :=
  H (pathLaw M n) (honest M n ⊙ past M n) - H (pathLaw M n) (observations M n)

theorem potential_eq (n : ℕ) :
    potential M n = HC (pathLaw M n) (keys M n) (observations M n) +
      HC (pathLaw M n) (honest M n) (past M n) := by
  unfold potential HC past
  ring

def outputTriple (r : S × U) : (S × T) × Y :=
  ((M.update r, M.emit r.1), M.obs r)

theorem joint_increment (h : Stationary M) (n : ℕ) :
    gain M + HC (law M) (publicView M) startE ≤
    H (pathLaw M (n+1)) (honest M (n+1) ⊙ past M (n+1)) -
      H (pathLaw M n) (honest M n ⊙ past M n) := by
  let z := ((newS M ⊙ symbol M) ⊙ publicView M)
  have bound := step_comparison (pathLaw M n) M.fresh (honest M n) (past_knows M n)
    (outputTriple M)
  change H (pathLaw M (n+1)) ((z ∘ tick M n) ⊙ liftPast (observer M n)) -
      H (pathLaw M n) (honest M n ⊙ observer M n) ≤
    H (pathLaw M (n+1)) ((z ∘ tick M n) ⊙ liftPast (past M n)) -
      H (pathLaw M n) (honest M n ⊙ past M n) at bound
  have e : H (pathLaw M (n+1)) ((z ∘ tick M n) ⊙ liftPast (past M n)) =
      H (pathLaw M (n+1)) (honest M (n+1) ⊙ past M (n+1)) := by
    apply H_eq
    intro i j
    change (((honest M (n+1) i, symbol M (tick M n i)), publicView M (tick M n i)),
        keys M n i.1, observations M n i.1) =
      (((honest M (n+1) j, symbol M (tick M n j)), publicView M (tick M n j)),
        keys M n j.1, observations M n j.1) ↔
      (honest M (n+1) i, (keys M n i.1, symbol M (tick M n i)),
        (observations M n i.1, publicView M (tick M n i))) =
      (honest M (n+1) j, (keys M n j.1, symbol M (tick M n j)),
        (observations M n j.1, publicView M (tick M n j)))
    simp only [Prod.mk.injEq]
    tauto
  rw [e] at bound
  have t : HC (pathLaw M (n+1)) (z ∘ tick M n) (liftPast (observer M n)) =
      HC (law M) (newS M ⊙ symbol M) (publicView M ⊙ startE) +
      HC (law M) (publicView M) startE := by
    change HC _ (z ∘ tick M n) (startE ∘ tick M n) = _
    rw [HC_transport, tick_law M h]
    exact HC_chain _ _ _ _
  have old := H_old (pathLaw M n) M.fresh (observer M n)
  change H (pathLaw M (n+1)) (liftPast (observer M n)) = _ at old
  have cost := state_cost M h n
  unfold gain
  unfold HC at t cost ⊢
  linarith only [t, old, cost, bound]

omit [Fintype T] in
theorem observer_increment (h : Stationary M) (n : ℕ) :
    H (pathLaw M (n+1)) (observations M (n+1)) - H (pathLaw M n) (observations M n) ≤
      HC (law M) (publicView M) startE := by
  let y := publicView M ∘ tick M n
  have w : Knows (liftPast (U := U) (observations M n)) (startE ∘ tick M n) :=
    fun i j e => observer_known M n i.1 j.1 e
  have b := HC_mono (pathLaw M (n+1)) y w
  have c := HC_transport (pathLaw M (n+1)) (tick M n) (publicView M) startE
  rw [tick_law M h] at c
  have a : H (pathLaw M (n+1)) (observations M (n+1)) =
      H (pathLaw M (n+1)) (y ⊙ liftPast (observations M n)) := by
    apply H_eq
    intro i j
    change (observations M n i.1, y i) = (observations M n j.1, y j) ↔
      (y i, observations M n i.1) = (y j, observations M n j.1)
    simp only [Prod.mk.injEq, and_comm]
  exact (congrArg₂ (· - ·) a (H_old (pathLaw M n) M.fresh (observations M n)).symm).le.trans
    (b.trans c.le)

theorem potential_bound (h : Stationary M) (n : ℕ) :
    (n : ℝ) * gain M + initialCost M ≤ potential M n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_add]
    change H M.init (Prod.fst ⊙ Prod.snd) - H M.init Prod.snd ≤
      H M.init (fun w => (w.1, (), w.2)) - H M.init Prod.snd
    apply le_of_eq
    congr 1
    apply H_eq
    intro w v
    simp [pair, Prod.ext_iff]
  | succ n ih =>
    unfold potential at *
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith only [ih, joint_increment M h n, observer_increment M h n]

/-- The observer gets the whole observation history, including all future
observations following any individual key letter. -/
theorem hidden_bound (h : Stationary M) (n : ℕ) :
    (n : ℝ) * gain M ≤ HC (pathLaw M n) (keys M n) (observations M n) := by
  have b := potential_bound M h n
  rw [potential_eq] at b
  linarith only [b, HC_mono (pathLaw M n) (honest M n) (past_knows M n), state_cost M h n]

omit [Fintype T] in
theorem origin_cost (n : ℕ) :
    HC (pathLaw M n) (origin n) (observations M n) ≤ initialCost M := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have k : Knows (observations M (n+1)) (liftPast (U := U) (observations M n)) := by
      intro i j e
      exact congrArg (@Prod.fst (Tape E Y n) Y) e
    apply (HC_mono _ _ k).trans
    change HC ((pathLaw M n).prod M.fresh) (liftPast (origin n)) (liftPast (observations M n)) ≤ _
    rw [HC_old]
    exact ih

theorem announced_bound (h : Stationary M) (n : ℕ) :
    (n : ℝ) * gain M - initialCost M ≤
      HC (pathLaw M n) (keys M n) (origin n ⊙ observations M n) :=
  (sub_le_sub (hidden_bound M h n) (origin_cost M n)).trans (HC_cost _ _ _ _)

omit [Fintype Y] in
theorem decoder_bound (h : Stationary M) (l : S → L) (n : ℕ) :
    HC (pathLaw M n) (keys M n) (history M l n) ≤ (n : ℝ) * price M l := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, HC_zero _ (show Knows (history M l 0) (keys M 0)
      from fun _ _ _ => rfl)]
  | succ n ih =>
    let t := M.emit ∘ honest M n
    let d := l ∘ honest M n
    let a := pathLaw M n
    let p := a.prod M.fresh
    have e : Knows (liftPast (U := U) t ⊙ history M l (n+1))
        (liftPast (history M l n)) :=
      fun _ _ u => congrArg (@Prod.fst (Tape Unit L n) L) (congrArg Prod.snd u)
    have f : Knows (history M l (n+1)) (liftPast (U := U) d) :=
      fun _ _ u => congrArg (@Prod.snd (Tape Unit L n) L) u
    change HC p (liftPast (keys M n) ⊙ liftPast t) (history M l (n+1)) ≤ _
    erw [HC_chain, Nat.cast_succ, add_mul, one_mul]
    apply add_le_add
    · refine (HC_mono p _ e).trans ?_
      exact (HC_old a M.fresh (keys M n) (history M l n)).le.trans ih
    · refine (HC_mono p _ f).trans ?_
      exact (HC_old a M.fresh t d).le.trans (price_step M h l n).le

/-- Finite-block, simultaneous for every choice of the local projection. -/
theorem block_bound (h : Stationary M) (l : S → L) (n : ℕ) :
    (n : ℝ) * (gain M - price M l) - initialCost M ≤
      HC (pathLaw M n) (keys M n) (origin n ⊙ observations M n) -
      HC (pathLaw M n) (keys M n) (history M l n) := by
  linarith only [announced_bound M h n, decoder_bound M h l n]

run_cmd do
  for result in #[``state_law,
      ``tick_law,
      ``observer_known,
      ``past_knows,
      ``state_cost,
      ``price_step,
      ``potential_eq,
      ``joint_increment,
      ``observer_increment,
      ``potential_bound,
      ``hidden_bound,
      ``origin_cost,
      ``announced_bound,
      ``decoder_bound,
      ``block_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
