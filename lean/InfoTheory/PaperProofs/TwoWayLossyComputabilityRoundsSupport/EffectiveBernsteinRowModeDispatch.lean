import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterLayout

/-! # Four-way dispatch on canonical Bernstein row tags -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

inductive Mode where
  | box | plain | left | right
  deriving DecidableEq

def Mode.number : Mode → ℕ
  | .box => 0
  | .plain => 1
  | .left => 2
  | .right => 3

def Mode.ofNumber : ℕ → Mode
  | 0 => .box
  | 1 => .plain
  | 2 => .left
  | _ => .right

theorem Mode.number_injective : Function.Injective Mode.number := by
  intro a b h
  cases a <;> cases b <;> simp_all [Mode.number]

theorem Mode.number_ofNumber {tag : ℕ} (h : tag < 4) : (Mode.ofNumber tag).number = tag := by
  interval_cases tag <;> rfl

def Mode.all : List Mode := [.box, .plain, .left, .right]

theorem Mode.mem_all (m : Mode) : m ∈ Mode.all := by cases m <;> decide

variable {R : Type} [DecidableEq R]

/-- These canonical words test whether the tag equals each mode number. -/
def GuardWords (guard : Mode → R) (s : RegisterState R) (active : Mode) : Prop :=
  ∀ m, s.bank (guard m) = (active.number : ℚ) - m.number

private def optional (solver : KhachiyanBinarySolver) (guard : Mode → R)
    (body : Mode → Routine (Alphabet solver R)) (m : Mode) : Routine (Alphabet solver R) :=
  OrderingGuard.routine (body m) (slot (guard m)) (Equiv.refl Bool) OrderingGuard.isZero

def dispatch (solver : KhachiyanBinarySolver) (guard : Mode → R) (body : Mode → Routine (Alphabet solver R)) :
    Routine (Alphabet solver R) := Routine.sequence (optional solver guard body) Mode.all

def dispatchBudget (budget : Mode → ℕ) : ℕ :=
  (budget .box + 3) + ((budget .plain + 3) + ((budget .left + 3) + ((budget .right + 3) + 1)))

private theorem zero_guard (a m : Mode) : ((a.number : ℚ) - m.number = 0) ↔ m = a := by
  rw [sub_eq_zero]
  constructor
  · intro h
    have hNat : a.number = m.number := by exact_mod_cast h
    exact (Mode.number_injective hNat).symm
  · rintro rfl
    rfl

private def optionalInTime (solver : KhachiyanBinarySolver) (guard : Mode → R)
    (body : Mode → Routine (Alphabet solver R)) (m active : Mode) (before after : RegisterState R)
    {time : ℕ} (h : GuardWords guard before active)
    (run : m = active → (body m).Runs (memory solver before) (memory solver after) time) :
    (optional solver guard body m).Runs (memory solver before)
      (memory solver (if m = active then after else before)) (time + 3) := by
  have result := OrderingGuard.inTime (body m) (slot (guard m)) (Equiv.refl Bool) OrderingGuard.isZero
    (q := (active.number : ℚ) - m.number) (by simp [h m])
    (fun hn => run ((zero_guard active m).mp ((OrderingGuard.isZero_iff _).mp hn)))
  by_cases he : m = active <;> simpa [optional, OrderingGuard.isZero_iff, zero_guard, he] using result

private def listInTime (solver : KhachiyanBinarySolver) (guard : Mode → R)
    (body : Mode → Routine (Alphabet solver R)) (budget : Mode → ℕ) (active : Mode)
    (modes : List Mode) (hn : modes.Nodup) (before after : RegisterState R)
    (hb : GuardWords guard before active) (ha : GuardWords guard after active)
    (run : active ∈ modes → (body active).Runs (memory solver before) (memory solver after) (budget active)) :
    (Routine.sequence (optional solver guard body) modes).Runs (memory solver before)
      (memory solver (if active ∈ modes then after else before)) ((modes.map (fun m => budget m + 3)).sum + 1) := by
  induction modes generalizing before after with
  | nil =>
    simpa [Routine.sequence] using
      Routine.idleInTime (memory solver before)
  | cons m tail ih =>
    obtain ⟨hnm, hnt⟩ := List.nodup_cons.mp hn
    by_cases he : m = active
    · subst m
      have hm := optionalInTime solver guard body active active before after hb (fun _ => run (List.mem_cons_self ..))
      have first : (optional solver guard body active).Runs (memory solver before) (memory solver after)
          (budget active + 3) := by simpa using hm
      have rest := ih hnt after after ha ha (fun hm => (hnm hm).elim)
      have rr : (Routine.sequence (optional solver guard body) tail).Runs (memory solver after) (memory solver after)
          ((tail.map (fun m => budget m + 3)).sum + 1) := by simpa using rest
      simpa [Routine.sequence, List.sum_cons, Nat.add_assoc] using Routine.followedByInTime _ _ first rr
    · have hm := optionalInTime solver guard body m active before before (time := budget m) hb (fun h => (he h).elim)
      have first : (optional solver guard body m).Runs (memory solver before) (memory solver before)
          (budget m + 3) := by simpa using hm
      have rest := ih hnt before after hb ha (fun h => run (List.mem_cons_of_mem _ h))
      simpa [Routine.sequence, List.sum_cons, Nat.add_assoc, Ne.symm he] using
        Routine.followedByInTime _ _ first rest

/-- The matching branch runs once. Every other branch inspects its guard and keeps the bank. -/
def dispatchInTime (solver : KhachiyanBinarySolver) (guard : Mode → R)
    (body : Mode → Routine (Alphabet solver R)) (budget : Mode → ℕ) (active : Mode)
    (before after : RegisterState R) (hb : GuardWords guard before active) (ha : GuardWords guard after active)
    (run : (body active).Runs (memory solver before) (memory solver after) (budget active)) :
    (dispatch solver guard body).Runs (memory solver before) (memory solver after) (dispatchBudget budget) := by
  have hr := listInTime solver guard body budget active Mode.all (by decide) before after hb ha (fun _ => run)
  rw [ite_eq_left (Mode.mem_all active)] at hr
  simpa [dispatch, dispatchBudget, Mode.all, List.sum_cons, Nat.add_assoc] using hr

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
