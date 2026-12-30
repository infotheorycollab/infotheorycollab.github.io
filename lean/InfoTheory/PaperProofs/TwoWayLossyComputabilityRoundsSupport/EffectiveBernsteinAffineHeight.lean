import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLoadedBernsteinLiterals
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowValidityArithmetic

/-! # Finite execution of fixed affine functions on loaded natural words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinAffineHeight

inductive Field where
  | left | right | one | leftScale | rightScale | offset | work | output
  deriving DecidableEq

structure Coefficients where
  left : ℕ
  right : ℕ
  offset : ℕ

def Coefficients.eval (c : Coefficients) (x y : ℕ) : ℕ := c.left * x + c.right * y + c.offset

def Coefficients.literalWidth (c : Coefficients) : ℕ := c.left + c.right + c.offset

variable {R : Type} [DecidableEq R]

def literalDestinations (a : Field ↪ R) : List R := [a .leftScale, a .rightScale, a .offset]

def destinations (a : Field ↪ R) : List R := literalDestinations a ++ [a .work, a .output]

private def literals (a : Field ↪ R) (c : Coefficients) (r : R) : ℚ :=
  if r = a .leftScale then (c.left : ℚ) else if r = a .rightScale then (c.right : ℚ)
  else (c.offset : ℚ)

private def constantBank (a : Field ↪ R) (c : Coefficients) (s : RegisterState R) : RegisterState R :=
  LoadedBernsteinLiterals.initialized (literals a c) (literalDestinations a) s

private def program (a : Field ↪ R) : List (Instruction R) :=
  [⟨.mul, a .left, a .leftScale, a .output⟩, ⟨.mul, a .right, a .rightScale, a .work⟩,
   ⟨.add, a .output, a .work, a .output⟩, ⟨.add, a .output, a .offset, a .output⟩,
   ⟨.mul, a .output, a .one, a .output⟩]

def result (a : Field ↪ R) (c : Coefficients) (s : RegisterState R) : RegisterState R :=
  sequenceResult (program a) (constantBank a c s)

structure Loaded (a : Field ↪ R) (s : RegisterState R) (x y : ℕ) : Prop where
  left : s.bank (a .left) = (x : ℚ)
  right : s.bank (a .right) = (y : ℚ)
  one : s.bank (a .one) = 1

theorem result_preserves (a : Field ↪ R) (c : Coefficients) (s : RegisterState R) {r : R}
    (hr : r ∉ destinations a) : (result a c s).bank r = s.bank r := by
  have hLit : r ∉ literalDestinations a := fun hm => hr (List.mem_append_left _ hm)
  have hProg : (result a c s).bank r = (constantBank a c s).bank r := by
    apply BernsteinRowValidity.result_other
    intro op hm he
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact hr (by simp [destinations, he])
  exact hProg.trans (LoadedBernsteinLiterals.initialized_other _ _ hLit)

private structure Inputs (a : Field ↪ R) (c : Coefficients) (t : RegisterState R) (x y : ℕ) : Prop
    extends Loaded a t x y where
  leftScale : t.bank (a .leftScale) = (c.left : ℚ)
  rightScale : t.bank (a .rightScale) = (c.right : ℚ)
  offset : t.bank (a .offset) = (c.offset : ℚ)

private theorem constantBank_inputs {a : Field ↪ R} {s : RegisterState R} {x y : ℕ}
    (h : Loaded a s x y) (c : Coefficients) : Inputs a c (constantBank a c s) x y := by
  have keep {f : Field} (hf : f ∉ [.leftScale, .rightScale, .offset]) :
      (constantBank a c s).bank (a f) = s.bank (a f) :=
    LoadedBernsteinLiterals.initialized_other _ _ (by simpa [literalDestinations, a.injective.eq_iff] using hf)
  refine ⟨⟨(keep (by decide)).trans h.left, (keep (by decide)).trans h.right, (keep (by decide)).trans h.one⟩,
    ?_, ?_, ?_⟩
  all_goals
    rw [constantBank, LoadedBernsteinLiterals.initialized_at _ _ (by simp [literalDestinations])]
    simp [literals, a.injective.eq_iff]

structure Exact (a : Field ↪ R) (c : Coefficients) (t : RegisterState R) (x y : ℕ) : Prop where
  height : t.bank (a .output) = ((c.eval x y : ℕ) : ℚ)
  work : t.bank (a .work) = ((c.right * y : ℕ) : ℚ)
  leftScale : t.bank (a .leftScale) = (c.left : ℚ)
  rightScale : t.bank (a .rightScale) = (c.right : ℚ)
  offset : t.bank (a .offset) = (c.offset : ℚ)
  held : t.held = RationalPrimitiveTemplate.operands (encodeRational (c.eval x y : ℚ)) (encodeRational 1)

private theorem program_exact {a : Field ↪ R} {c : Coefficients} {t : RegisterState R} {x y : ℕ}
    (h : Inputs a c t x y) : Exact a c (sequenceResult (program a) t) x y := by
  constructor
  all_goals
    simp [program, sequenceResult, RegisterState.next, Instruction.execute, AtanhOperation.eval, a.injective.eq_iff,
      h.left, h.right, h.one, h.leftScale, h.rightScale, h.offset, Coefficients.eval]
    try ring

theorem result_exact {a : Field ↪ R} {s : RegisterState R} {x y : ℕ} (h : Loaded a s x y) (c : Coefficients) :
    Exact a c (result a c s) x y :=
  program_exact (constantBank_inputs h c)

def stageWidth (c : Coefficients) (B : ℕ) : ℕ := listHeight 5 (B + c.literalWidth)

private theorem literal_fits (a : Field ↪ R) (c : Coefficients) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits (B + c.literalWidth) (constantBank a c s) := by
  apply LoadedBernsteinLiterals.initialized_fits h (Nat.le_add_right _ _)
  intro r hr
  simp only [literalDestinations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl) <;>
    simp [literals, a.injective.eq_iff] <;>
    apply BernsteinRatHeight.natCast <;>
    have hn := Nat.lt_two_pow_self (n := B + c.literalWidth) <;>
    unfold Coefficients.literalWidth at * <;> omega

theorem result_fits (a : Field ↪ R) (c : Coefficients) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits (stageWidth c B) (result a c s) :=
  (fixedList_bounds (program a) _ (literal_fits a c h)).2

private theorem natural_fits {n H : ℕ} (h : n ≤ H) : BernsteinRatHeight (n : ℚ) H :=
  BernsteinRatHeight.natCast (h.trans (Nat.lt_two_pow_self (n := H)).le)

/-- The newly written words and saved operands fit the declared width
whenever it already bounds the incoming register values. -/
theorem result_fits_declared {a : Field ↪ R} {s : RegisterState R} {x y B : ℕ} (h : Loaded a s x y)
    (c : Coefficients) (fit : BankFits B s) (hB : B ≤ c.eval x y)
    (hLeft : c.left ≤ c.eval x y) (hRight : c.right ≤ c.eval x y) :
    BankFits (c.eval x y) (result a c s) := by
  let U := c.eval x y
  have hex := result_exact h c
  have offsetBound : c.offset ≤ U := by unfold U Coefficients.eval; omega
  have productBound : c.right * y ≤ U := by unfold U Coefficients.eval; omega
  refine ⟨?_, ?_⟩
  · intro r
    by_cases hr : r ∈ destinations a
    · simp only [destinations, literalDestinations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ((rfl | rfl | rfl) | rfl | rfl)
      · rw [hex.leftScale]; exact natural_fits hLeft
      · rw [hex.rightScale]; exact natural_fits hRight
      · rw [hex.offset]; exact natural_fits offsetBound
      · rw [hex.work]; exact natural_fits productBound
      · rw [hex.height]; exact natural_fits le_rfl
    · rw [result_preserves _ _ _ hr]
      exact (fit.values r).mono hB
  · intro side
    rw [hex.held]
    cases side
    · simpa only [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using
        (natural_fits (n := U) (H := U) le_rfl).bitLength_le
    · simpa only [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using
        (BernsteinRatHeight.one.mono (Nat.zero_le U)).bitLength_le

variable [Fintype R]

def routine (solver : KhachiyanBinarySolver) (a : Field ↪ R) (c : Coefficients) : Routine (Alphabet solver R) :=
  (LoadedBernsteinLiterals.routine solver (literals a c) (literalDestinations a)).followedBy
    (RationalRegisters.routine solver (program a))

def budget (solver : KhachiyanBinarySolver) (c : Coefficients) (B : ℕ) : ℕ :=
  LoadedBernsteinLiterals.budget 3 B + (5 * stepBudget solver (stageWidth c B) + 1)

def inTime (solver : KhachiyanBinarySolver) (a : Field ↪ R) (c : Coefficients) (s : RegisterState R)
    {B : ℕ} (h : BankFits B s) :
    (routine solver a c).Runs (memory solver s) (memory solver (result a c s)) (budget solver c B) := by
  have distinct : (literalDestinations a).Nodup := by simp [literalDestinations, a.injective.eq_iff]
  have start := LoadedBernsteinLiterals.inTime solver (literals a c) (literalDestinations a) s h distinct
  have finish := fixedListInTime solver (program a) (constantBank a c s) (literal_fits a c h)
  exact Routine.followedByInTime _ _ start finish

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinAffineHeight
