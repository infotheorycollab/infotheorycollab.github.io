import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.System
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The symmetric full-duplex Gaussian two-way relay channel: codes, channel, error probability,
power constraints, capacity region and symmetric capacity. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- The symbols of a block received strictly before time `i`. -/
def past {n : ℕ} (i : Fin n) (y : V n) : Fin i → ℝ := fun t => y ⟨t, t.2.trans i.2⟩

/-- A block code of length `n` for the full-duplex two-way relay channel with `NA` and `NB`
messages. At time `i` every node uses only what it has received before time `i`. -/
structure Code (n NA NB : ℕ) where
  /-- Encoder of terminal `A`. -/
  fA : (i : Fin n) → Fin NA → (Fin i → ℝ) → ℝ
  /-- Encoder of terminal `B`. -/
  fB : (i : Fin n) → Fin NB → (Fin i → ℝ) → ℝ
  /-- Relay function. -/
  fR : (i : Fin n) → (Fin i → ℝ) → ℝ
  /-- Terminal `A` decodes the message of `B` from its own message and its channel output. -/
  dA : Fin NA → V n → Fin NB
  /-- Terminal `B` decodes the message of `A` from its own message and its channel output. -/
  dB : Fin NB → V n → Fin NA
  mfA : ∀ i a, Measurable (fA i a)
  mfB : ∀ i b, Measurable (fB i b)
  mfR : ∀ i, Measurable (fR i)
  mdA : ∀ a, Measurable (dA a)
  mdB : ∀ b, Measurable (dB b)

namespace Code

variable {n NA NB : ℕ} (c : Code n NA NB)

@[fun_prop] lemma _root_.InfoTheory.PaperProofs.TwoWayRelayStrictConverse.measurable_past
    (i : Fin n) : Measurable (past i) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma _root_.InfoTheory.PaperProofs.TwoWayRelayStrictConverse.past_congr {i : Fin n} {y y' : V n}
    (h : ∀ t < i, y t = y' t) : past i y = past i y' := funext fun t => h _ t.2

/-- Input block of terminal `A` as a function of its message and its output block. -/
def XA (a : Fin NA) (y : V n) : V n := fun i => c.fA i a (past i y)
/-- Input block of terminal `B`. -/
def XB (b : Fin NB) (y : V n) : V n := fun i => c.fB i b (past i y)
/-- Input block of the relay. -/
def XR (y : V n) : V n := fun i => c.fR i (past i y)

@[fun_prop] lemma measurable_XA (a) : Measurable (c.XA a) :=
  measurable_pi_iff.mpr fun i => (c.mfA i a).comp (measurable_past i)
@[fun_prop] lemma measurable_XB (b) : Measurable (c.XB b) :=
  measurable_pi_iff.mpr fun i => (c.mfB i b).comp (measurable_past i)
@[fun_prop] lemma measurable_XR : Measurable c.XR :=
  measurable_pi_iff.mpr fun i => (c.mfR i).comp (measurable_past i)

/-- The input maps of the code as a causal system. -/
def toSys : Sys (Fin NA) (Fin NB) n where
  xA a d := c.XA a d.1
  xB b d := c.XB b d.2
  xR := c.XR
  mA a := (c.measurable_XA a).comp measurable_fst
  mB b := (c.measurable_XB b).comp measurable_snd
  mR := c.measurable_XR
  cA a i d d' h := by simp only [XA, past_congr fun t ht => (h t ht).1]
  cB b i d d' h := by simp only [XB, past_congr fun t ht => (h t ht).2]
  cR i y y' h := by simp only [XR, past_congr h]

/-- The channel outputs `(Y_R, Y_A, Y_B)` produced by a message pair and the noises
`(Z_R, Z_A, Z_B)`. -/
noncomputable def outputs (m : Fin NA × Fin NB) (z : Tr n) : Tr n := (c.toSys.drift m).net z

/-- The outputs satisfy the channel equations, symbol by symbol. -/
theorem outputs_spec (m : Fin NA × Fin NB) (z : Tr n) (i : Fin n) :
    (c.outputs m z).1 i = c.fA i m.1 (past i (c.outputs m z).2.1) +
      c.fB i m.2 (past i (c.outputs m z).2.2) + z.1 i ∧
    (c.outputs m z).2.1 i = c.fR i (past i (c.outputs m z).1) + z.2.1 i ∧
    (c.outputs m z).2.2 i = c.fR i (past i (c.outputs m z).1) + z.2.2 i := by
  have h := (c.toSys.drift m).net_eq z
  exact ⟨congrFun (congrArg Prod.fst h) i, congrFun (congrArg (fun p => p.2.1) h) i,
    congrFun (congrArg (fun p => p.2.2) h) i⟩

/-- The channel equations determine the outputs. -/
theorem outputs_unique (m : Fin NA × Fin NB) (z o : Tr n)
    (h : ∀ i, o.1 i = c.fA i m.1 (past i o.2.1) + c.fB i m.2 (past i o.2.2) + z.1 i ∧
      o.2.1 i = c.fR i (past i o.1) + z.2.1 i ∧ o.2.2 i = c.fR i (past i o.1) + z.2.2 i) :
    o = c.outputs m z :=
  (c.toSys.drift m).net_unique z o (Prod.ext (funext fun i => (h i).1)
    (Prod.ext (funext fun i => (h i).2.1) (funext fun i => (h i).2.2)))

/-- Law of the messages and the channel noises: the messages are uniform, the noises are
independent standard Gaussian vectors, and messages and noises are independent. -/
noncomputable def law (n NA NB : ℕ) : Measure ((Fin NA × Fin NB) × Tr n) :=
  (unif (Fin NA × Fin NB)).prod (Drift.noise n 1 1 1)

/-- The event that at least one terminal decodes incorrectly. -/
def errSet : Set ((Fin NA × Fin NB) × Tr n) :=
  {ω | c.dA ω.1.1 (c.outputs ω.1 ω.2).2.1 ≠ ω.1.2 ∨ c.dB ω.1.2 (c.outputs ω.1 ω.2).2.2 ≠ ω.1.1}

/-- Error probability. -/
noncomputable def perr : ℝ≥0∞ := law n NA NB c.errSet

/-- Expected average power constraint `S` at the three nodes. -/
structure PowerLE (s : ℝ) : Prop where
  A : ∫⁻ ω, ENNReal.ofReal (∑ i, c.XA ω.1.1 (c.outputs ω.1 ω.2).2.1 i ^ 2) ∂(law n NA NB) ≤
    ENNReal.ofReal (n * s)
  B : ∫⁻ ω, ENNReal.ofReal (∑ i, c.XB ω.1.2 (c.outputs ω.1 ω.2).2.2 i ^ 2) ∂(law n NA NB) ≤
    ENNReal.ofReal (n * s)
  R : ∫⁻ ω, ENNReal.ofReal (∑ i, c.XR (c.outputs ω.1 ω.2).1 i ^ 2) ∂(law n NA NB) ≤
    ENNReal.ofReal (n * s)

end Code

/-- A code of length `n` with at least `2^{nR_A}` and `2^{nR_B}` messages, power `S` and error
probability at most `ε`. -/
def GoodCode (s RA RB : ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (NA NB : ℕ) (c : Code n NA NB), (2 : ℝ) ^ (n * RA) ≤ NA ∧ (2 : ℝ) ^ (n * RB) ≤ NB ∧
    c.PowerLE s ∧ c.perr ≤ ENNReal.ofReal ε

lemma neZero_of_rate {n N : ℕ} {R : ℝ} (h : (2 : ℝ) ^ (n * R) ≤ N) : NeZero N :=
  ⟨fun h0 => by
    have h1 : (0 : ℝ) < 2 ^ (n * R) := by positivity
    rw [h0, Nat.cast_zero] at h; linarith⟩

/-- Achievability of a rate pair (bits per channel use): for every `ε > 0` there are codes of all
sufficiently large lengths with error probability at most `ε`. -/
def Achievable (s RA RB : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, GoodCode s RA RB ε n

/-- Capacity region: closure of the set of achievable rate pairs. -/
def region (s : ℝ) : Set (ℝ × ℝ) := closure {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Achievable s p.1 p.2}

/-- Symmetric capacity in bits per channel use. -/
noncomputable def Csym (s : ℝ) : ℝ := sSup {R | (R, R) ∈ region s}

/-- The cut-set bound `½ log₂(1+S)` in bits. -/
noncomputable def cutset (s : ℝ) : ℝ := 1 / 2 * Real.logb 2 (1 + s)

/-- The code that sends nothing. -/
def zeroCode (n : ℕ) : Code n 1 1 where
  fA _ _ _ := 0
  fB _ _ _ := 0
  fR _ _ := 0
  dA _ _ := 0
  dB _ _ := 0
  mfA _ _ := measurable_const
  mfB _ _ := measurable_const
  mfR _ := measurable_const
  mdA _ := measurable_const
  mdB _ := measurable_const

lemma achievable_nonpos (s : ℝ) {RA RB : ℝ} (hA : RA ≤ 0) (hB : RB ≤ 0) : Achievable s RA RB := by
  refine fun ε hε => ⟨0, fun n _ => ⟨1, 1, zeroCode n, ?_, ?_, ?_, ?_⟩⟩
  · rw [Nat.cast_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hA)
  · rw [Nat.cast_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hB)
  · constructor <;> simp [Code.XA, Code.XB, Code.XR, zeroCode]
  · have : (zeroCode n).errSet = ∅ := by
      ext ω
      simp only [Code.errSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_or, not_not]
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    unfold Code.perr
    rw [this]; simp

lemma zero_mem_region (s : ℝ) : ((0 : ℝ), (0 : ℝ)) ∈ region s :=
  subset_closure ⟨le_rfl, le_rfl, achievable_nonpos s le_rfl le_rfl⟩

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
