import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalAtanhBitSize

/-! # A finite-loop evaluation of the rational atanh enclosure -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

inductive AtanhOperation where
  | add | sub | mul | div
  deriving DecidableEq

def AtanhOperation.eval : AtanhOperation → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

structure AtanhArithmeticStep where
  op : AtanhOperation
  left : ℚ
  right : ℚ

def AtanhArithmeticStep.value (s : AtanhArithmeticStep) : ℚ :=
  s.op.eval s.left s.right

private structure AtanhLoopState where
  sum : ℚ
  oddPower : ℚ
  trace : List AtanhArithmeticStep

private def runAtanhLoopUsing (exec : AtanhArithmeticStep → ℚ) (u square : ℚ) : ℕ → AtanhLoopState
  | 0 => ⟨0, u, []⟩
  | n + 1 =>
      let s := runAtanhLoopUsing exec u square n
      let twice : AtanhArithmeticStep := ⟨.mul, 2, n⟩
      let odd : AtanhArithmeticStep := ⟨.add, (exec twice), 1⟩
      let term : AtanhArithmeticStep := ⟨.div, s.oddPower, (exec odd)⟩
      let add : AtanhArithmeticStep := ⟨.add, s.sum, (exec term)⟩
      let next : AtanhArithmeticStep := ⟨.mul, s.oddPower, square⟩
      ⟨(exec add), (exec next), twice :: odd :: term :: add :: next :: s.trace⟩

private abbrev runAtanhLoop := runAtanhLoopUsing AtanhArithmeticStep.value

private theorem runAtanhLoop_spec (u : ℚ) (terms : ℕ) :
    (runAtanhLoop u (u ^ 2) terms).sum =
      ∑ j ∈ Finset.range terms, u ^ (2 * j + 1) / (2 * (j : ℚ) + 1) ∧
    (runAtanhLoop u (u ^ 2) terms).oddPower = u ^ (2 * terms + 1) ∧
    (runAtanhLoop u (u ^ 2) terms).trace.length = 5 * terms := by
  induction terms with
  | zero => simp [runAtanhLoop, runAtanhLoopUsing]
  | succ n ih =>
    have hexp : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    simp only [runAtanhLoop, runAtanhLoopUsing, AtanhArithmeticStep.value, AtanhOperation.eval, List.length_cons]
    rw [Finset.sum_range_succ, ih.1, ih.2.1, ih.2.2]
    refine ⟨rfl, ?_, by omega⟩
    rw [hexp, pow_add u (2 * n + 1) 2]

private def atanhEvaluationWithTraceUsing (exec : AtanhArithmeticStep → ℚ) (terms : ℕ) (q : ℚ) : (ℚ × ℚ) × List AtanhArithmeticStep :=
  let a : AtanhArithmeticStep := ⟨.sub, q, 1⟩
  let b : AtanhArithmeticStep := ⟨.add, q, 1⟩
  let u : AtanhArithmeticStep := ⟨.div, (exec a), (exec b)⟩
  let square : AtanhArithmeticStep := ⟨.mul, (exec u), (exec u)⟩
  let s := runAtanhLoopUsing exec (exec u) (exec square) terms
  let even : AtanhArithmeticStep := ⟨.mul, 2, terms⟩
  let odd : AtanhArithmeticStep := ⟨.add, (exec even), 1⟩
  let geometric : AtanhArithmeticStep := ⟨.sub, 1, (exec square)⟩
  let den : AtanhArithmeticStep := ⟨.mul, (exec odd), (exec geometric)⟩
  let num : AtanhArithmeticStep := ⟨.mul, 2, s.oddPower⟩
  let tail : AtanhArithmeticStep := ⟨.div, (exec num), (exec den)⟩
  let lo : AtanhArithmeticStep := ⟨.mul, 2, s.sum⟩
  (((exec lo), (exec tail)), lo :: tail :: num :: den :: geometric :: odd :: even ::
    s.trace ++ [square, u, b, a])

private abbrev atanhEvaluationWithTrace := atanhEvaluationWithTraceUsing AtanhArithmeticStep.value

/-- A joint executable evaluation of the lower endpoint and the omitted tail. -/
def rationalAtanhEvaluation (terms : ℕ) (q : ℚ) : ℚ × ℚ :=
  (atanhEvaluationWithTrace terms q).1

theorem rationalAtanhEvaluation_eq (terms : ℕ) (q : ℚ) :
    rationalAtanhEvaluation terms q = (atanhLogLower terms q, atanhLogTail terms q) := by
  have h := runAtanhLoop_spec (atanhArgument q) terms
  have hu : (q - 1) / (q + 1) = atanhArgument q := rfl
  simp only [rationalAtanhEvaluation, atanhEvaluationWithTrace, atanhEvaluationWithTraceUsing, AtanhArithmeticStep.value,
    AtanhOperation.eval, ← pow_two, hu, h.1, h.2.1, atanhLogLower, atanhLogTail]

/-- The trace records every binary rational operation of the joint evaluation. -/
def rationalAtanhTrace (terms : ℕ) (q : ℚ) : List AtanhArithmeticStep :=
  (atanhEvaluationWithTrace terms q).2

theorem rationalAtanhTrace_length (terms : ℕ) (q : ℚ) :
    (rationalAtanhTrace terms q).length = 5 * terms + 11 := by
  have h := (runAtanhLoop_spec (atanhArgument q) terms).2.2
  have hu : (q - 1) / (q + 1) = atanhArgument q := rfl
  simp only [rationalAtanhTrace, atanhEvaluationWithTrace, atanhEvaluationWithTraceUsing, AtanhArithmeticStep.value,
    AtanhOperation.eval, ← pow_two, hu, List.length_cons, List.length_append,
    List.length_nil, h]

private def log2EvaluationWithTraceUsing (exec : AtanhArithmeticStep → ℚ)
    (getExponent floorQ ceilQ : ℚ → ℤ) (bits : ℕ) (q : ℚ) : (ℚ × ℚ) × List AtanhArithmeticStep :=
  let e := getExponent q
  let n := bits + 2
  let mantissa : AtanhArithmeticStep := ⟨.div, q, (2 : ℚ) ^ e⟩
  let r := atanhEvaluationWithTraceUsing exec n (exec mantissa)
  let two := atanhEvaluationWithTraceUsing exec n 2
  let upperR : AtanhArithmeticStep := ⟨.add, r.1.1, r.1.2⟩
  let upperTwo : AtanhArithmeticStep := ⟨.add, two.1.1, two.1.2⟩
  let loRatio : AtanhArithmeticStep := ⟨.div, r.1.1, (exec upperTwo)⟩
  let hiRatio : AtanhArithmeticStep := ⟨.div, (exec upperR), two.1.1⟩
  let lo : AtanhArithmeticStep := ⟨.add, e, (exec loRatio)⟩
  let hi : AtanhArithmeticStep := ⟨.add, e, (exec hiRatio)⟩
  let scale : ℚ := 2 ^ n
  let scaleLo : AtanhArithmeticStep := ⟨.mul, scale, (exec lo)⟩
  let scaleHi : AtanhArithmeticStep := ⟨.mul, scale, (exec hi)⟩
  let lowEndpoint : AtanhArithmeticStep := ⟨.div, (floorQ (exec scaleLo) : ℤ), scale⟩
  let highEndpoint : AtanhArithmeticStep := ⟨.div, (ceilQ (exec scaleHi) : ℤ), scale⟩
  (((exec lowEndpoint), (exec highEndpoint)), lowEndpoint :: highEndpoint :: scaleLo :: scaleHi ::
    lo :: hi :: loRatio :: hiRatio :: upperR :: upperTwo :: mantissa :: r.2 ++ two.2)

private abbrev log2EvaluationWithTrace :=
  log2EvaluationWithTraceUsing AtanhArithmeticStep.value (Int.log 2) Int.floor Int.ceil

/-- Interpret the same finite logarithm program using supplied arithmetic routines. -/
def rationalLog2EvaluationUsing (exec : AtanhArithmeticStep → ℚ)
    (getExponent floorQ ceilQ : ℚ → ℤ) (bits : ℕ) (q : ℚ) : ℚ × ℚ :=
  (log2EvaluationWithTraceUsing exec getExponent floorQ ceilQ bits q).1

/-- Range reduction, two finite expansions and dyadic interval rounding. -/
def rationalLog2Evaluation (bits : ℕ) (q : ℚ) : ℚ × ℚ :=
  (log2EvaluationWithTrace bits q).1

theorem rationalLog2Evaluation_eq (bits : ℕ) (q : ℚ) :
    rationalLog2Evaluation bits q = (log2Lower bits q, log2Upper bits q) := by
  have hm : q / (2 : ℚ) ^ Int.log 2 q = binaryMantissa q := rfl
  have h (r : ℚ) : (atanhEvaluationWithTrace (bits + 2) r).1 =
      (atanhLogLower (bits + 2) r, atanhLogTail (bits + 2) r) :=
    rationalAtanhEvaluation_eq _ _
  simp only [rationalLog2Evaluation, log2EvaluationWithTrace, log2EvaluationWithTraceUsing, AtanhArithmeticStep.value,
    AtanhOperation.eval, hm, h]
  rfl

/-- The integer logarithm, powers, floor, ceiling and loop indices contribute
separate integer work to the binary computation. -/
def rationalLog2Trace (bits : ℕ) (q : ℚ) : List AtanhArithmeticStep :=
  (log2EvaluationWithTrace bits q).2

def rationalLog2ArithmeticBudget (bits : ℕ) : ℕ :=
  10 * (bits + 2) + 33

theorem rationalLog2Trace_length (bits : ℕ) (q : ℚ) :
    (rationalLog2Trace bits q).length = rationalLog2ArithmeticBudget bits := by
  have hm : q / (2 : ℚ) ^ Int.log 2 q = binaryMantissa q := rfl
  have h (r : ℚ) : (atanhEvaluationWithTrace (bits + 2) r).2.length = 5 * (bits + 2) + 11 :=
    rationalAtanhTrace_length _ _
  simp only [rationalLog2Trace, log2EvaluationWithTrace, log2EvaluationWithTraceUsing, AtanhArithmeticStep.value,
    AtanhOperation.eval, hm, List.length_append, List.length_cons, h, rationalLog2ArithmeticBudget]
  omega

/-- Rational operation budget for the joint and two marginal entropy sums,
including the weighted entropy summands and their accumulation. -/
def rationalEntropyArithmeticBudget (k l bits : ℕ) : ℕ :=
  (k * l + k + l) * (rationalLog2ArithmeticBudget bits + 3) + l * k + k * l + 3

/-- The two rational inputs to a recorded instruction fit the given height. -/
def AtanhArithmeticStep.InputsFit (B : ℕ) (s : AtanhArithmeticStep) : Prop :=
  BernsteinRatHeight s.left B ∧ BernsteinRatHeight s.right B

theorem AtanhArithmeticStep.InputsFit.mono {B C : ℕ} {s : AtanhArithmeticStep}
    (h : s.InputsFit B) (hBC : B ≤ C) : s.InputsFit C :=
  ⟨h.1.mono hBC, h.2.mono hBC⟩

theorem AtanhArithmeticStep.InputsFit.value {B : ℕ} {s : AtanhArithmeticStep}
    (h : s.InputsFit B) : BernsteinRatHeight s.value (B + B + 1) := by
  rcases s with ⟨op, a, b⟩
  cases op
  · exact h.1.add h.2
  · exact h.1.sub h.2
  · exact (h.1.mul h.2).mono (Nat.le_succ _)
  · exact (h.1.div h.2).mono (Nat.le_succ _)

private theorem atanhSum_height {q : ℚ} {B n N : ℕ} (hq : BernsteinRatHeight q B) (hn : n ≤ N) :
    BernsteinRatHeight (runAtanhLoop (atanhArgument q) (atanhArgument q ^ 2) n).sum
      (N * (atanhTermHeight B N + 1)) := by
  rw [(runAtanhLoop_spec _ _).1]
  have hs := BernsteinRatHeight.sum (Finset.range n)
    (fun j => atanhArgument q ^ (2 * j + 1) / (2 * (j : ℚ) + 1))
    (fun _ hj => atanhTerm_height hq ((Finset.mem_range.mp hj).le.trans hn))
  rw [Finset.card_range] at hs
  exact hs.mono (Nat.mul_le_mul_right _ hn)

private theorem atanhOddPower_height {q : ℚ} {B n N : ℕ} (hq : BernsteinRatHeight q B)
    (hn : n ≤ N) :
    BernsteinRatHeight (runAtanhLoop (atanhArgument q) (atanhArgument q ^ 2) n).oddPower
      (atanhTermHeight B N) := by
  rw [(runAtanhLoop_spec _ _).2.1]
  apply ((atanhArgument_height hq).pow _).mono
  unfold atanhTermHeight
  rw [Nat.mul_comm (2 * n + 1) (2 * B + 2)]
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem rationalNaturalHeight (n : ℕ) : BernsteinRatHeight (n : ℚ) n :=
  BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := n)).le

private theorem atanhLoop_inputsFit {q : ℚ} {B N : ℕ} (hq : BernsteinRatHeight q B) {n : ℕ}
    (hn : n ≤ N) :
    ∀ s ∈ (runAtanhLoop (atanhArgument q) (atanhArgument q ^ 2) n).trace,
      s.InputsFit (N * (atanhTermHeight B N + 1) + atanhTermHeight B N + 4 * B + 2 * N + 6) := by
  let C := N * (atanhTermHeight B N + 1) + atanhTermHeight B N + 4 * B + 2 * N + 6
  change ∀ (s : AtanhArithmeticStep), s ∈ _ → s.InputsFit C
  induction n with
  | zero => simp [runAtanhLoop, runAtanhLoopUsing]
  | succ n ih =>
    have hn' : n ≤ N := by omega
    have hpow := atanhOddPower_height hq hn'
    have hsum := atanhSum_height hq hn'
    have hterm := atanhTerm_height hq hn'
    have hodd : BernsteinRatHeight (2 * (n : ℚ) + 1) (2 * n + 1) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        rationalNaturalHeight (2 * n + 1)
    have hsquare := (atanhArgument_height hq).pow 2
    have htwo : BernsteinRatHeight (2 : ℚ) 1 :=
      BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
    intro s hs
    simp only [runAtanhLoop, runAtanhLoopUsing, List.mem_cons] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | hs
    · exact ⟨htwo.mono (by dsimp [C]; omega), (rationalNaturalHeight n).mono (by dsimp [C]; omega)⟩
    · exact ⟨(htwo.mul (rationalNaturalHeight n)).mono (by dsimp [C]; omega),
        BernsteinRatHeight.one.mono (Nat.zero_le _)⟩
    · exact ⟨hpow.mono (by dsimp [C]; omega), hodd.mono (by dsimp [C]; omega)⟩
    · have hterm' : BernsteinRatHeight
          ((runAtanhLoop (atanhArgument q) (atanhArgument q ^ 2) n).oddPower /
            (2 * (n : ℚ) + 1)) (atanhTermHeight B N) := by
        rwa [(runAtanhLoop_spec _ _).2.1]
      exact ⟨hsum.mono (by dsimp [C]; omega), hterm'.mono (by dsimp [C]; omega)⟩
    · exact ⟨hpow.mono (by dsimp [C]; omega), hsquare.mono (by dsimp [C]; omega)⟩
    · exact ih hn' s hs

def atanhTraceHeight (B N : ℕ) : ℕ :=
  N * (atanhTermHeight B N + 1) + atanhTermHeight B N + 8 * B + 2 * N + 12

theorem rationalAtanhTrace_inputsFit {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (N : ℕ) :
    ∀ s ∈ rationalAtanhTrace N q, s.InputsFit (atanhTraceHeight B N) := by
  let C := atanhTraceHeight B N
  change ∀ (s : AtanhArithmeticStep), s ∈ _ → s.InputsFit C
  have htwo : BernsteinRatHeight (2 : ℚ) 1 :=
    BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
  have ha := hq.sub BernsteinRatHeight.one
  have hb := hq.add BernsteinRatHeight.one
  have hu := atanhArgument_height hq
  have hpow := atanhOddPower_height hq (Nat.le_refl N)
  have hsum := atanhSum_height hq (Nat.le_refl N)
  have hsquare := hu.pow 2
  have hgeom := BernsteinRatHeight.one.sub hsquare
  have hodd : BernsteinRatHeight (2 * (N : ℚ) + 1) (2 * N + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      rationalNaturalHeight (2 * N + 1)
  have hx : (q - 1) / (q + 1) = atanhArgument q := rfl
  intro s hs
  simp only [rationalAtanhTrace, atanhEvaluationWithTrace, atanhEvaluationWithTraceUsing, AtanhArithmeticStep.value, AtanhOperation.eval,
    hx, ← pow_two, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hs | rfl | rfl | rfl | rfl
  · exact ⟨htwo.mono (by dsimp [C, atanhTraceHeight]; omega),
      hsum.mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact ⟨(htwo.mul hpow).mono (by dsimp [C, atanhTraceHeight]; omega),
      (hodd.mul hgeom).mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact ⟨htwo.mono (by dsimp [C, atanhTraceHeight]; omega),
      hpow.mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact ⟨hodd.mono (by dsimp [C, atanhTraceHeight]; omega),
      hgeom.mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact ⟨BernsteinRatHeight.one.mono (Nat.zero_le _),
      hsquare.mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact ⟨(htwo.mul (rationalNaturalHeight N)).mono (by dsimp [C, atanhTraceHeight]; omega),
      BernsteinRatHeight.one.mono (Nat.zero_le _)⟩
  · exact ⟨htwo.mono (by dsimp [C, atanhTraceHeight]; omega),
      (rationalNaturalHeight N).mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact (atanhLoop_inputsFit hq (Nat.le_refl N) s hs).mono (by dsimp [C, atanhTraceHeight]; omega)
  · exact ⟨hu.mono (by dsimp [C, atanhTraceHeight]; omega),
      hu.mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact ⟨ha.mono (by dsimp [C, atanhTraceHeight]; omega),
      hb.mono (by dsimp [C, atanhTraceHeight]; omega)⟩
  · exact ⟨hq.mono (by dsimp [C, atanhTraceHeight]; omega),
      BernsteinRatHeight.one.mono (Nat.zero_le _)⟩
  · exact ⟨hq.mono (by dsimp [C, atanhTraceHeight]; omega),
      BernsteinRatHeight.one.mono (Nat.zero_le _)⟩

private theorem rationalIntegerHeight {z : ℤ} {B : ℕ} (h : z.natAbs ≤ 2 ^ B) :
    BernsteinRatHeight (z : ℚ) B := by
  rw [BernsteinRatHeight, Rat.num_intCast, Rat.den_intCast]
  exact ⟨h, Nat.succ_le_of_lt (Nat.two_pow_pos B)⟩

private theorem rationalRound_height {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) :
    BernsteinRatHeight (⌊q⌋ : ℚ) B ∧ BernsteinRatHeight (⌈q⌉ : ℚ) B := by
  let T : ℤ := (2 : ℕ) ^ B
  have hT : q.num.natAbs ≤ (2 : ℕ) ^ B := hq.1
  have hnum : |(q.num : ℚ)| ≤ (T : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    change (q.num.natAbs : ℚ) ≤ ((2 ^ B : ℕ) : ℚ)
    exact Nat.cast_le.mpr hT
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.pos
  have hq' : |q| ≤ (T : ℚ) := by
    rw [← q.num_div_den, abs_div, abs_of_nonneg (by linarith : (0 : ℚ) ≤ q.den)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  have hh := abs_le.mp hq'
  have hf1 : -T ≤ ⌊q⌋ := Int.le_floor.mpr (by simpa only [Int.cast_neg] using hh.1)
  have hf2 : ⌊q⌋ ≤ T := by
    exact_mod_cast (Int.floor_le q).trans hh.2
  have hc1 : -T ≤ ⌈q⌉ := by
    have h := hh.1.trans (Int.le_ceil q)
    rw [← Int.cast_neg] at h
    exact_mod_cast h
  have hc2 : ⌈q⌉ ≤ T := Int.ceil_le.mpr hh.2
  have hi {z : ℤ} (h₁ : -T ≤ z) (h₂ : z ≤ T) : BernsteinRatHeight (z : ℚ) B := by
    apply rationalIntegerHeight
    have hz := abs_le.mpr ⟨h₁, h₂⟩
    rw [Int.abs_eq_natAbs] at hz
    change (z.natAbs : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) at hz
    exact Int.ofNat_le.mp hz
  exact ⟨hi hf1 hf2, hi hc1 hc2⟩

def rationalLog2TraceHeight (B bits : ℕ) : ℕ :=
  bits + 2 + B + 3 * atanhTraceHeight (2 * B + 1) (bits + 2) + 3

/-- All rational operands in range reduction, the finite series and rounding
have height bounded by a fixed polynomial in input height and precision. -/
theorem rationalLog2Trace_inputsFit {q : ℚ} {B : ℕ} (hq : 0 < q) (hh : BernsteinRatHeight q B)
    (bits : ℕ) :
    ∀ s ∈ rationalLog2Trace bits q, s.InputsFit (rationalLog2TraceHeight B bits) := by
  let n := bits + 2
  let R := 2 * B + 1
  let H := atanhTraceHeight R n
  let C := rationalLog2TraceHeight B bits
  let e := Int.log 2 q
  have he : e.natAbs ≤ B := binaryLogIndex_bound hq B hh.1 hh.2
  have heQ : BernsteinRatHeight (e : ℚ) B :=
    rationalIntegerHeight (he.trans (Nat.lt_two_pow_self (n := B)).le)
  have hp := (binaryPower_height e).mono he
  have hm := (binaryMantissa_height hq hh).mono (show 2 * B ≤ R by dsimp [R]; omega)
  have ht : BernsteinRatHeight (2 : ℚ) R :=
    (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (by dsimp [R]; omega)
  have hscale : BernsteinRatHeight ((2 : ℚ) ^ n) n := by
    simpa using (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).pow n
  have both {a : ℚ} (ha : BernsteinRatHeight a R) :
      BernsteinRatHeight (atanhEvaluationWithTrace n a).1.1 H ∧
      BernsteinRatHeight (atanhEvaluationWithTrace n a).1.2 H := by
    change BernsteinRatHeight (rationalAtanhEvaluation n a).1 H ∧
        BernsteinRatHeight (rationalAtanhEvaluation n a).2 H
    rw [rationalAtanhEvaluation_eq]
    exact ⟨(atanhPartialSum_height ha (Nat.le_refl n)).mono (by dsimp [H, atanhTraceHeight]; omega),
      (atanhLogTail_height ha n).mono (by dsimp [H, atanhTraceHeight]; omega)⟩
  obtain ⟨hrl, hrt⟩ := both hm
  obtain ⟨htl, htt⟩ := both ht
  have hru := hrl.add hrt
  have htu := htl.add htt
  have hlRatio := hrl.div htu
  have hhRatio := hru.div htl
  have hlo := heQ.add hlRatio
  have hhi := heQ.add hhRatio
  have hlScaled := hscale.mul hlo
  have hhScaled := hscale.mul hhi
  have hlowRound := (rationalRound_height hlScaled).1
  have hhighRound := (rationalRound_height hhScaled).2
  change ∀ (s : AtanhArithmeticStep), s ∈ _ → s.InputsFit C
  intro s hs
  have hmEq : q / (2 : ℚ) ^ Int.log 2 q = binaryMantissa q := rfl
  simp only [rationalLog2Trace, log2EvaluationWithTrace, log2EvaluationWithTraceUsing, AtanhArithmeticStep.value, AtanhOperation.eval,
    hmEq, List.mem_cons, List.mem_append, or_assoc] at hs
  have hC : C = n + B + 3 * H + 3 := rfl
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hs | hs
  · exact ⟨hlowRound.mono (by rw [hC]; omega), hscale.mono (by rw [hC]; omega)⟩
  · exact ⟨hhighRound.mono (by rw [hC]; omega), hscale.mono (by rw [hC]; omega)⟩
  · exact ⟨hscale.mono (by rw [hC]; omega), hlo.mono (by rw [hC]; omega)⟩
  · exact ⟨hscale.mono (by rw [hC]; omega), hhi.mono (by rw [hC]; omega)⟩
  · exact ⟨heQ.mono (by rw [hC]; omega), hlRatio.mono (by rw [hC]; omega)⟩
  · exact ⟨heQ.mono (by rw [hC]; omega), hhRatio.mono (by rw [hC]; omega)⟩
  · exact ⟨hrl.mono (by rw [hC]; omega), htu.mono (by rw [hC]; omega)⟩
  · exact ⟨hru.mono (by rw [hC]; omega), htl.mono (by rw [hC]; omega)⟩
  · exact ⟨hrl.mono (by rw [hC]; omega), hrt.mono (by rw [hC]; omega)⟩
  · exact ⟨htl.mono (by rw [hC]; omega), htt.mono (by rw [hC]; omega)⟩
  · exact ⟨hh.mono (by rw [hC]; omega), hp.mono (by rw [hC]; omega)⟩
  · exact (rationalAtanhTrace_inputsFit hm n s hs).mono (by rw [hC]; omega)
  · exact (rationalAtanhTrace_inputsFit ht n s hs).mono (by rw [hC]; omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
