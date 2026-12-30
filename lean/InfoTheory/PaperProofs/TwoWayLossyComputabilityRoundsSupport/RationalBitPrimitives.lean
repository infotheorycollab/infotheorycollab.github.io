import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Binary long division and bounded Euclidean normalization -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Process one additional binary digit by shifting the old quotient and remainder. -/
private def divisionDigit (d digit : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let r := 2 * acc.2 + digit
  if d ≤ r then (2 * acc.1 + 1, r - d) else (2 * acc.1, r)

/-- Process exactly `width` digits, from most to least significant.
The recursive arguments `a / 2` and `a % 2` are a binary shift and digit read. -/
def divideBinary (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | width + 1, a => divisionDigit d (a % 2) (divideBinary d width (a / 2))

private theorem divisionDigit_invariant {d digit q r : ℕ} (hdigit : digit < 2) (hr : r < d) :
    let n := divisionDigit d digit (q, r)
    n.2 + d * n.1 = 2 * (r + d * q) + digit ∧ n.2 < d := by
  dsimp [divisionDigit]
  by_cases h : d ≤ 2 * r + digit
  · simp only [ite_eq_left h]
    have hsub := Nat.sub_add_cancel h
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.add_right_comm]
    constructor
    · rw [hsub]
      ring
    · omega
  · simp only [ite_eq_right h]
    constructor
    · ring
    · omega

/-- The bounded division program computes the exact quotient and remainder. -/
theorem divideBinary_eq {d a width : ℕ} (hd : 0 < d) (ha : a < 2 ^ width) :
    divideBinary d width a = (a / d, a % d) := by
  induction width generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    subst a
    simp [divideBinary]
  | succ width ih =>
    have hdiv : a / 2 < 2 ^ width := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa only [pow_succ] using ha
    have hspec := divisionDigit_invariant (q := (a / 2) / d)
      (Nat.mod_lt a (by decide : 0 < 2)) (Nat.mod_lt (a / 2) hd)
    have hdigit := Nat.div_add_mod a 2
    rw [Nat.mod_add_div, hdigit] at hspec
    rw [divideBinary, ih hdiv]
    obtain ⟨hq, hr⟩ := (Nat.div_mod_unique hd).mpr hspec
    exact Prod.ext hq.symm hr.symm

/-- The unnormalized remainder before each digit's subtraction fits in one
extra binary digit. The two stored operands remain inside the input widths. -/
theorem divideBinary_intermediate {d a width B : ℕ} (hd : 0 < d) (hD : d < 2 ^ B)
    (ha : a < 2 ^ (width + 1)) :
    let prior := divideBinary d width (a / 2)
    prior.1 < 2 ^ width ∧ prior.2 < 2 ^ B ∧ 2 * prior.2 + a % 2 < 2 ^ (B + 1) := by
  have hdiv : a / 2 < 2 ^ width := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    simpa only [pow_succ] using ha
  rw [divideBinary_eq hd hdiv]
  have hmod := Nat.mod_lt (a / 2) hd
  have hbit := Nat.mod_lt a (by decide : 0 < 2)
  refine ⟨(Nat.div_le_self _ _).trans_lt hdiv, hmod.trans hD, ?_⟩
  rw [pow_succ]
  omega

/-- One Euclidean remainder instruction, implemented by binary long division.
Once the divisor is zero this transition leaves the completed state in place. -/
def euclidBinaryStep (width : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 = 0 then s else (s.2, (divideBinary s.2 width s.1).2)

private theorem euclidBinaryStep_eq {width : ℕ} {s : ℕ × ℕ} (h : s.1 < 2 ^ width) :
    euclidBinaryStep width s = if s.2 = 0 then s else (s.2, s.1 % s.2) := by
  by_cases hzero : s.2 = 0
  · simp [euclidBinaryStep, hzero]
  · simp only [euclidBinaryStep, hzero, ite_false, divideBinary_eq (Nat.pos_of_ne_zero hzero) h]

private theorem euclidBinaryStep_properties {width : ℕ} {s : ℕ × ℕ}
    (h₁ : s.1 < 2 ^ width) (h₂ : s.2 < 2 ^ width) :
    let t := euclidBinaryStep width s
    t.1 < 2 ^ width ∧ t.2 < 2 ^ width ∧ Nat.gcd t.1 t.2 = Nat.gcd s.1 s.2 := by
  rw [euclidBinaryStep_eq h₁]
  by_cases h : s.2 = 0
  · simp [h, h₁]
  · rw [ite_eq_right h]
    exact ⟨h₂, (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).trans h₂,
      (Nat.gcd_comm _ _).trans ((Nat.gcd_rec _ _).symm.trans (Nat.gcd_comm _ _))⟩

private theorem euclidPair_shrinks {width : ℕ} {s : ℕ × ℕ}
    (h₁ : s.1 < 2 ^ width) (h₂ : s.2 < 2 ^ width) (hpos : 0 < s.2) :
    2 * (euclidBinaryStep width (euclidBinaryStep width s)).2 < s.2 := by
  rw [euclidBinaryStep_eq h₁, ite_eq_right (Nat.ne_of_gt hpos)]
  rw [euclidBinaryStep_eq h₂]
  let r := s.1 % s.2
  change 2 * (if r = 0 then (s.2, r) else (r, s.2 % r)).2 < s.2
  have hr : r < s.2 := Nat.mod_lt _ hpos
  by_cases hz : r = 0
  · simpa [hz] using hpos
  · rw [ite_eq_right hz]
    by_cases hb : 2 * r ≤ s.2
    · have hlt := Nat.mod_lt s.2 (Nat.pos_of_ne_zero hz)
      omega
    · rw [Nat.mod_eq_sub_mod hr.le, Nat.mod_eq_of_lt (show s.2 - r < r by omega)]
      omega

private structure EuclidBinaryEvaluation where
  state : ℕ × ℕ
  divisions : ℕ

/-- Run paired Euclidean transitions while recording the division count. -/
private def euclidBinaryEvaluation (width : ℕ) : ℕ → ℕ × ℕ → EuclidBinaryEvaluation
  | 0, s => ⟨s, 0⟩
  | n + 1, s =>
    let r := euclidBinaryStep width s
    let t := euclidBinaryStep width r
    let rest := euclidBinaryEvaluation width n t
    ⟨rest.state, rest.divisions + (if s.2 = 0 then 0 else 1) + (if r.2 = 0 then 0 else 1)⟩

/-- Execute a fixed number of pairs of Euclidean transitions. -/
def euclidBinaryPairs (width rounds : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (euclidBinaryEvaluation width rounds s).state

private theorem euclidBinaryEvaluation_divisions_le (width rounds : ℕ) (s : ℕ × ℕ) :
    (euclidBinaryEvaluation width rounds s).divisions ≤ 2 * rounds := by
  induction rounds generalizing s with
  | zero => simp [euclidBinaryEvaluation]
  | succ n ih =>
    let r := euclidBinaryStep width s
    let t := euclidBinaryStep width r
    have h₁ : (if s.2 = 0 then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
    have h₂ : (if r.2 = 0 then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
    change (euclidBinaryEvaluation width n t).divisions +
      (if s.2 = 0 then 0 else 1) + (if r.2 = 0 then 0 else 1) ≤ 2 * (n + 1)
    have hr := ih t
    omega

private theorem euclidBinaryPairs_correct {width rounds : ℕ} {s : ℕ × ℕ}
    (h₁ : s.1 < 2 ^ width) (h₂ : s.2 < 2 ^ width) (hr : s.2 < 2 ^ rounds) :
    euclidBinaryPairs width rounds s = (Nat.gcd s.1 s.2, 0) := by
  induction rounds generalizing s with
  | zero =>
    have hz : s.2 = 0 := by simpa using hr
    exact Prod.ext (by simp [euclidBinaryPairs, euclidBinaryEvaluation, hz]) (by simpa [euclidBinaryPairs, euclidBinaryEvaluation] using hz)
  | succ rounds ih =>
    let u := euclidBinaryStep width s
    let t := euclidBinaryStep width u
    have hu := euclidBinaryStep_properties h₁ h₂
    have ht := euclidBinaryStep_properties hu.1 hu.2.1
    have hround : t.2 < 2 ^ rounds := by
      by_cases h : s.2 = 0
      · simp only [t, u, euclidBinaryStep, h, ite_true]
        exact Nat.two_pow_pos _
      · have hs := euclidPair_shrinks h₁ h₂ (Nat.pos_of_ne_zero h)
        change 2 * t.2 < s.2 at hs
        rw [pow_succ] at hr
        omega
    change euclidBinaryPairs width rounds t = _
    rw [ih ht.1 ht.2.1 hround, ht.2.2, hu.2.2]

/-- At most twice the binary width many remainder instructions are needed.
Each instruction examines at most the same width many bits by long division. -/
theorem euclidBinaryPairs_eq {width a b : ℕ} (ha : a < 2 ^ width) (hb : b < 2 ^ width) :
    euclidBinaryPairs width width (a, b) = (Nat.gcd a b, 0) :=
  euclidBinaryPairs_correct ha hb hb

/-- Shift-and-add multiplication over exactly the given number of input digits. -/
def multiplyBinary (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | width + 1, a =>
    let prior := 2 * multiplyBinary b width (a / 2)
    if a % 2 = 0 then prior else prior + b

theorem multiplyBinary_eq {a width : ℕ} (b : ℕ) (ha : a < 2 ^ width) :
    multiplyBinary b width a = a * b := by
  induction width generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    simp [h, multiplyBinary]
  | succ width ih =>
    have hdiv : a / 2 < 2 ^ width := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa only [pow_succ] using ha
    rw [multiplyBinary, ih hdiv]
    have hsplit := Nat.div_add_mod a 2
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp only [h, ite_true, Nat.add_zero] at hsplit ⊢
      rw [← Nat.mul_assoc, hsplit]
    · rw [h] at hsplit
      rw [h, ite_eq_right (by decide : ¬ (1 : ℕ) = 0)]
      conv_rhs => rw [← hsplit]
      ring

/-- Return the canonical fraction and the number of width-digit divisions. -/
def normalizeFractionBinaryEvaluation (width : ℕ) (num : ℤ) (den : ℕ) : (ℤ × ℕ) × ℕ :=
  if den = 0 then ((0, 1), 0) else
    let loop := euclidBinaryEvaluation width width (num.natAbs, den)
    let g := loop.state.1
    let n := (divideBinary g width num.natAbs).1
    let d := (divideBinary g width den).1
    ((if num < 0 then -(n : ℤ) else (n : ℤ), d), loop.divisions + 2)

/-- The sign bit is attached after the unsigned divisions. -/
def normalizeFractionBinary (width : ℕ) (num : ℤ) (den : ℕ) : ℤ × ℕ :=
  (normalizeFractionBinaryEvaluation width num den).1

theorem normalizeFractionBinaryEvaluation_divisions_le (width : ℕ) (num : ℤ) (den : ℕ) :
    (normalizeFractionBinaryEvaluation width num den).2 ≤ 2 * width + 2 := by
  by_cases h : den = 0
  · simp [normalizeFractionBinaryEvaluation, h]
  · simp only [normalizeFractionBinaryEvaluation, ite_eq_right h]
    exact Nat.add_le_add_right (euclidBinaryEvaluation_divisions_le width width _) 2

theorem normalizeFractionBinary_eq {width : ℕ} {num : ℤ} {den : ℕ}
    (hn : num.natAbs < 2 ^ width) (hd : den < 2 ^ width) :
    normalizeFractionBinary width num den = ((mkRat num den).num, (mkRat num den).den) := by
  by_cases hz : den = 0
  · simp [normalizeFractionBinary, normalizeFractionBinaryEvaluation, mkRat, hz]
  · have hg := Nat.gcd_pos_of_pos_right num.natAbs (Nat.pos_of_ne_zero hz)
    have hGcd : (euclidBinaryEvaluation width width (num.natAbs, den)).state =
        (Nat.gcd num.natAbs den, 0) := euclidBinaryPairs_eq hn hd
    simp only [normalizeFractionBinary, normalizeFractionBinaryEvaluation, ite_eq_right hz, hGcd,
      divideBinary_eq hg hn, divideBinary_eq hg hd, mkRat, dite_eq_right hz, Rat.num_normalize,
      Rat.den_normalize]
    refine Prod.ext ?_ rfl
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg num
    · simp
    · have hDvd : (↑(m.gcd den) : ℤ) ∣ (m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m den)
      by_cases h : m = 0
      · simp [h]
      · have hn' : -(m : ℤ) < 0 := by omega
        simpa only [Int.natAbs_neg, Int.natAbs_natCast, hn', ite_true, Int.natCast_ediv] using
          (Int.neg_ediv_of_dvd hDvd).symm

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
