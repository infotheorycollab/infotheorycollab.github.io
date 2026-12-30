import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalEntropyCode
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeMultiplication

/-! Rational-code arithmetic and a natural precision bound for the profile evaluator. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational inverseRationalCode inverseRationalCode_primrec decode_inverseRationalCode
    mulRationalCode mulRationalCode_primrec decode_mulRationalCode)

def codedProfileWeightDenominator (weight : ℕ) : ℕ := (Nat.unpair (Nat.unpair weight).2).2 + 1

theorem codedProfileWeightDenominator_primrec : Primrec codedProfileWeightDenominator :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

lemma codedProfileWeightDenominator_pos (weight : ℕ) : 0 < codedProfileWeightDenominator weight :=
  Nat.succ_pos _

/-- A positive coded rational is at least the reciprocal of its stored denominator. -/
theorem codedProfileWeight_mul_denominator {w : ℕ} (hw : 0 < decodeBudgetRational w) :
    1 ≤ decodeBudgetRational w * (codedProfileWeightDenominator w : ℚ) := by
  let n := (Nat.unpair (Nat.unpair w).2).1
  let d := codedProfileWeightDenominator w
  have hd : (0 : ℚ) < d := by exact_mod_cast codedProfileWeightDenominator_pos w
  have hwform : decodeBudgetRational w = if (Nat.unpair w).1 % 2 = 0 then (n : ℚ) / d else -(n / d) := by
    rcases h₁ : Nat.unpair w with ⟨s, rest⟩
    rcases h₂ : Nat.unpair rest with ⟨a, b⟩
    simp [decodeBudgetRational, n, d, codedProfileWeightDenominator, h₁, h₂]
  have hs : (Nat.unpair w).1 % 2 = 0 := by
    by_contra h
    rw [hwform, ite_eq_right h] at hw
    exact (not_lt_of_ge (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hd.le))) hw
  rw [hwform, ite_eq_left hs] at hw ⊢
  rw [div_mul_cancel₀ _ hd.ne']
  exact_mod_cast (show 1 ≤ n from by exact_mod_cast (div_pos_iff_of_pos_right hd).1 hw)

/-- The integer precision used for entropy estimates and upper profile meshes. -/
def codedProfilePrecision (w₁ w₂ t : ℕ) : ℕ :=
  32 * t * max (codedProfileWeightDenominator w₁) (codedProfileWeightDenominator w₂)

theorem codedProfilePrecision_primrec {A : Type*} [Primcodable A] {w₁ w₂ t : A → ℕ}
    (h₁ : Primrec w₁) (h₂ : Primrec w₂) (ht : Primrec t) :
    Primrec (fun x => codedProfilePrecision (w₁ x) (w₂ x) (t x)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 32) ht)
    (Primrec.nat_max.comp (codedProfileWeightDenominator_primrec.comp h₁)
      (codedProfileWeightDenominator_primrec.comp h₂))

theorem codedProfilePrecision_pos (w₁ w₂ : ℕ) {t : ℕ} (ht : 0 < t) :
    0 < codedProfilePrecision w₁ w₂ t := by
  have hd : 0 < max (codedProfileWeightDenominator w₁) (codedProfileWeightDenominator w₂) :=
    (codedProfileWeightDenominator_pos w₁).trans_le (le_max_left _ _)
  unfold codedProfilePrecision
  positivity

/-- This precision leaves at most `1/(4*t)` for rational evaluation and at most
`1/(2*t)` for upper mesh rounding. -/
theorem codedProfilePrecision_budget {w₁ w₂ t : ℕ} (ht : 0 < t)
    (hw₁ : 0 < decodeBudgetRational w₁) (hw₂ : 0 < decodeBudgetRational w₂) :
    let n := codedProfilePrecision w₁ w₂ t
    let w := min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ)
    (8 * (1 / (n : ℝ))) / w ≤ 1 / (4 * (t : ℝ)) ∧
      (1 / (2 * (n : ℝ))) / w ≤ 1 / (2 * (t : ℝ)) := by
  let n := codedProfilePrecision w₁ w₂ t
  let d := max (codedProfileWeightDenominator w₁) (codedProfileWeightDenominator w₂)
  let u := (decodeBudgetRational w₁ : ℝ)
  let v := (decodeBudgetRational w₂ : ℝ)
  let w := min u v
  have hu : 0 < u := by dsimp [u]; exact_mod_cast hw₁
  have hv : 0 < v := by dsimp [v]; exact_mod_cast hw₂
  have hw : 0 < w := lt_min hu hv
  have hn : (0 : ℝ) < n := by exact_mod_cast codedProfilePrecision_pos w₁ w₂ ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h₁ : 1 ≤ (codedProfileWeightDenominator w₁ : ℝ) * u := by
    rw [mul_comm]
    dsimp [u]
    exact_mod_cast codedProfileWeight_mul_denominator hw₁
  have h₂ : 1 ≤ (codedProfileWeightDenominator w₂ : ℝ) * v := by
    rw [mul_comm]
    dsimp [v]
    exact_mod_cast codedProfileWeight_mul_denominator hw₂
  have hD : (1 : ℝ) ≤ d * w := by
    rcases le_total u v with h | h
    · rw [show w = u from min_eq_left h]
      exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hu.le)
    · rw [show w = v from min_eq_right h]
      exact h₂.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hv.le)
  have hnd : (n : ℝ) = 32 * (t : ℝ) * (d : ℝ) := by simp [n, d, codedProfilePrecision]
  have hnmin : 32 * (t : ℝ) ≤ (n : ℝ) * w := by
    rw [hnd, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hD
  change (8 * (1 / (n : ℝ))) / w ≤ 1 / (4 * (t : ℝ)) ∧
    (1 / (2 * (n : ℝ))) / w ≤ 1 / (2 * (t : ℝ))
  constructor
  · rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity : 0 < (n : ℝ) * w)
      (by positivity : 0 < 4 * (t : ℝ))]
    linarith
  · rw [div_div, one_div_le_one_div (by positivity : 0 < 2 * (n : ℝ) * w)
      (by positivity : 0 < 2 * (t : ℝ))]
    linarith

/-- Multiply a signed rational code by an unsigned fraction. -/
def codedProfileScale (a b x : ℕ) : ℕ := mulRationalCode (encodeEntropyFraction (a, b), x)

theorem codedProfileScale_primrec {A : Type*} [Primcodable A] {a b x : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hx : Primrec x) :
    Primrec (fun y => codedProfileScale (a y) (b y) (x y)) :=
  mulRationalCode_primrec.comp ((encodeEntropyFraction_primrec.comp (ha.pair hb)).pair hx)

theorem decode_codedProfileScale (a b x : ℕ) (hb : 0 < b) :
    decodeBudgetRational (codedProfileScale a b x) =
      ((a : ℚ) / b) * decodeBudgetRational x := by
  rw [codedProfileScale, decode_mulRationalCode, decode_encodeEntropyFraction (a, b) hb]

/-- Divide one signed rational code by another with the shared total inverse routine. -/
def codedProfileDivide (x y : ℕ) : ℕ := mulRationalCode (x, inverseRationalCode y)

theorem codedProfileDivide_primrec {A : Type*} [Primcodable A] {x y : A → ℕ}
    (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => codedProfileDivide (x a) (y a)) :=
  mulRationalCode_primrec.comp (hx.pair (inverseRationalCode_primrec.comp hy))

@[simp] theorem decode_codedProfileDivide (x y : ℕ) :
    decodeBudgetRational (codedProfileDivide x y) = decodeBudgetRational x / decodeBudgetRational y := by
  simp [codedProfileDivide, decode_mulRationalCode, decode_inverseRationalCode, div_eq_mul_inv]

/-- Approximate the logarithm of the output alphabet cardinality. -/
def codedProfileAlphabetLog (n kY : ℕ) : ℕ :=
  encodeEntropyFraction (codedLogIndex kY 1 n, n)

theorem codedProfileAlphabetLog_primrec {A : Type*} [Primcodable A] {n kY : A → ℕ}
    (hn : Primrec n) (hY : Primrec kY) :
    Primrec (fun a => codedProfileAlphabetLog (n a) (kY a)) :=
  encodeEntropyFraction_primrec.comp
    ((codedLogIndex_primrec.comp (hY.pair ((Primrec.const 1).pair hn))).pair hn)

theorem decode_codedProfileAlphabetLog {n kY : ℕ} (hn : 0 < n) (hY : 0 < kY) :
    decodeBudgetRational (codedProfileAlphabetLog n kY) = Dmbc.approxLog n (kY : ℚ) := by
  rw [codedProfileAlphabetLog, decode_encodeEntropyFraction (_, n) hn,
    codedLogIndex_eq Nat.one_pos hY]
  simp [Dmbc.approxLog]

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfilePrecision_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfilePrecision_budget,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileScale_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.decode_codedProfileScale,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileDivide_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.decode_codedProfileDivide,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileAlphabetLog_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.decode_codedProfileAlphabetLog] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
