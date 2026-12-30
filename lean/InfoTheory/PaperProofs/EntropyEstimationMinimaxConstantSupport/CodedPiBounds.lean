import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PiRationalBounds
import Mathlib.Computability.Primrec.List

/-! Primitive-recursive exact codes for the rational π enclosures. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] mulRationalCode negateRationalCode inverseRationalCode
  powRationalCode natRationalCode sumRationalCodes

def codedLeibnizTerm (i : ℕ) : ℕ :=
  mulRationalCode (powRationalCode (negateRationalCode (natRationalCode 1),i),
    inverseRationalCode (natRationalCode (2*i+1)))

theorem codedLeibnizTerm_primrec : Primrec codedLeibnizTerm := by
  have hpow := powRationalCode_primrec.comp
    ((Primrec.const (negateRationalCode (natRationalCode 1))).pair Primrec.id)
  have hden := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.const 1)
  exact mulRationalCode_primrec.comp (hpow.pair
    (inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hden)))

theorem decode_codedLeibnizTerm (i : ℕ) :
    decodeBudgetRational (codedLeibnizTerm i) = (-1 : ℚ)^i / (2*i+1) := by
  simp [codedLeibnizTerm, decode_mulRationalCode, decode_powRationalCode,
    decode_negateRationalCode, decode_inverseRationalCode, decode_natRationalCode,
    div_eq_mul_inv]

def codedPiPartial (n : ℕ) : ℕ :=
  mulRationalCode (natRationalCode 4, sumRationalCodes ((List.range n).map codedLeibnizTerm))

theorem codedPiPartial_primrec : Primrec codedPiPartial := by
  have hterms := Primrec.list_map Primrec.list_range
    ((codedLeibnizTerm_primrec.comp Primrec.snd).to₂)
  exact mulRationalCode_primrec.comp
    ((Primrec.const (natRationalCode 4)).pair (sumRationalCodes_primrec.comp hterms))

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem decode_codedPiPartial (n : ℕ) :
    decodeBudgetRational (codedPiPartial n) = 4*∑ i ∈ Finset.range n, (-1 : ℚ)^i / (2*i+1) := by
  simp only [codedPiPartial, decode_mulRationalCode, decode_natRationalCode, decode_sumRationalCodes,
    List.map_map, Function.comp_def, decode_codedLeibnizTerm, list_range_sum, Nat.cast_ofNat]

def codedPiLower (n : ℕ) : ℕ := codedPiPartial (2*n)
def codedPiUpper (n : ℕ) : ℕ := codedPiPartial (2*n+1)

theorem codedPiLower_primrec : Primrec codedPiLower :=
  codedPiPartial_primrec.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem codedPiUpper_primrec : Primrec codedPiUpper :=
  codedPiPartial_primrec.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))

theorem decode_codedPiLower (n : ℕ) : decodeBudgetRational (codedPiLower n) = piLowerRational n := by
  simp [codedPiLower, decode_codedPiPartial, piLowerRational]

theorem decode_codedPiUpper (n : ℕ) : decodeBudgetRational (codedPiUpper n) = piUpperRational n := by
  simp [codedPiUpper, decode_codedPiPartial, piUpperRational]

run_cmd do
  for declaration in #[``codedLeibnizTerm_primrec, ``decode_codedLeibnizTerm,
      ``codedPiPartial_primrec, ``decode_codedPiPartial, ``codedPiLower_primrec,
      ``codedPiUpper_primrec, ``decode_codedPiLower, ``decode_codedPiUpper] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
