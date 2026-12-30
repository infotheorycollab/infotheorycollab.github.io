import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedFrequencyError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetCertificate

/-! Exact coded assembly of a rational inverse-density point enclosure. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode absRationalCode

/-- Input codes A, F, π lower and π upper. -/
def codedPointUpperAssembly (p : ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  let A := p.1
  let F := p.2.1
  let lo := p.2.2.1
  let hi := p.2.2.2
  addRationalCode (addRationalCode (absRationalCode (mulRationalCode (A,inverseRationalCode lo)),F),
    mulRationalCode (absRationalCode A,addRationalCode (hi,negateRationalCode lo)))

theorem codedPointUpperAssembly_primrec : Primrec codedPointUpperAssembly := by
  let α := ℕ × (ℕ × (ℕ × ℕ))
  have hA : Primrec (fun p : α => p.1) := Primrec.fst
  have hF : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hlo : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hhi : Primrec (fun p : α => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hnorm := absRationalCode_primrec.comp (mulRationalCode_primrec.comp
    (hA.pair (inverseRationalCode_primrec.comp hlo)))
  have hwidth := addRationalCode_primrec.comp (hhi.pair (negateRationalCode_primrec.comp hlo))
  exact addRationalCode_primrec.comp ((addRationalCode_primrec.comp (hnorm.pair hF)).pair
    (mulRationalCode_primrec.comp ((absRationalCode_primrec.comp hA).pair hwidth)))

theorem decode_codedPointUpperAssembly (A F lo hi : ℕ) :
    decodeBudgetRational (codedPointUpperAssembly (A,(F,(lo,hi)))) =
      |decodeBudgetRational A/decodeBudgetRational lo| + decodeBudgetRational F +
      |decodeBudgetRational A| *(decodeBudgetRational hi-decodeBudgetRational lo) := by
  simp [codedPointUpperAssembly, decode_addRationalCode, decode_mulRationalCode,
    decode_absRationalCode, decode_inverseRationalCode, decode_negateRationalCode,
    div_eq_mul_inv, sub_eq_add_neg]

open Polynomial

theorem codedPointUpperAssembly_matches (l u r : ℚ) (a : List ℚ) (N n k : ℕ)
    (A F lo hi : ℕ)
    (hA : decodeBudgetRational A = computableFrequencyApprox
      (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r N n)
    (hF : decodeBudgetRational F = computableFrequencyError
      (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r
      (finiteCosineSampleError (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r N n) N)
    (hlo : decodeBudgetRational lo = piLowerRational k)
    (hhi : decodeBudgetRational hi = piUpperRational k) :
    decodeBudgetRational (codedPointUpperAssembly (A,(F,(lo,hi)))) =
      executablePointUpper l u r a N n k := by
  rw [decode_codedPointUpperAssembly, hA, hF, hlo, hhi]
  rfl

run_cmd do
  for declaration in #[``codedPointUpperAssembly_primrec, ``decode_codedPointUpperAssembly,
      ``codedPointUpperAssembly_matches] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
