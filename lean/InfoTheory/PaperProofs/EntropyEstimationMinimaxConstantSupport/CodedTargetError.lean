import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBesselRemainder
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformEntropyTargetCertificate

/-! Explicit rational uniform error for the target quadrature. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode powRationalCode natRationalCode codedBesselRemainder

/-- Input: rational codes for T and Y, then natural quadrature and series orders. -/
def codedTargetError (p : ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  let T := p.1
  let Y := p.2.1
  let N := p.2.2.1
  let M := p.2.2.2
  let diff := addRationalCode (T,negateRationalCode (natRationalCode 1))
  let mesh := mulRationalCode (mulRationalCode
    (addRationalCode (Y,natRationalCode 2),powRationalCode (diff,2)),
    inverseRationalCode (natRationalCode N))
  addRationalCode (addRationalCode (inverseRationalCode T,mesh),
    mulRationalCode (diff,codedBesselRemainder (mulRationalCode (T,Y),M)))

theorem codedTargetError_primrec : Primrec codedTargetError := by
  let α := ℕ × (ℕ × (ℕ × ℕ))
  have ht : Primrec (fun p : α => p.1) := Primrec.fst
  have hy : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec (fun p : α => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd := addRationalCode_primrec.comp (ht.pair (Primrec.const (negateRationalCode (natRationalCode 1))))
  have hmesh := mulRationalCode_primrec.comp
    ((mulRationalCode_primrec.comp ((addRationalCode_primrec.comp
      (hy.pair (Primrec.const (natRationalCode 2)))).pair
      (powRationalCode_primrec.comp (hd.pair (Primrec.const 2))))).pair
      (inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hn)))
  have hrem := codedBesselRemainder_primrec.comp
    ((mulRationalCode_primrec.comp (ht.pair hy)).pair hm)
  exact addRationalCode_primrec.comp
    ((addRationalCode_primrec.comp ((inverseRationalCode_primrec.comp ht).pair hmesh)).pair
      (mulRationalCode_primrec.comp (hd.pair hrem)))

theorem decode_codedTargetError (T Y N M : ℕ) :
    decodeBudgetRational (codedTargetError (T,(Y,(N,M)))) =
      1/(decodeBudgetRational T) +
      (decodeBudgetRational Y+2)*(decodeBudgetRational T-1)^2/(N : ℚ) +
      (decodeBudgetRational T-1)*besselRationalRemainder
        (decodeBudgetRational T*decodeBudgetRational Y) M := by
  simp [codedTargetError, decode_addRationalCode, decode_mulRationalCode,
    decode_negateRationalCode, decode_inverseRationalCode, decode_powRationalCode,
    decode_natRationalCode, decode_codedBesselRemainder, div_eq_mul_inv, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedTargetError_primrec, ``decode_codedTargetError] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
