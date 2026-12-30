import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBesselPartial

/-! Exact primitive-recursive code for the rational Bessel remainder bound. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] mulRationalCode inverseRationalCode powRationalCode natRationalCode

def codedBesselRemainder (p : ℕ × ℕ) : ℕ :=
  mulRationalCode (mulRationalCode (natRationalCode 2,powRationalCode (p.1,p.2)),
    inverseRationalCode (powRationalCode (natRationalCode p.2.factorial,2)))

theorem codedBesselRemainder_primrec : Primrec codedBesselRemainder := by
  have hz : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hm : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hn := powRationalCode_primrec.comp (hz.pair hm)
  have hd := inverseRationalCode_primrec.comp (powRationalCode_primrec.comp
    ((natRationalCode_primrec.comp (nat_factorial_primrec.comp hm)).pair (Primrec.const 2)))
  exact mulRationalCode_primrec.comp
    ((mulRationalCode_primrec.comp ((Primrec.const (natRationalCode 2)).pair hn)).pair hd)

theorem decode_codedBesselRemainder (z M : ℕ) :
    decodeBudgetRational (codedBesselRemainder (z,M)) =
      besselRationalRemainder (decodeBudgetRational z) M := by
  simp [codedBesselRemainder, besselRationalRemainder, decode_mulRationalCode,
    decode_powRationalCode, decode_inverseRationalCode, decode_natRationalCode, div_eq_mul_inv]

run_cmd do
  for declaration in #[``codedBesselRemainder_primrec, ``decode_codedBesselRemainder] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
