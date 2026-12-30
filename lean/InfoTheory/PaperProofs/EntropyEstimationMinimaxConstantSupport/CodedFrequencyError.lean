import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAbs
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableInversePointCertificate

/-! Exact coded assembly of the rational frequency error from coefficient majorants. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode powRationalCode natRationalCode absRationalCode

/-- Input codes M, D, l, u, r, E and natural N. -/
def codedFrequencyError (p : ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))) : ℕ :=
  let M := p.1
  let D := p.2.1
  let l := p.2.2.1
  let u := p.2.2.2.1
  let r := p.2.2.2.2.1
  let E := p.2.2.2.2.2.1
  let N := p.2.2.2.2.2.2
  let diff := addRationalCode (u,negateRationalCode l)
  let slope := addRationalCode (D,mulRationalCode (M,absRationalCode r))
  let first := mulRationalCode (mulRationalCode (slope,powRationalCode (diff,2)),
    inverseRationalCode (natRationalCode N))
  addRationalCode (first,mulRationalCode (diff,E))

theorem codedFrequencyError_primrec : Primrec codedFrequencyError := by
  let α := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
  have hM : Primrec (fun p : α => p.1) := Primrec.fst
  have hD : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hr : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hE : Primrec (fun p : α => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hN : Primrec (fun p : α => p.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hd := addRationalCode_primrec.comp (hu.pair (negateRationalCode_primrec.comp hl))
  have hs := addRationalCode_primrec.comp (hD.pair (mulRationalCode_primrec.comp
    (hM.pair (absRationalCode_primrec.comp hr))))
  have hf := mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp
    (hs.pair (powRationalCode_primrec.comp (hd.pair (Primrec.const 2))))).pair
      (inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hN)))
  exact addRationalCode_primrec.comp (hf.pair (mulRationalCode_primrec.comp (hd.pair hE)))

theorem decode_codedFrequencyError (M D l u r E N : ℕ) :
    decodeBudgetRational (codedFrequencyError (M,(D,(l,(u,(r,(E,N))))))) =
      (decodeBudgetRational D + decodeBudgetRational M * |decodeBudgetRational r|) *
        (decodeBudgetRational u-decodeBudgetRational l)^2 / N +
        (decodeBudgetRational u-decodeBudgetRational l)*decodeBudgetRational E := by
  simp [codedFrequencyError, decode_addRationalCode, decode_mulRationalCode,
    decode_negateRationalCode, decode_absRationalCode, decode_powRationalCode,
    decode_inverseRationalCode, decode_natRationalCode, div_eq_mul_inv, sub_eq_add_neg]

theorem codedFrequencyError_matches (p : ℚ[X]) (M D l u r E N : ℕ)
    (hM : decodeBudgetRational M = polynomialCoefficientMajorant p (decodeBudgetRational u))
    (hD : decodeBudgetRational D = derivativeCoefficientMajorant p (decodeBudgetRational u)) :
    decodeBudgetRational (codedFrequencyError (M,(D,(l,(u,(r,(E,N))))))) =
      computableFrequencyError p (decodeBudgetRational l) (decodeBudgetRational u)
        (decodeBudgetRational r) (decodeBudgetRational E) N := by
  rw [decode_codedFrequencyError, hM, hD]
  rfl

run_cmd do
  for declaration in #[``codedFrequencyError_primrec, ``decode_codedFrequencyError, ``codedFrequencyError_matches] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
