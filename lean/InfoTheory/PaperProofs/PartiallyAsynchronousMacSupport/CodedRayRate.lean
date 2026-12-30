import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalEntropyCode
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeExtrema
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeMultiplication

/-! Signed rational arithmetic for normalized MAC subset-rate estimates. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (addRationalCode addRationalCode_primrec decode_addRationalCode decodeBudgetRational
    decode_inverseRationalCode decode_mulRationalCode decode_natRationalCode decode_negateRationalCode
    inverseRationalCode inverseRationalCode_primrec mulRationalCode mulRationalCode_primrec
    natRationalCode natRationalCode_primrec negateRationalCode negateRationalCode_primrec)

/-- The code of the first, second, or joint weight according to the subset index. -/
def codedSubsetWeight (w₁ w₂ subset : ℕ) : ℕ :=
  if subset = 0 then w₁ else if subset = 1 then w₂ else addRationalCode (w₁, w₂)

theorem codedSubsetWeight_primrec {A : Type*} [Primcodable A] {w₁ w₂ subset : A → ℕ}
    (h₁ : Primrec w₁) (h₂ : Primrec w₂) (hs : Primrec subset) :
    Primrec (fun x => codedSubsetWeight (w₁ x) (w₂ x) (subset x)) :=
  Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) h₁
    (Primrec.ite (Primrec.eq.comp hs (Primrec.const 1)) h₂ (addRationalCode_primrec.comp (h₁.pair h₂)))

theorem decode_codedSubsetWeight (w₁ w₂ subset : ℕ) :
    decodeBudgetRational (codedSubsetWeight w₁ w₂ subset) =
      if subset = 0 then decodeBudgetRational w₁ else if subset = 1 then decodeBudgetRational w₂
      else decodeBudgetRational w₁ + decodeBudgetRational w₂ := by
  unfold codedSubsetWeight
  split_ifs <;> simp [decode_addRationalCode]

/-- Round an information estimate down by four entropy error budgets, then normalize. -/
def codedNormalizedRateLower (information budget blocklength weight : ℕ) : ℕ :=
  let lower := addRationalCode (information, negateRationalCode (encodeEntropyFraction (4, budget)))
  let scale := mulRationalCode (natRationalCode blocklength, weight)
  mulRationalCode (lower, inverseRationalCode scale)

set_option maxHeartbeats 700000 in
theorem codedNormalizedRateLower_primrec {A : Type*} [Primcodable A]
    {information budget blocklength weight : A → ℕ}
    (hi : Primrec information) (hb : Primrec budget) (hm : Primrec blocklength) (hw : Primrec weight) :
    Primrec (fun x => codedNormalizedRateLower (information x) (budget x) (blocklength x) (weight x)) := by
  unfold codedNormalizedRateLower
  have herror : Primrec (fun x => encodeEntropyFraction (4, budget x)) :=
    encodeEntropyFraction_primrec.comp ((Primrec.const 4).pair hb)
  have hlower : Primrec (fun x => addRationalCode
      (information x, negateRationalCode (encodeEntropyFraction (4, budget x)))) :=
    addRationalCode_primrec.comp (hi.pair (negateRationalCode_primrec.comp herror))
  have hscale : Primrec (fun x => mulRationalCode (natRationalCode (blocklength x), weight x)) :=
    mulRationalCode_primrec.comp ((natRationalCode_primrec.comp hm).pair hw)
  exact mulRationalCode_primrec.comp (hlower.pair (inverseRationalCode_primrec.comp hscale))

theorem decode_codedNormalizedRateLower (information budget blocklength weight : ℕ)
    (hb : 0 < budget) :
    decodeBudgetRational (codedNormalizedRateLower information budget blocklength weight) =
      (decodeBudgetRational information - 4 / (budget : ℚ)) /
        ((blocklength : ℚ) * decodeBudgetRational weight) := by
  simp [codedNormalizedRateLower, decode_mulRationalCode, decode_addRationalCode, decode_negateRationalCode,
    decode_encodeEntropyFraction (4, budget) hb, decode_inverseRationalCode, decode_natRationalCode,
    div_eq_mul_inv, sub_eq_add_neg]

open Lean Elab Command in
run_cmd do
  for decl in #[``codedSubsetWeight_primrec, ``decode_codedSubsetWeight,
      ``codedNormalizedRateLower_primrec, ``decode_codedNormalizedRateLower] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
