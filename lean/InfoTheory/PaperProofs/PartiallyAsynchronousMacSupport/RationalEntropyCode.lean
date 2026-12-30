import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalLogCode
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteSum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation

/-! A primitive-recursive rational entropy evaluator on lists of encoded probabilities. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.Dmbc (approxTerm)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (addRationalCode addRationalCode_primrec decode_addRationalCode decodeBudgetRational
    decode_negateRationalCode decode_sumRationalCodes negateRationalCode negateRationalCode_primrec
    sumRationalCodes sumRationalCodes_primrec)

/-- Convert an unsigned numerator and positive denominator to the shared rational code. -/
def encodeEntropyFraction (r : ℕ × ℕ) : ℕ :=
  Nat.pair 0 (Nat.pair r.1 (r.2 - 1))

theorem encodeEntropyFraction_primrec : Primrec encodeEntropyFraction := by
  change Primrec (fun r : ℕ × ℕ => Nat.pair 0 (Nat.pair r.1 (r.2 - 1)))
  simpa only [Nat.pred_eq_sub_one] using
    Primrec₂.natPair.comp (Primrec.const 0)
      (Primrec₂.natPair.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
        (Primrec.pred.comp Primrec.snd))

theorem decode_encodeEntropyFraction (r : ℕ × ℕ) (h : 0 < r.2) :
    decodeBudgetRational (encodeEntropyFraction r) = (r.1 : ℚ) / r.2 := by
  have hden : ((r.2 - 1 : ℕ) : ℚ) + 1 = (r.2 : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_of_lt h)
  simp [encodeEntropyFraction, decodeBudgetRational, Nat.unpair_pair, hden]

/-- The input list stores probability numerator/denominator pairs, with unnormalized
integer fractions allowed. The output uses the standard signed rational code. -/
def codedEntropyApprox (n : ℕ) (p : List (ℕ × ℕ)) : ℕ :=
  sumRationalCodes (p.map fun ab =>
    encodeEntropyFraction (codedEntropyTerm ab.1 ab.2 ((p.length + 1) * n)))

theorem codedEntropyApprox_primrec : Primrec₂ codedEntropyApprox := by
  let I := ℕ × List (ℕ × ℕ)
  change Primrec (fun x : I => codedEntropyApprox x.1 x.2)
  have hlen : Primrec (fun x : I => x.2.length) := Primrec.list_length.comp Primrec.snd
  have hbudget := Primrec.nat_mul.comp (Primrec.succ.comp hlen) Primrec.fst
  have hterm : Primrec₂ (fun (x : I) (ab : ℕ × ℕ) => encodeEntropyFraction
      (codedEntropyTerm ab.1 ab.2 ((x.2.length + 1) * x.1))) := by
    have ha := Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : I × (ℕ × ℕ) → ℕ × ℕ))
    have hb := Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : I × (ℕ × ℕ) → ℕ × ℕ))
    exact (encodeEntropyFraction_primrec.comp
      (codedEntropyTerm_primrec.comp (ha.pair (hb.pair (hbudget.comp Primrec.fst))))).to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map Primrec.snd hterm)

theorem decode_codedEntropyApprox (n : ℕ) (hn : 0 < n) (p : List (ℕ × ℕ))
    (hp : ∀ ab ∈ p, 0 < ab.2 ∧ ab.1 ≤ ab.2) :
    decodeBudgetRational (codedEntropyApprox n p) =
      (p.map fun ab => approxTerm ((p.length + 1) * n) ((ab.1 : ℚ) / ab.2)).sum := by
  rw [codedEntropyApprox, decode_sumRationalCodes, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ab hab
  obtain ⟨hb, hle⟩ := hp ab hab
  have hbudget : 0 < (p.length + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
  have hd : 0 < (codedEntropyTerm ab.1 ab.2 ((p.length + 1) * n)).2 := by
    unfold codedEntropyTerm
    split
    · exact Nat.one_pos
    · exact Nat.mul_pos hb hbudget
  exact (decode_encodeEntropyFraction _ hd).trans (codedEntropyTerm_eq hb hle)

/-- Evaluate a signed entropy sum from its positive and negative mass tables. -/
def codedInformationApprox (n : ℕ) (positive negative : List (List (ℕ × ℕ))) : ℕ :=
  addRationalCode (sumRationalCodes (positive.map (codedEntropyApprox n)),
    negateRationalCode (sumRationalCodes (negative.map (codedEntropyApprox n))))

theorem codedInformationApprox_primrec :
    Primrec (fun x : ℕ × List (List (ℕ × ℕ)) × List (List (ℕ × ℕ)) =>
      codedInformationApprox x.1 x.2.1 x.2.2) := by
  let D := ℕ × List (List (ℕ × ℕ)) × List (List (ℕ × ℕ))
  have hterm : Primrec₂ (fun (x : D) (l : List (ℕ × ℕ)) => codedEntropyApprox x.1 l) :=
    (codedEntropyApprox_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hpositive : Primrec (fun x : D => x.2.1) := Primrec.fst.comp Primrec.snd
  have hnegative : Primrec (fun x : D => x.2.2) := Primrec.snd.comp Primrec.snd
  have hsumPlus := sumRationalCodes_primrec.comp (Primrec.list_map hpositive hterm)
  have hsumMinus := sumRationalCodes_primrec.comp (Primrec.list_map hnegative hterm)
  exact addRationalCode_primrec.comp (hsumPlus.pair (negateRationalCode_primrec.comp hsumMinus))

theorem decode_codedInformationApprox (n : ℕ) (positive negative : List (List (ℕ × ℕ))) :
    decodeBudgetRational (codedInformationApprox n positive negative) =
      (positive.map (fun p => decodeBudgetRational (codedEntropyApprox n p))).sum -
      (negative.map (fun p => decodeBudgetRational (codedEntropyApprox n p))).sum := by
  simp [codedInformationApprox, decode_addRationalCode, decode_negateRationalCode,
    decode_sumRationalCodes, List.map_map, Function.comp_def, sub_eq_add_neg]

run_cmd do
  for decl in #[``encodeEntropyFraction_primrec, ``decode_encodeEntropyFraction,
      ``codedEntropyApprox_primrec, ``decode_codedEntropyApprox,
      ``codedInformationApprox_primrec, ``decode_codedInformationApprox] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
