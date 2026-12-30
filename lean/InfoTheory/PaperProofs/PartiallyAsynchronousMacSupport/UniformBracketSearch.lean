import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteSum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeStrictOrder

/-! Uniform search for a certified rational bracket of any requested positive width. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (addRationalCode addRationalCode_primrec decode_addRationalCode decodeBudgetRational
    decode_natRationalCode decode_negateRationalCode natRationalCode negateRationalCode
    negateRationalCode_primrec rationalCodeLT rationalCodeLT_correct rationalCodeLT_primrec)

/-- A single computable search works on all encoded valid instances. Each input
includes a rational tolerance. Invalid instances and nonpositive tolerances use stage zero. -/
theorem uniform_computable_rational_brackets {I : Type*} [Primcodable I]
    (valid : I → Bool) (hvalid : Computable valid) (target : I → ℝ)
    (lowerCode upperCode : I × ℕ → ℕ)
    (hlower : Computable lowerCode) (hupper : Computable upperCode)
    (hsound : ∀ i, valid i = true → ∀ n,
      (decodeBudgetRational (lowerCode (i, n)) : ℝ) ≤ target i ∧
      target i ≤ (decodeBudgetRational (upperCode (i, n)) : ℝ))
    (hgap : ∀ i, valid i = true → Tendsto
      (fun n => (decodeBudgetRational (upperCode (i, n)) : ℝ) -
        (decodeBudgetRational (lowerCode (i, n)) : ℝ)) atTop (𝓝 0)) :
    ∃ solver : I × ℕ → ℕ × ℕ, Computable solver ∧
      ∀ i tol, valid i = true → 0 < decodeBudgetRational tol →
        (decodeBudgetRational (solver (i, tol)).1 : ℝ) ≤ target i ∧
        target i ≤ (decodeBudgetRational (solver (i, tol)).2 : ℝ) ∧
        decodeBudgetRational (solver (i, tol)).2 - decodeBudgetRational (solver (i, tol)).1 <
          decodeBudgetRational tol := by
  let gapCode : I × ℕ → ℕ := fun z =>
    addRationalCode (upperCode z, negateRationalCode (lowerCode z))
  have hGapCode : Computable gapCode := addRationalCode_primrec.to_comp.comp
    (hupper.pair (negateRationalCode_primrec.to_comp.comp hlower))
  have gap_spec (i : I) (n tol : ℕ) : rationalCodeLT (gapCode (i, n), tol) ↔
      (decodeBudgetRational (upperCode (i, n)) : ℝ) -
        (decodeBudgetRational (lowerCode (i, n)) : ℝ) < (decodeBudgetRational tol : ℝ) := by
    rw [rationalCodeLT_correct]
    simp only [gapCode, decode_addRationalCode, decode_negateRationalCode]
    rw [← sub_eq_add_neg]
    constructor <;> intro h <;> exact_mod_cast h
  let active : I × ℕ → Bool := fun q => bif valid q.1 then
    decide (rationalCodeLT (natRationalCode 0, q.2)) else false
  have hactive : Computable active := Computable.cond (hvalid.comp Computable.fst)
    (rationalCodeLT_primrec.decide.to_comp.comp ((Computable.const _).pair Computable.snd))
    (Computable.const false)
  have active_of_valid (i : I) (tol : ℕ) (hv : valid i = true) (ht : 0 < decodeBudgetRational tol) :
      active (i, tol) = true := by
    simp [active, hv, rationalCodeLT_correct, decode_natRationalCode, ht]
  let P : (I × ℕ) → ℕ → Prop := fun q n => if active q then
    rationalCodeLT (gapCode (q.1, n), q.2) else n = 0
  let : DecidableRel P := fun q n => by
    dsimp [P]
    split <;> infer_instance
  have hstage : Computable (fun z : (I × ℕ) × ℕ => (z.1.1, z.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have htol : Computable (fun z : (I × ℕ) × ℕ => z.1.2) :=
    Computable.snd.comp Computable.fst
  have hcompare : Computable (fun z : (I × ℕ) × ℕ =>
      decide (rationalCodeLT (gapCode (z.1.1, z.2), z.1.2))) :=
    rationalCodeLT_primrec.decide.to_comp.comp ((hGapCode.comp hstage).pair htol)
  have hzero : Computable (fun z : (I × ℕ) × ℕ => decide (z.2 = 0)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide.to_comp
  have hP : ComputablePred (fun z : (I × ℕ) × ℕ => P z.1 z.2) := by
    have hc := Computable.cond (hactive.comp Computable.fst) hcompare hzero
    exact Computable.computablePred (hc.of_eq fun z => by cases ha : active z.1 <;> simp [P, ha])
  have hex (q : I × ℕ) : ∃ n, P q n := by
    rcases q with ⟨i, tol⟩
    cases hv : valid i with
    | false => exact ⟨0, by simp [P, active, hv]⟩
    | true =>
      by_cases ht : 0 < decodeBudgetRational tol
      · have htR : (0 : ℝ) < decodeBudgetRational tol := by exact_mod_cast ht
        obtain ⟨n, hn⟩ := ((hgap i hv).eventually (Iio_mem_nhds htR)).exists
        exact ⟨n, by
          simpa [P, active_of_valid i tol hv ht] using (gap_spec i n tol).2 hn⟩
      · exact ⟨0, by simp [P, active, hv, rationalCodeLT_correct, decode_natRationalCode, ht]⟩
  let pick : I × ℕ → ℕ := fun q => Nat.find (hex q)
  have hpick : Computable pick := Computable.find hP hex
  let atPick : I × ℕ → I × ℕ := fun q => (q.1, pick q)
  have hatPick : Computable atPick := Computable.fst.pair hpick
  refine ⟨fun q => (lowerCode (atPick q), upperCode (atPick q)),
    (hlower.comp hatPick).pair (hupper.comp hatPick), ?_⟩
  intro i tol hv ht
  have hp : P (i, tol) (pick (i, tol)) := Nat.find_spec (hex (i, tol))
  have hc : rationalCodeLT (gapCode (i, pick (i, tol)), tol) := by
    simpa [P, active_of_valid i tol hv ht] using hp
  have hg := (gap_spec i (pick (i, tol)) tol).1 hc
  exact ⟨(hsound i hv _).1, (hsound i hv _).2, by
    change decodeBudgetRational (upperCode (i, pick (i, tol))) -
      decodeBudgetRational (lowerCode (i, pick (i, tol))) < decodeBudgetRational tol
    exact_mod_cast hg⟩

run_cmd do
  let axioms ← Lean.collectAxioms ``uniform_computable_rational_brackets
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "uniform_computable_rational_brackets depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
