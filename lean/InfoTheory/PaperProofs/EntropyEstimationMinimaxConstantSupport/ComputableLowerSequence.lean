import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedLowerCompleteness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedLowerSoundness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBracketSoundness

/-! Computable monotone lower approximation from the actual encoded candidates. -/
open Filter Encodable
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedObjectiveLower lowerCandidateAccept natRationalCode

def codedLowerCandidateOutput (name : ℕ → ℕ) (p : LowerCodeCandidate) : ℕ :=
  if lowerCandidateAccept name p then codedObjectiveLower (p.1,(p.2.1,(p.2.2.1,p.2.2.2.2.1)))
  else natRationalCode 0

theorem codedLowerCandidateOutput_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (codedLowerCandidateOutput name) := by
  let α := LowerCodeCandidate
  have hc : Computable (fun p : α => p.1) := Computable.fst
  have hl : Computable (fun p : α => p.2.1) := Computable.fst.comp Computable.snd
  have hu : Computable (fun p : α => p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hN : Computable (fun p : α => p.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hout := codedObjectiveLower_primrec.to_comp.comp (hc.pair (hl.pair (hu.pair hN)))
  unfold codedLowerCandidateOutput
  simpa only [Bool.cond_eq_ite] using
    Computable.cond (lowerCandidateAccept_computable hname) hout (Computable.const (natRationalCode 0))

def enumeratedLowerCode (name : ℕ → ℕ) (n : ℕ) : ℕ :=
  match (decode n : Option LowerCodeCandidate) with
  | none => natRationalCode 0
  | some p => codedLowerCandidateOutput name p

theorem enumeratedLowerCode_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (enumeratedLowerCode name) := by
  have hb : Computable (codedLowerCandidateOutput name) := codedLowerCandidateOutput_computable hname
  have hdec : Computable (fun n : ℕ => (decode n : Option LowerCodeCandidate)) := Computable.decode
  have hcomp := Computable.option_casesOn hdec (Computable.const (natRationalCode 0))
      (hb.comp Computable.snd).to₂
  apply hcomp.of_eq
  intro n
  cases h : (decode n : Option LowerCodeCandidate) <;> simp only [enumeratedLowerCode, h]

theorem enumeratedLowerCode_sound {A : ℝ} (hA : 0 ≤ A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-A| ≤ (1/2 : ℝ)^m)
    (n : ℕ) : (decodeBudgetRational (enumeratedLowerCode name n) : ℝ) ≤ entropyApproximationConstant A := by
  cases h : (decode n : Option LowerCodeCandidate) with
  | none =>
    rw [enumeratedLowerCode, h]
    simpa [decode_natRationalCode] using entropyApproximationConstant_nonneg hA
  | some p =>
    rcases p with ⟨cs,l,u,R,N,n,k,m⟩
    cases ha : lowerCandidateAccept name (cs,(l,(u,(R,(N,(n,(k,m))))))) with
    | false =>
      rw [enumeratedLowerCode, h]
      simp only [codedLowerCandidateOutput, ha, Bool.false_eq_true, if_false,
        decode_natRationalCode, Nat.cast_zero]
      exact entropyApproximationConstant_nonneg hA
    | true =>
      rw [enumeratedLowerCode, h]
      simp only [codedLowerCandidateOutput, ha, if_true]
      exact coded_lower_acceptance_sound hA name hfast cs l u R N n k m ha

theorem enumeratedLowerCode_dense {A ε : ℝ} (hA : 0 < A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-A| ≤ (1/2 : ℝ)^m)
    (hε : 0 < ε) : ∃ n,
      entropyApproximationConstant A-ε < (decodeBudgetRational (enumeratedLowerCode name n) : ℝ) := by
  obtain ⟨cs,l,u,R,N,n,k,m,haccept,hnear,hbound⟩ := coded_lower_near_constant hA name hfast hε
  let p : LowerCodeCandidate := (cs,(l,(u,(R,(N,(n,(k,m)))))))
  refine ⟨encode p, ?_⟩
  simpa [enumeratedLowerCode, p, codedLowerCandidateOutput, haccept, encodek] using hnear

theorem computable_lower_sequence {A : ℝ} (hA : 0 < A) (name : ℕ → ℕ)
    (hname : Computable name)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-A| ≤ (1/2 : ℝ)^m) :
    ∃ lower : ℕ → ℕ, Computable lower ∧
      Monotone (fun n => decodeBudgetRational (lower n)) ∧
      (∀ n, (decodeBudgetRational (lower n) : ℝ) ≤ entropyApproximationConstant A) ∧
      Tendsto (fun n => (decodeBudgetRational (lower n) : ℝ)) atTop (𝓝 (entropyApproximationConstant A)) := by
  let raw := enumeratedLowerCode name
  let lower := runningMaxRationalCode raw
  have hm := runningMaxRationalCode_mono raw
  have hs : ∀ n, (decodeBudgetRational (lower n) : ℝ) ≤ entropyApproximationConstant A :=
    codedRunningLower_sound raw _ (enumeratedLowerCode_sound hA.le name hfast)
  refine ⟨lower, runningMaxRationalCode_computable (enumeratedLowerCode_computable hname), hm, hs, ?_⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := enumeratedLowerCode_dense hA name hfast (sub_pos.mpr ha)
    have hdom : (decodeBudgetRational (raw n) : ℝ) ≤ (decodeBudgetRational (lower n) : ℝ) := by
      exact_mod_cast codedRunningLower_dominates raw n
    apply eventually_atTop.2
    refine ⟨n, ?_⟩
    intro m hnm
    have hmono : (decodeBudgetRational (lower n) : ℝ) ≤ (decodeBudgetRational (lower m) : ℝ) := by
      exact_mod_cast hm hnm
    linarith
  · intro b hb
    exact Eventually.of_forall fun n => lt_of_le_of_lt (hs n) hb

run_cmd do
  for declaration in #[``codedLowerCandidateOutput_computable, ``enumeratedLowerCode_computable,
      ``enumeratedLowerCode_sound, ``enumeratedLowerCode_dense, ``computable_lower_sequence] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
