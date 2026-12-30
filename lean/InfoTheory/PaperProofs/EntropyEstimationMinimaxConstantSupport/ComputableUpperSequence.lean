import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedUpperCompleteness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedUpperSoundness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBracketSoundness

/-! Computable antitone upper approximation from the actual encoded candidates. -/
open Filter Encodable
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] addRationalCode mulRationalCode codedBudgetUpper
  upperCandidateAccept natRationalCode

def codedUpperCandidateOutput (name : ℕ → ℕ) (p : UpperCodeCandidate) : ℕ :=
  if upperCandidateAccept p then
    addRationalCode (p.2.1, mulRationalCode (p.2.2.1, codedBudgetUpper name p.2.2.2.2.2.2.2.2.2))
  else
    natRationalCode 1

theorem codedUpperCandidateOutput_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (codedUpperCandidateOutput name) := by
  let α := UpperCodeCandidate
  have hu : Computable (fun p : α => p.2.1) := Computable.fst.comp Computable.snd
  have hv : Computable (fun p : α => p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hm : Computable (fun p : α => p.2.2.2.2.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))))
  have hout := addRationalCode_primrec.to_comp.comp
    (hu.pair (mulRationalCode_primrec.to_comp.comp (hv.pair ((codedBudgetUpper_computable hname).comp hm))))
  unfold codedUpperCandidateOutput
  simpa only [Bool.cond_eq_ite] using
    Computable.cond upperCandidateAccept_primrec.to_comp hout (Computable.const (natRationalCode 1))

def enumeratedUpperCode (name : ℕ → ℕ) (n : ℕ) : ℕ :=
  match (decode n : Option UpperCodeCandidate) with
  | none => natRationalCode 1
  | some p => codedUpperCandidateOutput name p

theorem enumeratedUpperCode_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (enumeratedUpperCode name) := by
  have hb : Computable (codedUpperCandidateOutput name) := codedUpperCandidateOutput_computable hname
  have hdec : Computable (fun n : ℕ => (decode n : Option UpperCodeCandidate)) := Computable.decode
  have hcomp := Computable.option_casesOn hdec (Computable.const (natRationalCode 1))
    (hb.comp Computable.snd).to₂
  apply hcomp.of_eq
  intro n
  cases h : (decode n : Option UpperCodeCandidate) <;> simp only [enumeratedUpperCode, h]

theorem enumeratedUpperCode_sound {A : ℝ} (hA : 0 ≤ A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ) - A| ≤ (1 / 2 : ℝ) ^ m)
    (n : ℕ) :
    entropyApproximationConstant A ≤ (decodeBudgetRational (enumeratedUpperCode name n) : ℝ) := by
  cases h : (decode n : Option UpperCodeCandidate) with
  | none =>
    rw [enumeratedUpperCode, h]
    simpa [decode_natRationalCode] using entropyApproximationConstant_le_one hA
  | some p =>
    rcases p with ⟨terms, u, v, Y, T, N, Mt, Mb, Ng, m⟩
    cases ha : upperCandidateAccept (terms, (u, (v, (Y, (T, (N, (Mt, (Mb, (Ng, m))))))))) with
    | false =>
      rw [enumeratedUpperCode, h]
      simp only [codedUpperCandidateOutput, ha, Bool.false_eq_true, if_false,
        decode_natRationalCode, Nat.cast_one]
      exact entropyApproximationConstant_le_one hA
    | true =>
      rw [enumeratedUpperCode, h]
      simp only [codedUpperCandidateOutput, ha, if_true]
      exact coded_upper_acceptance_sound hA name hfast terms u v Y T N Mt Mb Ng m ha

theorem enumeratedUpperCode_dense {A ε : ℝ} (hA : 0 < A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ) - A| ≤ (1 / 2 : ℝ) ^ m)
    (hε : 0 < ε) :
    ∃ n, (decodeBudgetRational (enumeratedUpperCode name n) : ℝ) <
      entropyApproximationConstant A + ε := by
  obtain ⟨terms, u, v, Y, T, N, Mt, Mb, Ng, m, haccept, hnear⟩ :=
    coded_upper_near_constant hA name hfast hε
  let p : UpperCodeCandidate := (terms, (u, (v, (Y, (T, (N, (Mt, (Mb, (Ng, m)))))))))
  refine ⟨encode p, ?_⟩
  simpa [enumeratedUpperCode, p, codedUpperCandidateOutput, haccept, encodek] using hnear

theorem computable_upper_sequence {A : ℝ} (hA : 0 < A) (name : ℕ → ℕ)
    (hname : Computable name)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ) - A| ≤ (1 / 2 : ℝ) ^ m) :
    ∃ upper : ℕ → ℕ, Computable upper ∧
      Antitone (fun n => decodeBudgetRational (upper n)) ∧
      (∀ n, entropyApproximationConstant A ≤ (decodeBudgetRational (upper n) : ℝ)) ∧
      Tendsto (fun n => (decodeBudgetRational (upper n) : ℝ)) atTop
        (𝓝 (entropyApproximationConstant A)) := by
  let raw := enumeratedUpperCode name
  let upper := runningMinRationalCode raw
  have hm := runningMinRationalCode_antitone raw
  have hs : ∀ n, entropyApproximationConstant A ≤ (decodeBudgetRational (upper n) : ℝ) :=
    codedRunningUpper_sound raw _ (enumeratedUpperCode_sound hA.le name hfast)
  refine ⟨upper, runningMinRationalCode_computable (enumeratedUpperCode_computable hname), hm, hs, ?_⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha (hs n)
  · intro b hb
    obtain ⟨n, hn⟩ := enumeratedUpperCode_dense hA name hfast (sub_pos.mpr hb)
    have hdom : (decodeBudgetRational (upper n) : ℝ) ≤ (decodeBudgetRational (raw n) : ℝ) := by
      exact_mod_cast codedRunningUpper_dominated raw n
    apply eventually_atTop.2
    refine ⟨n, ?_⟩
    intro m hnm
    have hanti : (decodeBudgetRational (upper m) : ℝ) ≤ (decodeBudgetRational (upper n) : ℝ) := by
      exact_mod_cast hm hnm
    linarith

run_cmd do
  for declaration in #[``codedUpperCandidateOutput_computable, ``enumeratedUpperCode_computable,
      ``enumeratedUpperCode_sound, ``enumeratedUpperCode_dense, ``computable_upper_sequence] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
