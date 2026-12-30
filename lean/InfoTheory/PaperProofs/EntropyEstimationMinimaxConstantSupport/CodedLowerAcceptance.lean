import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBudgetUpper
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBudgetBrackets
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteChecks

/-! Computable strict acceptance checks for the paper's lower candidates. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedExecutableBudgetUpper codedBudgetLower natRationalCode mulRationalCode
  allRationalCodeLT

/-- Candidate: coefficient codes, l, u, R, N, n, k and budget-name index m. -/
abbrev LowerCodeCandidate := List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))

def lowerCandidateChecks (name : ℕ → ℕ) (p : LowerCodeCandidate) : List (ℕ × ℕ) :=
  let cs := p.1
  let l := p.2.1
  let u := p.2.2.1
  let R := p.2.2.2.1
  let N := p.2.2.2.2.1
  let n := p.2.2.2.2.2.1
  let k := p.2.2.2.2.2.2.1
  let m := p.2.2.2.2.2.2.2
  [(natRationalCode 1,l), (l,u), (natRationalCode 0,R),
   (natRationalCode 0,natRationalCode N), (natRationalCode 0,natRationalCode k),
   (codedExecutableBudgetUpper (cs,(l,(u,(R,(N,(n,(k,0))))))),natRationalCode 1),
   (codedExecutableBudgetUpper (cs,(l,(u,(R,(N,(n,(k,2))))))),
     mulRationalCode (natRationalCode 4,codedBudgetLower name m))]

private theorem computable_cons {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {g : α → List β} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => f x :: g x) :=
  Primrec.list_cons.to_comp.comp hf hg

theorem lowerCandidateChecks_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (lowerCandidateChecks name) := by
  let α := LowerCodeCandidate
  have hc : Computable (fun p : α => p.1) := Computable.fst
  have hl : Computable (fun p : α => p.2.1) := Computable.fst.comp Computable.snd
  have hu : Computable (fun p : α => p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hR : Computable (fun p : α => p.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hN : Computable (fun p : α => p.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hn : Computable (fun p : α => p.2.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hk : Computable (fun p : α => p.2.2.2.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
  have hm : Computable (fun p : α => p.2.2.2.2.2.2.2) := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
  have hb0 := codedExecutableBudgetUpper_primrec.to_comp.comp (hc.pair (hl.pair (hu.pair (hR.pair (hN.pair (hn.pair (hk.pair (Computable.const 0))))))))
  have hb2 := codedExecutableBudgetUpper_primrec.to_comp.comp (hc.pair (hl.pair (hu.pair (hR.pair (hN.pair (hn.pair (hk.pair (Computable.const 2))))))))
  have hlimit := mulRationalCode_primrec.to_comp.comp ((Computable.const (natRationalCode 4)).pair
    (codedBudgetLower_computable hname |>.comp hm))
  have hncode := natRationalCode_primrec.to_comp.comp hN
  have hkcode := natRationalCode_primrec.to_comp.comp hk
  exact computable_cons ((Computable.const (natRationalCode 1)).pair hl)
    (computable_cons (hl.pair hu)
    (computable_cons ((Computable.const (natRationalCode 0)).pair hR)
    (computable_cons ((Computable.const (natRationalCode 0)).pair hncode)
    (computable_cons ((Computable.const (natRationalCode 0)).pair hkcode)
    (computable_cons (hb0.pair (Computable.const (natRationalCode 1)))
    (computable_cons (hb2.pair hlimit) (Computable.const [])))))))

def lowerCandidateAccept (name : ℕ → ℕ) (p : LowerCodeCandidate) : Bool :=
  allRationalCodeLT (lowerCandidateChecks name p)

theorem lowerCandidateAccept_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (lowerCandidateAccept name) :=
  allRationalCodeLT_primrec.to_comp.comp (lowerCandidateChecks_computable hname)

theorem lowerCandidateAccept_correct (name : ℕ → ℕ) (cs : List ℕ) (l u R N n k m : ℕ) :
    lowerCandidateAccept name (cs,(l,(u,(R,(N,(n,(k,m))))))) = true ↔
      (1 : ℚ) < decodeBudgetRational l ∧ decodeBudgetRational l < decodeBudgetRational u ∧
      0 < decodeBudgetRational R ∧ 0 < N ∧ 0 < k ∧
      executableBudgetUpper (decodeBudgetRational l) (decodeBudgetRational u) (decodeBudgetRational R)
        (cs.map decodeBudgetRational) N n k 0 < 1 ∧
      executableBudgetUpper (decodeBudgetRational l) (decodeBudgetRational u) (decodeBudgetRational R)
        (cs.map decodeBudgetRational) N n k 2 < 4*rationalBudgetLower name m := by
  simp [lowerCandidateAccept, allRationalCodeLT_correct, lowerCandidateChecks,
    decode_natRationalCode, decode_codedExecutableBudgetUpper, decode_mulRationalCode, decode_codedBudgetLower]

run_cmd do
  for declaration in #[``lowerCandidateChecks_computable, ``lowerCandidateAccept_computable,
      ``lowerCandidateAccept_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
