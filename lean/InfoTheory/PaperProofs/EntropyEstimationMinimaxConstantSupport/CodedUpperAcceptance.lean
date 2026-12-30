import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedTargetCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBudgetBrackets
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAbs
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteChecks

/-! Primitive-recursive strict acceptance checks for the paper's upper candidates. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode powRationalCode natRationalCode sumRationalCodes absRationalCode
  codedBesselPartial codedBesselRemainder codedTargetQuadrature codedTargetError
  allRationalCodeLT

/-- Candidate: list of (coeff code, freq code) pairs, u, v, Y, T, N, Mt, Mb, Ng, and budget index m. -/
abbrev UpperCodeCandidate :=
  List (ℕ × ℕ) × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))))

def codedBesselCoeffSum (terms : List (ℕ × ℕ)) : ℕ :=
  sumRationalCodes (terms.map fun bt => absRationalCode bt.1)

theorem codedBesselCoeffSum_primrec : Primrec codedBesselCoeffSum := by
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (bt : ℕ × ℕ) => absRationalCode bt.1) :=
    (absRationalCode_primrec.comp (Primrec.fst.comp Primrec.snd)).to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map Primrec.id hstep)

theorem decode_codedBesselCoeffSum (terms : List (ℕ × ℕ)) :
    decodeBudgetRational (codedBesselCoeffSum terms) =
      (terms.map fun bt => |decodeBudgetRational bt.1|).sum := by
  simp [codedBesselCoeffSum, decode_sumRationalCodes, List.map_map, Function.comp_def,
    decode_absRationalCode]

def codedBesselWeightedCoeffSum (terms : List (ℕ × ℕ)) : ℕ :=
  sumRationalCodes (terms.map fun bt => mulRationalCode (absRationalCode bt.1, bt.2))

theorem codedBesselWeightedCoeffSum_primrec : Primrec codedBesselWeightedCoeffSum := by
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (bt : ℕ × ℕ) =>
      mulRationalCode (absRationalCode bt.1, bt.2)) :=
    (mulRationalCode_primrec.comp
      ((absRationalCode_primrec.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd))).to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map Primrec.id hstep)

theorem decode_codedBesselWeightedCoeffSum (terms : List (ℕ × ℕ)) :
    decodeBudgetRational (codedBesselWeightedCoeffSum terms) =
      (terms.map fun bt => |decodeBudgetRational bt.1| * decodeBudgetRational bt.2).sum := by
  simp [codedBesselWeightedCoeffSum, decode_sumRationalCodes, List.map_map, Function.comp_def,
    decode_mulRationalCode, decode_absRationalCode]

/-- Inputs: (terms, (y, Mb)). -/
def codedBesselCombination (p : List (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  sumRationalCodes (p.1.map fun bt =>
    mulRationalCode (bt.1, codedBesselPartial (mulRationalCode (bt.2, p.2.1), p.2.2)))

theorem codedBesselCombination_primrec : Primrec codedBesselCombination := by
  let α := List (ℕ × ℕ) × (ℕ × ℕ)
  have hterms : Primrec (fun p : α => p.1) := Primrec.fst
  have hy : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hMb : Primrec (fun p : α => p.2.2) := Primrec.snd.comp Primrec.snd
  have hstep : Primrec₂ (fun (p : α) (bt : ℕ × ℕ) =>
      mulRationalCode (bt.1, codedBesselPartial (mulRationalCode (bt.2, p.2.1), p.2.2))) := by
    have hb : Primrec (fun z : α × (ℕ × ℕ) => z.2.1) := Primrec.fst.comp Primrec.snd
    have ht : Primrec (fun z : α × (ℕ × ℕ) => z.2.2) := Primrec.snd.comp Primrec.snd
    have harg := mulRationalCode_primrec.comp (ht.pair (hy.comp Primrec.fst))
    have hpart := codedBesselPartial_primrec.comp (harg.pair (hMb.comp Primrec.fst))
    exact (mulRationalCode_primrec.comp (hb.pair hpart)).to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map hterms hstep)

theorem decode_codedBesselCombination (terms : List (ℕ × ℕ)) (y Mb : ℕ) :
    decodeBudgetRational (codedBesselCombination (terms, (y, Mb))) =
      (terms.map fun bt =>
        decodeBudgetRational bt.1 *
          besselRationalPartial (decodeBudgetRational bt.2 * decodeBudgetRational y) Mb).sum := by
  simp [codedBesselCombination, decode_sumRationalCodes, List.map_map, Function.comp_def,
    decode_mulRationalCode, decode_codedBesselPartial]

attribute [local irreducible] codedBesselCoeffSum codedBesselWeightedCoeffSum codedBesselCombination

/-- Uniform point-error code D = 1/T + codedTargetError(T,Y,N,Mt) + (∑|b|) * besselRemainder(Y,Mb). -/
def codedUpperPointError (p : UpperCodeCandidate) : ℕ :=
  let terms := p.1
  let Y := p.2.2.2.1
  let T := p.2.2.2.2.1
  let N := p.2.2.2.2.2.1
  let Mt := p.2.2.2.2.2.2.1
  let Mb := p.2.2.2.2.2.2.2.1
  let Tcode := natRationalCode T
  addRationalCode
    (addRationalCode (inverseRationalCode Tcode, codedTargetError (Tcode, (Y, (N, Mt)))),
     mulRationalCode (codedBesselCoeffSum terms, codedBesselRemainder (Y, Mb)))

theorem codedUpperPointError_primrec : Primrec codedUpperPointError := by
  let α := UpperCodeCandidate
  have hterms : Primrec (fun p : α => p.1) := Primrec.fst
  have hY : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hT : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hN : Primrec (fun p : α => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hMt : Primrec (fun p : α => p.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hMb : Primrec (fun p : α => p.2.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have hTc := natRationalCode_primrec.comp hT
  have h1 := inverseRationalCode_primrec.comp hTc
  have h2 := codedTargetError_primrec.comp (hTc.pair (hY.pair (hN.pair hMt)))
  have h3 := mulRationalCode_primrec.comp
    ((codedBesselCoeffSum_primrec.comp hterms).pair (codedBesselRemainder_primrec.comp (hY.pair hMb)))
  exact addRationalCode_primrec.comp ((addRationalCode_primrec.comp (h1.pair h2)).pair h3)

theorem decode_codedUpperPointError (terms : List (ℕ × ℕ)) (u v Y T N Mt Mb Ng m : ℕ) :
    decodeBudgetRational (codedUpperPointError (terms, (u, (v, (Y, (T, (N, (Mt, (Mb, (Ng, m)))))))))) =
      1 / (T : ℚ) +
      (1 / (T : ℚ) + (decodeBudgetRational Y + 2) * ((T : ℚ) - 1) ^ 2 / (N : ℚ) +
        ((T : ℚ) - 1) * besselRationalRemainder ((T : ℚ) * decodeBudgetRational Y) Mt) +
      (terms.map fun bt => |decodeBudgetRational bt.1|).sum *
        besselRationalRemainder (decodeBudgetRational Y) Mb := by
  simp [codedUpperPointError, decode_addRationalCode, decode_mulRationalCode,
    decode_inverseRationalCode, decode_natRationalCode, decode_codedTargetError,
    decode_codedBesselCoeffSum, decode_codedBesselRemainder, div_eq_mul_inv]

attribute [local irreducible] codedUpperPointError

def codedUpperGridCheck (p : UpperCodeCandidate) (i : ℕ) : ℕ × ℕ :=
  let terms := p.1
  let u := p.2.1
  let v := p.2.2.1
  let Y := p.2.2.2.1
  let T := p.2.2.2.2.1
  let N := p.2.2.2.2.2.1
  let Mt := p.2.2.2.2.2.2.1
  let Mb := p.2.2.2.2.2.2.2.1
  let Ng := p.2.2.2.2.2.2.2.2.1
  let Tcode := natRationalCode T
  let Ngcode := natRationalCode Ng
  let K := addRationalCode (Tcode, codedBesselWeightedCoeffSum terms)
  let delta := mulRationalCode (Y, inverseRationalCode Ngcode)
  let margin := mulRationalCode (addRationalCode (K, v), delta)
  let uMinusInvT := addRationalCode (u, negateRationalCode (inverseRationalCode Tcode))
  let q := mulRationalCode (mulRationalCode (natRationalCode i, Y), inverseRationalCode Ngcode)
  let approx := addRationalCode
    (codedTargetQuadrature (Tcode, (q, (N, Mt))),
     negateRationalCode (codedBesselCombination (terms, (q, Mb))))
  let lhs := addRationalCode (addRationalCode (absRationalCode approx, codedUpperPointError p), margin)
  let rhs := addRationalCode (uMinusInvT, mulRationalCode (v, q))
  (lhs, rhs)

theorem codedUpperGridCheck_primrec : Primrec₂ codedUpperGridCheck := by
  let α := UpperCodeCandidate
  have hp : Primrec (fun z : α × ℕ => z.1) := Primrec.fst
  have hi : Primrec (fun z : α × ℕ => z.2) := Primrec.snd
  have hterms : Primrec (fun z : α × ℕ => z.1.1) := Primrec.fst.comp hp
  have hu : Primrec (fun z : α × ℕ => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hp)
  have hv : Primrec (fun z : α × ℕ => z.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hY : Primrec (fun z : α × ℕ => z.1.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))
  have hT : Primrec (fun z : α × ℕ => z.1.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))
  have hN : Primrec (fun z : α × ℕ => z.1.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))))
  have hMt : Primrec (fun z : α × ℕ => z.1.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))))
  have hMb : Primrec (fun z : α × ℕ => z.1.2.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))))))
  have hNg : Primrec (fun z : α × ℕ => z.1.2.2.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))))))
  have hTc := natRationalCode_primrec.comp hT
  have hNgc := natRationalCode_primrec.comp hNg
  have hK := addRationalCode_primrec.comp (hTc.pair (codedBesselWeightedCoeffSum_primrec.comp hterms))
  have hdelta := mulRationalCode_primrec.comp (hY.pair (inverseRationalCode_primrec.comp hNgc))
  have hmargin := mulRationalCode_primrec.comp ((addRationalCode_primrec.comp (hK.pair hv)).pair hdelta)
  have huInvT := addRationalCode_primrec.comp (hu.pair (negateRationalCode_primrec.comp (inverseRationalCode_primrec.comp hTc)))
  have hq := mulRationalCode_primrec.comp
    ((mulRationalCode_primrec.comp ((natRationalCode_primrec.comp hi).pair hY)).pair
      (inverseRationalCode_primrec.comp hNgc))
  have happrox := addRationalCode_primrec.comp
    ((codedTargetQuadrature_primrec.comp (hTc.pair (hq.pair (hN.pair hMt)))).pair
      (negateRationalCode_primrec.comp (codedBesselCombination_primrec.comp (hterms.pair (hq.pair hMb)))))
  have hlhs := addRationalCode_primrec.comp
    ((addRationalCode_primrec.comp ((absRationalCode_primrec.comp happrox).pair (codedUpperPointError_primrec.comp hp))).pair
      hmargin)
  have hrhs := addRationalCode_primrec.comp (huInvT.pair (mulRationalCode_primrec.comp (hv.pair hq)))
  exact (hlhs.pair hrhs).to₂

attribute [local irreducible] codedUpperGridCheck

def upperCandidateChecks (p : UpperCodeCandidate) : List (ℕ × ℕ) :=
  let terms := p.1
  let u := p.2.1
  let v := p.2.2.1
  let Y := p.2.2.2.1
  let T := p.2.2.2.2.1
  let N := p.2.2.2.2.2.1
  let Mt := p.2.2.2.2.2.2.1
  let Mb := p.2.2.2.2.2.2.2.1
  let Ng := p.2.2.2.2.2.2.2.2.1
  let Tcode := natRationalCode T
  let scalarChecks : List (ℕ × ℕ) :=
    [(natRationalCode 0, u),
     (natRationalCode 0, v),
     (natRationalCode 0, Y),
     (natRationalCode 0, Tcode),
     (natRationalCode 0, natRationalCode N),
     (natRationalCode 0, natRationalCode Ng),
     (mulRationalCode (addRationalCode (natRationalCode 1, codedBesselCoeffSum terms),
        inverseRationalCode v), Y),
     (mulRationalCode (natRationalCode 2, mulRationalCode (Tcode, Y)),
        powRationalCode (natRationalCode (Mt + 1), 2)),
     (mulRationalCode (natRationalCode 2, Y),
        powRationalCode (natRationalCode (Mb + 1), 2))]
  let freqChecksLow := terms.map (fun bt => (natRationalCode 0, bt.2))
  let freqChecksHigh := terms.map (fun bt => (bt.2, natRationalCode 1))
  let gridChecks := (List.range (Ng + 1)).map (fun i => codedUpperGridCheck p i)
  scalarChecks ++ (freqChecksLow ++ (freqChecksHigh ++ gridChecks))

private theorem primrec_cons {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x :: g x) :=
  Primrec.list_cons.comp hf hg

theorem upperCandidateChecks_primrec : Primrec upperCandidateChecks := by
  let α := UpperCodeCandidate
  have hterms : Primrec (fun p : α => p.1) := Primrec.fst
  have hu : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hY : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hT : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hN : Primrec (fun p : α => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hMt : Primrec (fun p : α => p.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hMb : Primrec (fun p : α => p.2.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have hNg : Primrec (fun p : α => p.2.2.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
  have hTc := natRationalCode_primrec.comp hT
  have hNc := natRationalCode_primrec.comp hN
  have hNgc := natRationalCode_primrec.comp hNg
  have htailL := mulRationalCode_primrec.comp
    ((addRationalCode_primrec.comp ((Primrec.const (natRationalCode 1)).pair (codedBesselCoeffSum_primrec.comp hterms))).pair
      (inverseRationalCode_primrec.comp hv))
  have hgeomTL := mulRationalCode_primrec.comp
    ((Primrec.const (natRationalCode 2)).pair (mulRationalCode_primrec.comp (hTc.pair hY)))
  have hgeomTR := powRationalCode_primrec.comp
    ((natRationalCode_primrec.comp (Primrec.succ.comp hMt)).pair (Primrec.const 2))
  have hgeomBL := mulRationalCode_primrec.comp ((Primrec.const (natRationalCode 2)).pair hY)
  have hgeomBR := powRationalCode_primrec.comp
    ((natRationalCode_primrec.comp (Primrec.succ.comp hMb)).pair (Primrec.const 2))
  have hscalar : Primrec (fun p : α =>
      [(natRationalCode 0, p.2.1),
       (natRationalCode 0, p.2.2.1),
       (natRationalCode 0, p.2.2.2.1),
       (natRationalCode 0, natRationalCode p.2.2.2.2.1),
       (natRationalCode 0, natRationalCode p.2.2.2.2.2.1),
       (natRationalCode 0, natRationalCode p.2.2.2.2.2.2.2.2.1),
       (mulRationalCode (addRationalCode (natRationalCode 1, codedBesselCoeffSum p.1),
          inverseRationalCode p.2.2.1), p.2.2.2.1),
       (mulRationalCode (natRationalCode 2, mulRationalCode (natRationalCode p.2.2.2.2.1, p.2.2.2.1)),
          powRationalCode (natRationalCode (p.2.2.2.2.2.2.1 + 1), 2)),
       (mulRationalCode (natRationalCode 2, p.2.2.2.1),
          powRationalCode (natRationalCode (p.2.2.2.2.2.2.2.1 + 1), 2))]) :=
    primrec_cons ((Primrec.const (natRationalCode 0)).pair hu)
      (primrec_cons ((Primrec.const (natRationalCode 0)).pair hv)
      (primrec_cons ((Primrec.const (natRationalCode 0)).pair hY)
      (primrec_cons ((Primrec.const (natRationalCode 0)).pair hTc)
      (primrec_cons ((Primrec.const (natRationalCode 0)).pair hNc)
      (primrec_cons ((Primrec.const (natRationalCode 0)).pair hNgc)
      (primrec_cons (htailL.pair hY)
      (primrec_cons (hgeomTL.pair hgeomTR)
      (primrec_cons (hgeomBL.pair hgeomBR) (Primrec.const [])))))))))
  have hfreqL : Primrec (fun p : α => p.1.map (fun bt => (natRationalCode 0, bt.2))) :=
    Primrec.list_map hterms
      (((Primrec.const (natRationalCode 0)).pair (Primrec.snd.comp Primrec.snd)).to₂)
  have hfreqH : Primrec (fun p : α => p.1.map (fun bt => (bt.2, natRationalCode 1))) :=
    Primrec.list_map hterms
      (((Primrec.snd.comp Primrec.snd).pair (Primrec.const (natRationalCode 1))).to₂)
  have hgrid : Primrec (fun p : α => (List.range (p.2.2.2.2.2.2.2.2.1 + 1)).map (fun i => codedUpperGridCheck p i)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hNg)) codedUpperGridCheck_primrec
  exact Primrec.list_append.comp hscalar
    (Primrec.list_append.comp hfreqL (Primrec.list_append.comp hfreqH hgrid))

def upperCandidateAccept (p : UpperCodeCandidate) : Bool :=
  allRationalCodeLT (upperCandidateChecks p)

theorem upperCandidateAccept_primrec : Primrec upperCandidateAccept :=
  allRationalCodeLT_primrec.comp upperCandidateChecks_primrec

theorem upperCandidateAccept_correct (terms : List (ℕ × ℕ)) (u v Y T N Mt Mb Ng m : ℕ) :
    let p : UpperCodeCandidate := (terms, (u, (v, (Y, (T, (N, (Mt, (Mb, (Ng, m)))))))))
    upperCandidateAccept p = true ↔
      0 < decodeBudgetRational u ∧
      0 < decodeBudgetRational v ∧
      0 < decodeBudgetRational Y ∧
      0 < T ∧ 0 < N ∧ 0 < Ng ∧
      (1 + (terms.map fun bt => |decodeBudgetRational bt.1|).sum) / decodeBudgetRational v <
        decodeBudgetRational Y ∧
      2 * ((T : ℚ) * decodeBudgetRational Y) < ((Mt : ℚ) + 1) ^ 2 ∧
      2 * decodeBudgetRational Y < ((Mb : ℚ) + 1) ^ 2 ∧
      (∀ bt ∈ terms, 0 < decodeBudgetRational bt.2 ∧ decodeBudgetRational bt.2 < 1) ∧
      (∀ i ≤ Ng,
        let q : ℚ := (i : ℚ) * decodeBudgetRational Y / (Ng : ℚ)
        let approx : ℚ :=
          entropyTargetRationalQuadrature (T : ℚ) q N Mt -
            (terms.map fun bt =>
              decodeBudgetRational bt.1 * besselRationalPartial (decodeBudgetRational bt.2 * q) Mb).sum
        let K : ℚ := (T : ℚ) + (terms.map fun bt => |decodeBudgetRational bt.1| * decodeBudgetRational bt.2).sum
        let D : ℚ := decodeBudgetRational (codedUpperPointError p)
        |approx| + D + (K + decodeBudgetRational v) * (decodeBudgetRational Y / (Ng : ℚ)) <
          decodeBudgetRational u - 1 / (T : ℚ) + decodeBudgetRational v * q) := by
  intro p
  have hgrid_iff :
      (∀ pair ∈ (List.range (Ng + 1)).map (fun i => codedUpperGridCheck p i),
        decodeBudgetRational pair.1 < decodeBudgetRational pair.2) ↔
      (∀ i ≤ Ng,
        let q : ℚ := (i : ℚ) * decodeBudgetRational Y / (Ng : ℚ)
        let approx : ℚ :=
          entropyTargetRationalQuadrature (T : ℚ) q N Mt -
            (terms.map fun bt =>
              decodeBudgetRational bt.1 * besselRationalPartial (decodeBudgetRational bt.2 * q) Mb).sum
        let K : ℚ := (T : ℚ) + (terms.map fun bt => |decodeBudgetRational bt.1| * decodeBudgetRational bt.2).sum
        let D : ℚ := decodeBudgetRational (codedUpperPointError p)
        |approx| + D + (K + decodeBudgetRational v) * (decodeBudgetRational Y / (Ng : ℚ)) <
          decodeBudgetRational u - 1 / (T : ℚ) + decodeBudgetRational v * q) := by
    simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun i _ => ?_
    simp [codedUpperGridCheck, p, decode_addRationalCode, decode_mulRationalCode,
      decode_negateRationalCode, decode_inverseRationalCode, decode_natRationalCode,
      decode_absRationalCode, decode_codedTargetQuadrature, decode_codedBesselCombination,
      decode_codedBesselWeightedCoeffSum, div_eq_mul_inv, sub_eq_add_neg]
  simp only [upperCandidateAccept, allRationalCodeLT_correct, upperCandidateChecks,
    List.mem_append, p]
  constructor
  · intro h
    have hscalar : ∀ x ∈ [(natRationalCode 0, u), (natRationalCode 0, v), (natRationalCode 0, Y),
        (natRationalCode 0, natRationalCode T), (natRationalCode 0, natRationalCode N),
        (natRationalCode 0, natRationalCode Ng),
        (mulRationalCode (addRationalCode (natRationalCode 1, codedBesselCoeffSum terms),
          inverseRationalCode v), Y),
        (mulRationalCode (natRationalCode 2, mulRationalCode (natRationalCode T, Y)),
          powRationalCode (natRationalCode (Mt + 1), 2)),
        (mulRationalCode (natRationalCode 2, Y),
          powRationalCode (natRationalCode (Mb + 1), 2))],
        decodeBudgetRational x.1 < decodeBudgetRational x.2 :=
      fun x hx => h x (Or.inl hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      decode_natRationalCode, decode_mulRationalCode, decode_addRationalCode,
      decode_inverseRationalCode, decode_powRationalCode, decode_codedBesselCoeffSum,
      Nat.cast_zero, Nat.cast_pos, Nat.cast_add, Nat.cast_one] at hscalar
    obtain ⟨hu, hv, hY, hT, hN, hNg, htail, hMt, hMb⟩ := hscalar
    refine ⟨hu, hv, hY, hT, hN, hNg, by simpa [div_eq_mul_inv] using htail, hMt, hMb, ?_, ?_⟩
    · intro bt hbt
      have h1 := h (natRationalCode 0, bt.2) (Or.inr (Or.inl (List.mem_map_of_mem hbt)))
      have h2 := h (bt.2, natRationalCode 1) (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hbt))))
      simpa [decode_natRationalCode] using And.intro h1 h2
    · exact hgrid_iff.mp (fun pair hpair => h pair (Or.inr (Or.inr (Or.inr hpair))))
  · rintro ⟨hu, hv, hY, hT, hN, hNg, htail, hMt, hMb, hfreq, hgrid⟩ x hx
    rcases hx with hx | hx | hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [decode_natRationalCode, decode_mulRationalCode, decode_addRationalCode,
          decode_inverseRationalCode, decode_powRationalCode, decode_codedBesselCoeffSum,
          div_eq_mul_inv] at * <;> assumption
    · rcases List.mem_map.mp hx with ⟨bt, hbt, rfl⟩
      simpa [decode_natRationalCode] using (hfreq bt hbt).1
    · rcases List.mem_map.mp hx with ⟨bt, hbt, rfl⟩
      simpa [decode_natRationalCode] using (hfreq bt hbt).2
    · exact hgrid_iff.mpr hgrid x hx

run_cmd do
  for declaration in #[``codedBesselCoeffSum_primrec, ``decode_codedBesselCoeffSum,
      ``codedBesselWeightedCoeffSum_primrec, ``decode_codedBesselWeightedCoeffSum,
      ``codedBesselCombination_primrec, ``decode_codedBesselCombination,
      ``codedUpperPointError_primrec, ``decode_codedUpperPointError,
      ``codedUpperGridCheck_primrec, ``upperCandidateChecks_primrec,
      ``upperCandidateAccept_primrec, ``upperCandidateAccept_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
