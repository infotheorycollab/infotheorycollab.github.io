import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputablePointUpper

/-! A primitive-recursive exact code for the paper's rational point enclosure. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedSpectrumCoefficients codedCoefficientMajorant codedDerivativeMajorant
  codedFrequencyQuadrature codedFiniteCosineError codedFrequencyError codedPiLower codedPiUpper
  codedPointUpperAssembly

/-- Input: candidate coefficient codes, l, u, r, N, n, k. -/
def codedPointUpper (p : List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))) : ℕ :=
  let cs := p.1
  let l := p.2.1
  let u := p.2.2.1
  let r := p.2.2.2.1
  let N := p.2.2.2.2.1
  let n := p.2.2.2.2.2.1
  let k := p.2.2.2.2.2.2
  let data := (cs,(l,(u,(r,(N,n)))))
  let spec := codedSpectrumCoefficients (cs,(l,u))
  let M := codedCoefficientMajorant (spec,u)
  let D := codedDerivativeMajorant (spec,u)
  let A := codedFrequencyQuadrature data
  let E := codedFiniteCosineError data
  let F := codedFrequencyError (M,(D,(l,(u,(r,(E,N))))))
  codedPointUpperAssembly (A,(F,(codedPiLower k,codedPiUpper k)))

theorem codedPointUpper_primrec : Primrec codedPointUpper := by
  let α := List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hN : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hn : Primrec (fun p : α => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hk : Primrec (fun p : α => p.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hdata := hc.pair (hl.pair (hu.pair (hr.pair (hN.pair hn))))
  have hs := codedSpectrumCoefficients_primrec.comp (hc.pair (hl.pair hu))
  have hM := codedCoefficientMajorant_primrec.comp (hs.pair hu)
  have hD := codedDerivativeMajorant_primrec.comp (hs.pair hu)
  have hA := codedFrequencyQuadrature_primrec.comp hdata
  have hE := codedFiniteCosineError_primrec.comp hdata
  have hF := codedFrequencyError_primrec.comp (hM.pair (hD.pair (hl.pair (hu.pair (hr.pair (hE.pair hN))))))
  exact codedPointUpperAssembly_primrec.comp (hA.pair (hF.pair
    ((codedPiLower_primrec.comp hk).pair (codedPiUpper_primrec.comp hk))))

theorem decode_codedPointUpper (cs : List ℕ) (l u r N n k : ℕ) :
    decodeBudgetRational (codedPointUpper (cs,(l,(u,(r,(N,(n,k))))))) =
      executablePointUpper (decodeBudgetRational l) (decodeBudgetRational u)
        (decodeBudgetRational r) (cs.map decodeBudgetRational) N n k := by
  unfold codedPointUpper
  apply codedPointUpperAssembly_matches
  · exact decode_codedFrequencyQuadrature cs l u r N n
  · rw [codedFrequencyError_matches]
    · rw [decode_codedFiniteCosineError]
    · rw [decode_codedCoefficientMajorant, codedSpectrumCoefficients_correct]
    · rw [decode_codedDerivativeMajorant, codedSpectrumCoefficients_correct]
  · exact decode_codedPiLower k
  · exact decode_codedPiUpper k

run_cmd do
  for declaration in #[``codedPointUpper_primrec, ``decode_codedPointUpper] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
