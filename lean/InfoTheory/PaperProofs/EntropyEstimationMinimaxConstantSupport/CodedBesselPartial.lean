import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedCosineTaylor
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BesselComputability

/-! Exact primitive-recursive code for the rational Bessel partial sum. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] mulRationalCode negateRationalCode inverseRationalCode
  powRationalCode natRationalCode sumRationalCodes

def codedBesselTerm (p : ℕ × ℕ) : ℕ :=
  mulRationalCode (powRationalCode (negateRationalCode p.1,p.2),
    inverseRationalCode (powRationalCode (natRationalCode p.2.factorial,2)))

theorem codedBesselTerm_primrec : Primrec codedBesselTerm := by
  have hz : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hi : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hnum := powRationalCode_primrec.comp ((negateRationalCode_primrec.comp hz).pair hi)
  have hfac := natRationalCode_primrec.comp (nat_factorial_primrec.comp hi)
  have hden := inverseRationalCode_primrec.comp (powRationalCode_primrec.comp (hfac.pair (Primrec.const 2)))
  exact mulRationalCode_primrec.comp (hnum.pair hden)

theorem decode_codedBesselTerm (z i : ℕ) :
    decodeBudgetRational (codedBesselTerm (z,i)) =
      (-decodeBudgetRational z)^i / (i.factorial : ℚ)^2 := by
  simp [codedBesselTerm, decode_mulRationalCode, decode_powRationalCode,
    decode_negateRationalCode, decode_inverseRationalCode, decode_natRationalCode, div_eq_mul_inv]

def codedBesselPartial (p : ℕ × ℕ) : ℕ :=
  sumRationalCodes ((List.range p.2).map (fun i => codedBesselTerm (p.1,i)))

theorem codedBesselPartial_primrec : Primrec codedBesselPartial := by
  have hlist : Primrec (fun p : ℕ × ℕ => List.range p.2) := Primrec.list_range.comp Primrec.snd
  have hterm : Primrec₂ (fun (p : ℕ × ℕ) (i : ℕ) => codedBesselTerm (p.1,i)) :=
    (codedBesselTerm_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map hlist hterm)

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem decode_codedBesselPartial (z M : ℕ) :
    decodeBudgetRational (codedBesselPartial (z,M)) = besselRationalPartial (decodeBudgetRational z) M := by
  simp only [codedBesselPartial, decode_sumRationalCodes, List.map_map, Function.comp_def,
    decode_codedBesselTerm, list_range_sum, besselRationalPartial]

run_cmd do
  for declaration in #[``codedBesselTerm_primrec, ``decode_codedBesselTerm,
      ``codedBesselPartial_primrec, ``decode_codedBesselPartial] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
