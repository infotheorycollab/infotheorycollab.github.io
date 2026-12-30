import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PrimitiveFactorial
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineRationalTaylor
import Mathlib.Computability.Primrec.List

/-! Primitive-recursive exact natural codes for rational cosine Taylor sums. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode powRationalCode natRationalCode sumRationalCodes

def codedCosDerivative (k : ℕ) : ℕ :=
  if k%2=0 then powRationalCode (negateRationalCode (natRationalCode 1),k/2)
  else natRationalCode 0

theorem codedCosDerivative_primrec : Primrec codedCosDerivative := by
  have he : PrimrecPred (fun k : ℕ => k%2=0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  exact Primrec.ite he (powRationalCode_primrec.comp
    ((Primrec.const (negateRationalCode (natRationalCode 1))).pair
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))) (Primrec.const (natRationalCode 0))

theorem decode_codedCosDerivative (k : ℕ) :
    decodeBudgetRational (codedCosDerivative k) = rationalCosDerivative k := by
  by_cases h : k%2=0 <;>
    simp [codedCosDerivative, rationalCosDerivative, h, decode_powRationalCode,
      decode_negateRationalCode, decode_natRationalCode]

def codedCosTerm (p : ℕ × ℕ) : ℕ :=
  mulRationalCode (mulRationalCode (codedCosDerivative p.2,powRationalCode (p.1,p.2)),
    inverseRationalCode (natRationalCode p.2.factorial))

theorem codedCosTerm_primrec : Primrec codedCosTerm := by
  have hder : Primrec (fun p : ℕ × ℕ => codedCosDerivative p.2) :=
    codedCosDerivative_primrec.comp Primrec.snd
  have hpow : Primrec (fun p : ℕ × ℕ => powRationalCode p) := powRationalCode_primrec
  have hfac : Primrec (fun p : ℕ × ℕ => inverseRationalCode (natRationalCode p.2.factorial)) :=
    inverseRationalCode_primrec.comp (natRationalCode_primrec.comp
      (nat_factorial_primrec.comp Primrec.snd))
  exact mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp (hder.pair hpow)).pair hfac)

theorem decode_codedCosTerm (z k : ℕ) :
    decodeBudgetRational (codedCosTerm (z,k)) =
      rationalCosDerivative k * (decodeBudgetRational z)^k / (k.factorial : ℚ) := by
  simp [codedCosTerm, decode_mulRationalCode, decode_inverseRationalCode,
    decode_natRationalCode, decode_codedCosDerivative, decode_powRationalCode, div_eq_mul_inv]

def codedCosTaylor (p : ℕ × ℕ) : ℕ :=
  sumRationalCodes ((List.range (p.2+1)).map (fun k => codedCosTerm (p.1,k)))

theorem codedCosTaylor_primrec : Primrec codedCosTaylor := by
  have hlist : Primrec (fun p : ℕ × ℕ => List.range (p.2+1)) :=
    Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  have hterm : Primrec₂ (fun (p : ℕ × ℕ) (k : ℕ) => codedCosTerm (p.1,k)) :=
    (codedCosTerm_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map hlist hterm)

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem decode_codedCosTaylor (z n : ℕ) :
    decodeBudgetRational (codedCosTaylor (z,n)) = rationalCosTaylor (decodeBudgetRational z) n := by
  simp only [codedCosTaylor, decode_sumRationalCodes, List.map_map, Function.comp_def,
    decode_codedCosTerm, list_range_sum, rationalCosTaylor]

run_cmd do
  for declaration in #[``codedCosDerivative_primrec, ``decode_codedCosDerivative,
      ``codedCosTerm_primrec, ``decode_codedCosTerm, ``codedCosTaylor_primrec,
      ``decode_codedCosTaylor] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
