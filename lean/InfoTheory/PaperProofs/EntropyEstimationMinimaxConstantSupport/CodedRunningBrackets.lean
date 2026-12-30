import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeExtrema
import Mathlib.Computability.Partrec
import Mathlib.Tactic

/-! Computable running extrema of a sequence of rational codes. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def runningMaxRationalCode (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (f 0) (fun k previous => maxRationalCode (previous, f (k+1))) n

def runningMinRationalCode (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (f 0) (fun k previous => minRationalCode (previous, f (k+1))) n

theorem runningMaxRationalCode_computable {f : ℕ → ℕ} (hf : Computable f) :
    Computable (runningMaxRationalCode f) := by
  have step : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) => maxRationalCode (q.2, f (q.1+1))) := by
    exact (maxRationalCode_primrec.to_comp.comp
      ((Computable.snd.comp Computable.snd).pair
        (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))).to₂
  exact Computable.nat_rec Computable.id (Computable.const (f 0)) step

theorem runningMinRationalCode_computable {f : ℕ → ℕ} (hf : Computable f) :
    Computable (runningMinRationalCode f) := by
  have step : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) => minRationalCode (q.2, f (q.1+1))) := by
    exact (minRationalCode_primrec.to_comp.comp
      ((Computable.snd.comp Computable.snd).pair
        (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))).to₂
  exact Computable.nat_rec Computable.id (Computable.const (f 0)) step

theorem runningMaxRationalCode_mono (f : ℕ → ℕ) :
    Monotone (fun n => decodeBudgetRational (runningMaxRationalCode f n)) := by
  apply monotone_nat_of_le_succ
  intro n
  change decodeBudgetRational (runningMaxRationalCode f n) ≤
    decodeBudgetRational (maxRationalCode (runningMaxRationalCode f n, f (n+1)))
  rw [decode_maxRationalCode]
  exact le_max_left _ _

theorem runningMinRationalCode_antitone (f : ℕ → ℕ) :
    Antitone (fun n => decodeBudgetRational (runningMinRationalCode f n)) := by
  apply antitone_nat_of_succ_le
  intro n
  change decodeBudgetRational (minRationalCode (runningMinRationalCode f n, f (n+1))) ≤
    decodeBudgetRational (runningMinRationalCode f n)
  rw [decode_minRationalCode]
  exact min_le_left _ _

run_cmd do
  for declaration in #[``runningMaxRationalCode_computable, ``runningMinRationalCode_computable,
      ``runningMaxRationalCode_mono, ``runningMinRationalCode_antitone] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
