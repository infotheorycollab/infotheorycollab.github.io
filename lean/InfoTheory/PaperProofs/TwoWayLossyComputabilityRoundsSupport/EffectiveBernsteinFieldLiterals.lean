import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldProgram
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLoadedBernsteinLiterals

/-! # Install the alphabet-dependent uniform point and curvature denominator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Register dimension persistent uniform)
open BernsteinFields (readView readView_fits installed_fits)

variable {R : Type} {k l : ℕ}

def literalKeys (k l : ℕ) : List (Register k l) :=
  .persistent .curvatureDenominator :: (List.finRange (dimension k l)).map Register.uniform

private def literalValue (k l : ℕ) : Register k l → ℚ
  | .persistent .curvatureDenominator => 16 * ((dimension k l : ℚ) + 1)
  | .uniform i => bernsteinUniformPoint k l i
  | _ => 0

private theorem literalKeys_nodup (k l : ℕ) : (literalKeys k l).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · simp
  · exact (List.nodup_finRange (dimension k l)).map (fun _ _ h => Register.uniform.inj h)

/-- A fixed alphabet-only bound on the register height of the new literals. -/
def fieldLiteralWidth (k l : ℕ) : ℕ := 16 * (dimension k l + 1) + k + l

private theorem literalValue_fits (k l : ℕ) {r : Register k l} (h : r ∈ literalKeys k l) :
    BernsteinRatHeight (literalValue k l r) (fieldLiteralWidth k l) := by
  rcases List.mem_cons.mp h with same | inUniform
  · subst r
    have hNat : BernsteinRatHeight ((16 * (dimension k l + 1) : ℕ) : ℚ) (16 * (dimension k l + 1)) :=
      BernsteinRatHeight.natCast (Nat.le_of_lt (Nat.lt_two_pow_self (n := _)))
    simpa [literalValue] using hNat.mono (by unfold fieldLiteralWidth; omega)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp inUniform
    have hK : BernsteinRatHeight (k : ℚ) k := BernsteinRatHeight.natCast (Nat.le_of_lt (Nat.lt_two_pow_self (n := _)))
    have hL : BernsteinRatHeight (l : ℚ) l := BernsteinRatHeight.natCast (Nat.le_of_lt (Nat.lt_two_pow_self (n := _)))
    change BernsteinRatHeight (bernsteinUniformPoint k l i) (fieldLiteralWidth k l)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [bernsteinUniformPoint] using (BernsteinRatHeight.one.div hK).mono (by unfold fieldLiteralWidth; omega)
    · simpa [bernsteinUniformPoint] using (BernsteinRatHeight.one.div hL).mono (by unfold fieldLiteralWidth; omega)

variable [DecidableEq R] [Fintype R]

private def localLiterals (s : RegisterState (Register k l)) : RegisterState (Register k l) :=
  LoadedBernsteinLiterals.initialized (literalValue k l) (literalKeys k l) s

noncomputable def fieldLiterals (e : Bank k l ↪ R) (s : RegisterState R) : RegisterState R :=
  installed (core e) s.bank (localLiterals (readView (core e) s))

def fieldLiteralsRoutine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) : Routine (Alphabet solver R) :=
  RoutineTapeEmbedding.routine (registerWiring solver (core e))
    (LoadedBernsteinLiterals.routine solver (literalValue k l) (literalKeys k l))

def fieldLiteralsTime (k l B : ℕ) : ℕ := LoadedBernsteinLiterals.budget (literalKeys k l).length B

theorem fieldLiterals_uniform (e : Bank k l ↪ R) (s : RegisterState R) (i : Fin (dimension k l)) :
    (fieldLiterals e s).bank (uniform (core e) i) = bernsteinUniformPoint k l i := by
  change (fieldLiterals e s).bank (core e (.uniform i)) = _
  exact (installed_at (core e) s.bank (localLiterals (readView (core e) s)) (.uniform i)).trans
    (LoadedBernsteinLiterals.initialized_at (literalValue k l) (readView (core e) s)
      (keys := literalKeys k l) (r := .uniform i) (by simp [literalKeys]))

theorem fieldLiterals_denominator (e : Bank k l ↪ R) (s : RegisterState R) :
    (fieldLiterals e s).bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1) := by
  change (fieldLiterals e s).bank (core e (.persistent .curvatureDenominator)) = _
  exact (installed_at (core e) s.bank (localLiterals (readView (core e) s)) (.persistent .curvatureDenominator)).trans
    (LoadedBernsteinLiterals.initialized_at (literalValue k l) (readView (core e) s)
      (keys := literalKeys k l) (r := .persistent .curvatureDenominator) (by simp [literalKeys]))

theorem fieldLiterals_preserves (e : Bank k l ↪ R) (s : RegisterState R) {r : R}
    (outside : r ∉ (literalKeys k l).map (core e)) : (fieldLiterals e s).bank r = s.bank r := by
  by_cases used : r ∈ Set.range (core e)
  · obtain ⟨f, rfl⟩ := used
    rw [fieldLiterals, installed_at]
    exact LoadedBernsteinLiterals.initialized_other (literalValue k l) (readView (core e) s)
      (keys := literalKeys k l) (r := f) (fun h => outside (List.mem_map_of_mem h))
  · exact installed_other _ _ _ used

theorem fieldLiterals_fits {B C : ℕ} (e : Bank k l ↪ R) (s : RegisterState R) (fit : BankFits B s)
    (hBC : B ≤ C) (literalBound : fieldLiteralWidth k l ≤ C) : BankFits C (fieldLiterals e s) := by
  have before := readView_fits (core e) fit
  have localFit : BankFits C (localLiterals (readView (core e) s)) :=
    LoadedBernsteinLiterals.initialized_fits before hBC (fun r h => (literalValue_fits k l h).mono literalBound)
  exact installed_fits (core e) (fit.mono hBC) localFit

noncomputable def fieldLiteralsInTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (s : RegisterState R)
    {B : ℕ} (fit : BankFits B s) :
    (fieldLiteralsRoutine solver e).Runs (memory solver s) (memory solver (fieldLiterals e s))
      (fieldLiteralsTime k l B) :=
  registerRunFromInTime solver (core e) _ s
    (LoadedBernsteinLiterals.inTime solver _ _ _ (readView_fits (core e) fit) (literalKeys_nodup k l))
    (fun _ => rfl) rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
