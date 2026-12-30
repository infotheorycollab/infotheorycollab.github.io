import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSourceMaximum
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceSlopeLP

/-! # Tie the bounded maximum scan to the original encoded distortion slots -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMaximum

open RationalRegisters SourceRationalTemplate
open ReducerPositiveMinimum (Source)

/-- Original distortion field ordinals in the canonical binary source layout. -/
def firstTableSlots (k l : ℕ) : List (RationalField k l) :=
  (List.ofFn fun x : Fin k => List.ofFn fun y : Fin k => SourceSlopeLP.firstDistortion (k := k) (l := l) (finProdFinEquiv (x, y))).flatten

def secondTableSlots (k l : ℕ) : List (RationalField k l) :=
  (List.ofFn fun x : Fin l => List.ofFn fun y : Fin l => SourceSlopeLP.secondDistortion (k := k) (l := l) (finProdFinEquiv (x, y))).flatten

theorem firstTableSlots_values (I : RationalTwoWayInput) :
    (firstTableSlots I.k I.l).map (fieldValue I) = rationalTableEntries I.d₁ := by
  simp only [firstTableSlots, rationalTableEntries, List.map_flatten, List.map_ofFn, Function.comp_def,
    SourceSlopeLP.firstDistortion_value, Equiv.symm_apply_apply]

theorem secondTableSlots_values (I : RationalTwoWayInput) :
    (secondTableSlots I.k I.l).map (fieldValue I) = rationalTableEntries I.d₂ := by
  simp only [secondTableSlots, rationalTableEntries, List.map_flatten, List.map_ofFn, Function.comp_def,
    SourceSlopeLP.secondDistortion_value, Equiv.symm_apply_apply]

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l : ℕ}

/-- The original source-word installation chooses the uniform physical addresses.
The zero seed and difference workspace are separate from every distortion word. -/
def distortionSources (location : RationalField k l ↪ R) (best difference : R)
    (hBest : ∀ i, location i ≠ best) (hDiff : ∀ i, location i ≠ difference) :
    List (Source best difference) :=
  (firstTableSlots k l ++ secondTableSlots k l).map (fun i => ⟨location i, hBest i, hDiff i⟩)

omit [DecidableEq R] [Fintype R] in
theorem distortionSources_values (I : RationalTwoWayInput) (location : RationalField I.k I.l ↪ R) (best difference : R)
    (hBest : ∀ i, location i ≠ best) (hDiff : ∀ i, location i ≠ difference) (s : RegisterState R)
    (hSource : ∀ i, s.bank (location i) = fieldValue I i) :
    (distortionSources location best difference hBest hDiff).map (fun f => s.bank f.val) =
      rationalTableEntries I.d₁ ++ rationalTableEntries I.d₂ := by
  have hMap : (firstTableSlots I.k I.l ++ secondTableSlots I.k I.l).map (fun i => s.bank (location i)) =
      (firstTableSlots I.k I.l ++ secondTableSlots I.k I.l).map (fieldValue I) :=
    List.map_congr_left (fun i _ => hSource i)
  change List.map (fun f : { r : R // r ≠ best ∧ r ≠ difference } => s.bank f.val)
    (List.map (fun i => (⟨location i, hBest i, hDiff i⟩ : { r : R // r ≠ best ∧ r ≠ difference }))
      (firstTableSlots I.k I.l ++ secondTableSlots I.k I.l)) = _
  simp only [List.map_map, Function.comp_def]
  rw [hMap, List.map_append, firstTableSlots_values, secondTableSlots_values]

/-- Compute the exact canonical Dmax word, with a deadline over the actual
encoded source word widths. All other source, threshold and grid slots are
retained through `result_other`. -/
def distortionInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (location : RationalField I.k I.l ↪ R) (best difference : R)
    (hBest : ∀ i, location i ≠ best) (hDiff : ∀ i, location i ≠ difference) (hBD : best ≠ difference)
    (s : RegisterState R) {B : ℕ} (hBank : BankFits B s) (hStart : s.bank best = 0)
    (hSource : ∀ i, s.bank (location i) = fieldValue I i) :
    let inputs := distortionSources location best difference hBest hDiff
    ((routine solver inputs).Runs (memory solver s) (memory solver (result inputs s))
      (inputs.length * visitTime solver B + 1)) ×
    PLift (BankFits (2 * B + 1) (result inputs s) ∧
      (result inputs s).bank best = I.Dmax ∧
      (∀ f, f ≠ best → f ≠ difference → (result inputs s).bank f = s.bank f)) := by
  let inputs := distortionSources location best difference hBest hDiff
  have run := inTime solver hBD inputs s hBank
  exact ⟨run.1, ⟨⟨run.2.down, result_distortionMaximum hBD inputs s I hStart
    (distortionSources_values I location best difference hBest hDiff s hSource),
    fun _ hB hD => result_other inputs s hB hD⟩⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMaximum
