import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarGenieBound
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedRate
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMixedTail

/-! From selected-leaf overlap bounds to actual SC and SSC block-error bounds. -/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
namespace PrunedCircuit

/-- The information leaves represented by the pruned tree. -/
def keeps : {m : ℕ} → PrunedCircuit m → Word m → Prop
  | _, .zero _, _ => False
  | _, .wires _, _ => True
  | _, .mixed left right, w =>
    let v := (headWords _).symm w
    if v.1 then right.keeps v.2 else left.keeps v.2

@[simp] theorem keeps_cons_false {m : ℕ} (left right : PrunedCircuit m) (w : Word m) :
    (mixed left right).keeps (Fin.cons false w) ↔ left.keeps w := by
  change (mixed left right).keeps (headWords m (false, w)) ↔ _
  simp [keeps]

@[simp] theorem keeps_cons_true {m : ℕ} (left right : PrunedCircuit m) (w : Word m) :
    (mixed left right).keeps (Fin.cons true w) ↔ right.keeps w := by
  change (mixed left right).keeps (headWords m (true, w)) ↔ _
  simp [keeps]

theorem keeps_compile (m : ℕ) (p : Word m → Prop) (w : Word m) : (compile m p).keeps w ↔ p w := by
  classical
  induction m with
  | zero =>
    rw [compile, Subsingleton.elim w (fun i => Fin.elim0 i)]
    split <;> simp_all [keeps]
  | succ m ih =>
    rw [compile]
    split_ifs with hyes hno
    · simp [keeps, hyes]
    · simp [keeps, hno]
    · obtain ⟨⟨b, u⟩, rfl⟩ := (headWords m).surjective w
      cases b
      · exact (keeps_cons_false _ _ _).trans (ih (headSlice p false) u)
      · exact (keeps_cons_true _ _ _).trans (ih (headSlice p true) u)

private theorem keeps_fullRateZero (m : ℕ) (w : Word m) : ¬(becFullRateZero m).keeps w := by
  induction m with
  | zero => exact id
  | succ m ih =>
    obtain ⟨⟨b, u⟩, rfl⟩ := (headWords m).surjective w
    cases b
    · exact fun h => ih u ((keeps_cons_false _ _ _).1 h)
    · exact fun h => ih u ((keeps_cons_true _ _ _).1 h)

private theorem keeps_fullRateOne (m : ℕ) (w : Word m) : (becFullRateOne m).keeps w := by
  induction m with
  | zero => trivial
  | succ m ih =>
    obtain ⟨⟨b, u⟩, rfl⟩ := (headWords m).surjective w
    cases b
    · exact (keeps_cons_false _ _ _).2 (ih u)
    · exact (keeps_cons_true _ _ _).2 (ih u)

theorem keeps_expanded {m : ℕ} (c : PrunedCircuit m) (w : Word m) : (becExpandedSC c).keeps w ↔ c.keeps w := by
  induction c with
  | zero m => exact iff_false_intro (keeps_fullRateZero m w)
  | wires m => exact iff_true_intro (keeps_fullRateOne m w)
  | @mixed m left right ihL ihR =>
    obtain ⟨⟨b, u⟩, rfl⟩ := (headWords m).surjective w
    cases b
    · exact (keeps_cons_false _ _ _).trans ((ihL u).trans (keeps_cons_false _ _ _).symm)
    · exact (keeps_cons_true _ _ _).trans ((ihR u).trans (keeps_cons_true _ _ _).symm)

theorem signChecks_le_blockLength {m : ℕ} (c : PrunedCircuit m) : c.sscSignChecks ≤ 2 ^ m := by
  induction c with
  | zero => simp [sscSignChecks]
  | wires => simp [sscSignChecks]
  | mixed left right ihL ihR =>
    simpa only [sscSignChecks, pow_succ, Nat.mul_two] using Nat.add_le_add ihL ihR

end PrunedCircuit

/-- The all-minus descendant witnesses the overlap threshold at a whole Rate-1 block. -/
theorem activeNodeOverlapBelow_of_leafThreshold {m : ℕ} (c : PrunedCircuit m)
    (μ : ProbabilityMeasure OverlapLabel) {τ : ℝ}
    (h : ∀ w, c.keeps w → mixtureOverlap (mixturePath μ w) < τ) : activeNodeOverlapBelow c μ τ := by
  induction c generalizing μ with
  | zero => trivial
  | wires m =>
    have h' := h (fun _ => false) trivial
    rw [mixturePath, List.ofFn_const] at h'
    exact (mixtureOverlap_lt_of_allMinus_lt μ m τ h').le
  | @mixed m left right ihL ihR =>
    exact ⟨ihL (minusOverlapMixture μ) (fun w hw => by
      simpa only [mixturePath, List.ofFn_cons, syntheticPrefix] using h (Fin.cons false w) ((PrunedCircuit.keeps_cons_false _ _ _).2 hw)),
      ihR (plusOverlapMixture μ) (fun w hw => by
        simpa only [mixturePath, List.ofFn_cons, syntheticPrefix] using h (Fin.cons true w) ((PrunedCircuit.keeps_cons_true _ _ _).2 hw))⟩

/-- Actual conditional block error for a fixed transmitted message, sampled
using independent BMS observations in coordinates aligned with the codeword. -/
noncomputable def fixedBmsBlockError {m : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    (transmit decoder : PrunedCircuit m) (x : BecMessage transmit) : ℝ :=
  let word := becEncodeMessage transmit x
  (memorylessSigns (signedBscMeasure μ).toMeasure m).real
    {y | likelihoodSsc decoder (alignLikelihood word y) ≠ word}

/-- Any block error occurs among the genied sign failures. The result is uniform
over the transmitted word. -/
theorem fixedBmsBlockError_le {m : ℕ} (μ : ProbabilityMeasure OverlapLabel) (c : PrunedCircuit m)
    (x : BecMessage c) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ w, c.keeps w → mixtureOverlap (mixturePath μ w) < τ) :
    fixedBmsBlockError μ c c x ≤ (2 : ℝ) ^ m * τ := by
  unfold fixedBmsBlockError
  have hsub : {y | likelihoodSsc c (alignLikelihood (becEncodeMessage c x) y) ≠ becEncodeMessage c x} ⊆
      {y | ¬alignedSuccess c y} := by
    intro y herr hy
    have hp := (geniePositive_iff_alignedSuccess c x (alignLikelihood (becEncodeMessage c x) y)).2
      (by simpa only [alignLikelihood_involutive] using hy)
    exact herr (likelihoodSsc_correct_of_geniePositive c x _ hp)
  have hfin : (memorylessSigns (signedBscMeasure μ).toMeasure m) {y | ¬alignedSuccess c y} ≠ ⊤ := by
    unfold memorylessSigns
    exact measure_ne_top _ _
  refine (measureReal_mono hsub hfin).trans ((memorylessSigns_genieFailure_le c μ τ
    (activeNodeOverlapBelow_of_leafThreshold c μ h)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ hτ
  exact_mod_cast c.signChecks_le_blockLength

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
