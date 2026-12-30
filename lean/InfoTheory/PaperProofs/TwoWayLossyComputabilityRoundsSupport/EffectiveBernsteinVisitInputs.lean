import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPhysicalLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceWidth
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerDistortionSlots
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateEnvelopeMesh
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyRegisters

/-! # Connect the ordered dual-grid words to the physical Bernstein input bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (persistent)
open BernsteinFieldBank.Prefix
open BernsteinFields (readView)

private def visitInputSlot (k l : ℕ) : RateEnvelopeInput.Field → PhysicalBank k l
  | .cutoff => persistent (core (physicalFields k l)) .rewardUpper
  | .distortion => .inr (.inr (.inr 0))
  | .penalty₁ => persistent (core (physicalFields k l)) .penalty₁
  | .penalty₂ => persistent (core (physicalFields k l)) .penalty₂
  | .tolerance => .inr (.inr (.inr 1))
  | .alphabetProduct => .inr (.inr (.inr 2))
  | .eight => persistent (core (physicalFields k l)) .eight
  | .slope => persistent (core (physicalFields k l)) .slope
  | .epsilon => persistent (core (physicalFields k l)) .tolerance
  | .work => .inr (.inr (.inr 3))

/-- These six arithmetic instructions put the common-max slope and the scaled
tolerance directly on the same tapes read by the header generator. -/
def visitInputFields (k l : ℕ) : RateEnvelopeInput.Field ↪ PhysicalBank k l :=
  ⟨visitInputSlot k l, by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h⟩

def visitInputCode (k l : ℕ) : List (Instruction (PhysicalBank k l)) :=
  let e := visitInputFields k l
  RateEnvelopeInput.code.map fun i => ⟨i.op, e i.left, e i.right, e i.destination⟩

def visitInputState (I : RationalTwoWayInput) (s : RegisterState (PhysicalBank I.k I.l)) :
    RegisterState (PhysicalBank I.k I.l) :=
  sequenceResult (visitInputCode I.k I.l) s

noncomputable def visitInputInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (PhysicalBank I.k I.l)) {B : ℕ} (fit : BankFits B s) :
    (RationalRegisters.routine solver (visitInputCode I.k I.l)).Runs (memory solver s)
      (memory solver (visitInputState I s)) (RateEnvelopeInput.time solver B) := by
  simpa [visitInputState, visitInputCode, RateEnvelopeInput.time, RateEnvelopeInput.width] using
    fixedListInTime solver (visitInputCode I.k I.l) s fit

theorem visitInputState_values (I : RationalTwoWayInput) (s : RegisterState (PhysicalBank I.k I.l))
    (f : RateEnvelopeInput.Field) :
    (visitInputState I s).bank (visitInputFields I.k I.l f) =
      (RateEnvelopeInput.result (readView (visitInputFields I.k I.l) s)).bank f := by
  let e := visitInputFields I.k I.l
  let lift (i : Instruction RateEnvelopeInput.Field) : Instruction (PhysicalBank I.k I.l) :=
    ⟨i.op, e i.left, e i.right, e i.destination⟩
  have instruction (i : Instruction RateEnvelopeInput.Field) (bank : PhysicalBank I.k I.l → ℚ) (r : RateEnvelopeInput.Field) :
      (lift i).execute bank (e r) = i.execute (bank ∘ e) r := by
    by_cases hit : r = i.destination
    · subst r
      exact ((lift i).execute_destination bank).trans (i.execute_destination (bank ∘ e)).symm
    · exact ((lift i).execute_other bank (e.injective.ne hit)).trans (i.execute_other (bank ∘ e) hit).symm
  have loop (code : List (Instruction RateEnvelopeInput.Field)) (bank : PhysicalBank I.k I.l → ℚ) :
      ((code.map lift).foldl (fun b i => i.execute b) bank) (e f) =
        (code.foldl (fun b i => i.execute b) (bank ∘ e)) f := by
    induction code generalizing bank with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      have projected : (lift i).execute bank ∘ e = i.execute (bank ∘ e) := funext (instruction i bank)
      rw [ih, projected]
  rw [visitInputState, RateEnvelopeInput.result, sequenceResult_bank, sequenceResult_bank]
  exact loop RateEnvelopeInput.code s.bank

theorem visitInputState_loaded (I : RationalTwoWayInput) (p : ℚ × ℚ)
    (s : RegisterState (PhysicalBank I.k I.l))
    (loaded : RateEnvelopeInput.Inputs I p (readView (visitInputFields I.k I.l) s)) :
    Inputs (physicalPrefix I.k I.l) (visitInputState I s) (I.penaltySlope p) I.penaltyCutoff I.envelopeTolerance :=
  ⟨(visitInputState_values I s .slope).trans (RateEnvelopeInput.result_slope loaded),
    (visitInputState_values I s .cutoff).trans (RateEnvelopeInput.result_inputs loaded).cutoff,
    (visitInputState_values I s .epsilon).trans (RateEnvelopeInput.result_epsilon loaded)⟩

private def visitDistortionSlots (k l : ℕ) :
    List (ReducerPositiveMinimum.Source (visitInputFields k l .distortion) (visitInputFields k l .work)) :=
  ReducerSourceMaximum.distortionSources (sourceAddress k l)
    (visitInputFields k l .distortion) (visitInputFields k l .work)
    (fun _ h => Sum.inl_ne_inr h) (fun _ h => Sum.inl_ne_inr h)

def visitDmaxRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Alphabet solver (PhysicalBank k l)) :=
  ReducerSourceMaximum.routine solver (visitDistortionSlots k l)

def visitDmaxResult (I : RationalTwoWayInput) (s : RegisterState (PhysicalBank I.k I.l)) :
    RegisterState (PhysicalBank I.k I.l) :=
  ReducerSourceMaximum.result (visitDistortionSlots I.k I.l) s

def visitDmaxCount (k l : ℕ) : ℕ := (visitDistortionSlots k l).length

def visitDmaxTime (solver : KhachiyanBinarySolver) (k l B : ℕ) : ℕ :=
  visitDmaxCount k l * ReducerSourceMaximum.visitTime solver B + 1

/-- Read the two original distortion tables on the field bank and install
the maximum without changing any source, grid, or tolerance registers. -/
def visitDmaxInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (PhysicalBank I.k I.l)) {B : ℕ} (fit : BankFits B s)
    (zero : s.bank (visitInputFields I.k I.l .distortion) = 0)
    (source : ∀ i, s.bank (sourceAddress I.k I.l i) = SourceRationalTemplate.fieldValue I i) :
    (visitDmaxRoutine solver I.k I.l).Runs (memory solver s) (memory solver (visitDmaxResult I s))
      (visitDmaxTime solver I.k I.l B) ×
    PLift (BankFits (2 * B + 1) (visitDmaxResult I s) ∧
      (visitDmaxResult I s).bank (visitInputFields I.k I.l .distortion) = I.Dmax ∧
      ∀ r, r ≠ visitInputFields I.k I.l .distortion → r ≠ visitInputFields I.k I.l .work →
        (visitDmaxResult I s).bank r = s.bank r) :=
  ReducerSourceMaximum.distortionInTime solver I (sourceAddress I.k I.l) _ _
    (fun _ h => Sum.inl_ne_inr h) (fun _ h => Sum.inl_ne_inr h)
    ((visitInputFields I.k I.l).injective.ne (by decide : RateEnvelopeInput.Field.distortion ≠ .work))
    s fit zero source

abbrev visitMesh (I : RationalTwoWayInput) (p : ℚ × ℚ) :=
  straightLineBernsteinMeshes I.k I.l (I.penaltySlope p) I.penaltyCutoff I.envelopeTolerance

theorem visitMesh_eq (I : RationalTwoWayInput) (p : ℚ × ℚ) (hk : 0 < I.k) (hl : 0 < I.l)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2)
    (hγ : 0 < I.tolerance) (hγ₁ : I.tolerance ≤ 1) :
    visitMesh I p = I.meshesAt p := by
  have eps := RateEnvelopeInput.epsilon_bounds I hk hl hγ hγ₁
  exact straightLineBernsteinMeshes_eq hk hl hd
    (RateEnvelopeInput.slope_nonneg I p hp₁ hp₂) (RateEnvelopeInput.cutoff_ge_one I) eps.1 eps.2

theorem visitMatrix_eq (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (p : ℚ × ℚ)
    (hMesh : visitMesh I p = I.meshesAt p) (hn : 2 ≤ (visitMesh I p).n) :
    (bernsteinComputedMatrix (visitMesh I p).n (visitMesh I p).N (visitMesh I p).J hn
      I.penaltyCutoff I.envelopeTolerance I.p I.d₁ I.d₂ p).toEncoded = I.programAt p := by
  unfold RationalTwoWayInput.programAt
  exact effectiveBernsteinProgram_congr (congrArg RationalBernsteinMeshes.n hMesh) hn (I.meshesAt_degree p)
    (congrArg RationalBernsteinMeshes.N hMesh) (congrArg RationalBernsteinMeshes.J hMesh)
    I.penaltyCutoff I.envelopeTolerance (fun z =>
      terminalRewardUpperFor I.envelopeTolerance (rationalAffineLikelihood I.p z) I.d₁ I.d₂ p)

/-- The proof-level cap for penalty word sizes also has a numeric source in
the running machine: the sum of the two already installed axis counts. -/
def visitAxisCap (I : RationalTwoWayInput) : ℕ :=
  (RatePenaltyProducer.Grid.forInput I).count false + (RatePenaltyProducer.Grid.forInput I).count true

theorem visitAxisCap_le {I : RationalTwoWayInput} {S : ℕ} (bound : I.GridMeshBound S) :
    visitAxisCap I ≤ 2 * S := by
  have left := bound.axis₁
  have right := bound.axis₂
  simp only [visitAxisCap, RatePenaltyProducer.Grid.forInput_count, Bool.false_eq_true, ite_false, ite_true]
  omega

private theorem visitAxisCap₁ (I : RationalTwoWayInput) :
    rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance ≤ visitAxisCap I := by
  simp only [visitAxisCap, RatePenaltyProducer.Grid.forInput_count, Bool.false_eq_true, ite_false, ite_true]
  omega

private theorem visitAxisCap₂ (I : RationalTwoWayInput) :
    rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance ≤ visitAxisCap I := by
  simp only [visitAxisCap, RatePenaltyProducer.Grid.forInput_count, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem visitOperand_heights (I : RationalTwoWayInput) {p : ℚ × ℚ}
    (hp : p ∈ (RatePenaltyProducer.Grid.forInput I).points) (slack : ℕ) :
    let B := dualSourceWidth I.k I.l slack I.binaryEncoding.length (visitAxisCap I)
    BernsteinRatHeight p.1 B ∧ BernsteinRatHeight p.2 B ∧ BernsteinRatHeight I.envelopeTolerance B := by
  have grid := RatePenaltyProducer.Grid.forInput_points I
  rw [grid] at hp
  obtain ⟨h₁, h₂, hε, _, _⟩ := I.gridOperand_heights (RationalTwoWayInput.solverRequestPoints_mem.mp hp)
    (visitAxisCap₁ I) (visitAxisCap₂ I)
  have grow : I.gridOperandHeight (visitAxisCap I) ≤ dualSourceWidth I.k I.l slack I.binaryEncoding.length (visitAxisCap I) := by
    rw [dualSourceWidth_eq]
    omega
  exact ⟨h₁.mono grow, h₂.mono grow, hε.mono grow⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
