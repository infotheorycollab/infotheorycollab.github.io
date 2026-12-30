import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitPreamble
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinReadyHeaders
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceLayout

/-! # The source preamble supplies every exact word of the common matrix evaluator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open RationalRegisters BernsteinFieldProgram
open BernsteinFieldBank (Persistent persistent)
open BernsteinFieldBank.Prefix
open BernsteinTerminal (sourceSlot terminalSlot distortionLeft distortionRight)
open RatePenaltyProducer (Cursor Grid)
open ReducerCanonicalLayout (AxisBank gridFields)

private theorem cutoff_exact (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) : (Nat.clog 2 (I.k * I.l) : ℚ) = I.penaltyCutoff := by
  have product : 1 < I.k * I.l := by
    by_cases h : 2 ≤ I.k
    · exact (show 1 < I.k * 1 by omega).trans_le (Nat.mul_le_mul_left I.k hl)
    · have hk1 : I.k = 1 := by omega
      rw [hk1, Nat.one_mul]
      omega
  have M : (1 : ℚ) ≤ (Nat.clog 2 (I.k * I.l) : ℚ) := by
    exact_mod_cast (Nat.clog_pos (by decide : 1 < 2) product : 1 ≤ Nat.clog 2 (I.k * I.l))
  simp [RationalTwoWayInput.penaltyCutoff, rationalDualCutoff, max_eq_right M]

private theorem excludesCounts {k l : ℕ} {r : PhysicalBank k l}
    (outside : r ∉ fieldHeightWrites (physicalHeight k l)) (side : Bool) :
    r ≠ .inr (.inr (.inr (if side then 5 else 4))) := by
  intro eq
  apply outside
  rw [eq]
  cases side <;> simp only [fieldHeightWrites, BernsteinAffineHeight.destinations,
    BernsteinAffineHeight.literalDestinations, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem fixedHeaderLiterals {k l : ℕ} (s : RegisterState (PhysicalBank k l))
    {p : Persistent} (outside : p ≠ .curvatureDenominator) :
    (fieldLiterals (physicalFields k l) s).bank (persistent (core (physicalFields k l)) p) =
      s.bank (persistent (core (physicalFields k l)) p) := by
  apply fieldLiterals_preserves
  rintro h
  obtain ⟨j, mem, eq⟩ := List.mem_map.mp h
  have hEq : j = .persistent p := (core (physicalFields k l)).injective eq
  subst j
  simp [literalKeys, outside] at mem

private theorem finalKeepsHeader {k l : ℕ} (s : RegisterState (PhysicalBank k l)) (p : Persistent) :
    (visitWidthState s).bank (persistent (core (physicalFields k l)) p) =
      s.bank (persistent (core (physicalFields k l)) p) := by
  apply visitWidth_preserves
  · simp only [fieldHeightWrites, BernsteinAffineHeight.destinations, BernsteinAffineHeight.literalDestinations,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h | h) <;> cases h
  · exact Sum.inl_ne_inr

/-- The preamble wires the exact program parameters and every source-table
word into the subsequent matrix serializer. -/
theorem visitPreamble_loaded (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (p : ℚ × ℚ) {B : ℕ}
    (ctl : RatePenaltyProducer.Registers gridFields v.registers (Grid.forInput I) B)
    (p₁ : v.registers.bank (gridFields (.inr (.point false))) = p.1)
    (p₂ : v.registers.bank (gridFields (.inr (.point true))) = p.2) :
    let W := visitWidth I.k I.l I.binaryEncoding.length (visitAxisCap I)
    let s := visitScalarsState (visitAxisCopyState v.registers (visitDmaxResult I (initialBank I hk hl)))
    let t := visitPreambleBank I hk hl v
    BernsteinAffineHeight.Loaded (physicalHeight I.k I.l).arithmetic s I.binaryEncoding.length (visitAxisCap I) ∧
      Inputs (physicalPrefix I.k I.l) (fieldLiterals (physicalFields I.k I.l) t)
        (I.penaltySlope p) I.penaltyCutoff I.envelopeTolerance ∧
      LoadedSource t I.p I.d₁ I.d₂ p W := by
  intro W s t
  let e := visitInputFields I.k I.l
  let i := initialBank I hk hl
  let m := visitDmaxResult I i
  let c := visitAxisCopyState v.registers m
  let len := ((physicalHeight I.k I.l).arithmetic .left)
  let unit := ((physicalHeight I.k I.l).arithmetic .one)
  have run := visitDmaxInTime solver I i (initialBank_fits I hk hl (fieldLiteralWidth I.k I.l + 1))
    (initialWidth_loaded I hk hl).right (initialBank_source I hk hl)
  have keepMetadata (f : RateEnvelopeInput.Field)
      (dist : f ≠ .distortion) (temp : f ≠ .work) (pen₁ : f ≠ .penalty₁) (pen₂ : f ≠ .penalty₂) :
      c.bank (e f) = i.bank (e f) := by
    have copied := visitAxisCopyState_preserves v.registers m (r := e f)
      (by
        intro side
        cases side
        · exact e.injective.ne pen₁
        · exact e.injective.ne pen₂)
      (by intro side; cases side <;> intro eq <;> cases f <;> cases eq)
    exact copied.trans (run.2.down.2.2 _ (e.injective.ne dist) (e.injective.ne temp))
  have mD : c.bank (e .distortion) = I.Dmax := by
    have preserve := visitAxisCopyState_preserves v.registers m (r := e .distortion)
      (by intro b; cases b <;> rintro ⟨⟩) (by intro b; cases b <;> rintro ⟨⟩)
    exact preserve.trans run.2.down.2.1
  have cutoff := (keepMetadata .cutoff (by decide) (by decide) (by decide) (by decide)).trans
    ((initialBank_reward I hk hl).trans (cutoff_exact I hk hl hd))
  have oldγ := initialBank_source I hk hl (SourceCanonicalFields.scalar 2)
  rw [sourceAddress_scalar, SourceCanonicalFields.scalar_value] at oldγ
  have tolerance : c.bank (e .epsilon) = I.tolerance :=
    (keepMetadata _ (by decide) (by decide) (by decide) (by decide)).trans oldγ
  have count (side : Bool) := (visitAxisCopyState_count v.registers m side).trans (ctl.parameter (.count side))
  have slopes := visitScalarsState_loaded I p c cutoff mD
    ((visitAxisCopyState_penalty v.registers m false).trans p₁)
    ((visitAxisCopyState_penalty v.registers m true).trans p₂) tolerance (count false) (count true)
  have prep_other {r : PhysicalBank I.k I.l} (outside : r ∉ Set.range e)
      (noCount : ∀ side : Bool, r ≠ .inr (.inr (.inr (if side then 5 else 4)))) :
      s.bank r = i.bank r := by
    have copy := visitAxisCopyState_preserves v.registers m
      (fun side h => outside ⟨if side then .penalty₂ else .penalty₁, by cases side <;> exact h.symm⟩) noCount
    have maxPreserves := run.2.down.2.2 r (fun h => outside ⟨.distortion, h.symm⟩)
      (fun h => outside ⟨.work, h.symm⟩)
    exact (visitScalarsState_preserves c outside).trans (copy.trans maxPreserves)
  have lKeep : s.bank len = i.bank len := by
    apply prep_other
    · rintro ⟨j, eq⟩
      cases j <;> first
      | exact Sum.inl_ne_inr eq
      | exact Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj eq))
    · intro side eq
      exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj eq))
  have unitKeep : s.bank unit = i.bank unit := by
    apply prep_other
    · rintro ⟨j, eq⟩
      cases j <;> first
      | exact Sum.inr_ne_inl eq
      | have distinct := (core (physicalFields I.k I.l)).injective eq
        cases distinct
    · intro side eq
      exact Sum.inl_ne_inr eq
  have load : BernsteinAffineHeight.Loaded (physicalHeight I.k I.l).arithmetic s I.binaryEncoding.length (visitAxisCap I) :=
    ⟨lKeep.trans (initialBank_length I hk hl), slopes.2.1, unitKeep.trans (initialBank_one I hk hl)⟩
  have tableKeeps (word : BernsteinTerminal.MajorantExtra I.k I.l) :
      t.bank (.inl (.inr (.inl word))) = i.bank (.inl (.inr (.inl word))) := by
    let r : PhysicalBank I.k I.l := .inl (.inr (.inl word))
    have outside : r ∉ Set.range e := by
      rintro ⟨f, eq⟩
      cases f <;> first
      | exact Sum.inr_ne_inl eq
      | exact Sum.inl_ne_inr (Sum.inl.inj eq)
    have outsideWidth : r ∉ fieldHeightWrites (physicalHeight I.k I.l) := by
      simp only [fieldHeightWrites, BernsteinAffineHeight.destinations, BernsteinAffineHeight.literalDestinations,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h) <;> exact Sum.inl_ne_inr h
    exact (visitWidth_preserves s outsideWidth Sum.inl_ne_inr).trans (prep_other outside (excludesCounts outsideWidth))
  have keepP (j : Persistent) (h : j ≠ .curvatureDenominator) :
      (fieldLiterals (physicalFields I.k I.l) t).bank (persistent (core (physicalFields I.k I.l)) j) =
        s.bank (persistent (core (physicalFields I.k I.l)) j) :=
    (fixedHeaderLiterals t h).trans (finalKeepsHeader s j)
  have widthExact : t.bank len = (W : ℚ) := visitWidth_state_exact s load
  refine ⟨load, ⟨(keepP .slope (by decide)).trans slopes.1.slope, (keepP .rewardUpper (by decide)).trans slopes.1.reward,
    (keepP .tolerance (by decide)).trans slopes.1.tolerance⟩,
    ⟨(finalKeepsHeader s .penalty₁).trans slopes.2.2.1, (finalKeepsHeader s .penalty₂).trans slopes.2.2.2,
      widthExact, ?_, ?_, ?_⟩⟩
  · intro z
    have keep := tableKeeps (.inr (.inr z))
    have word := initialBank_source I hk hl (SourceCanonicalFields.probability (finProdFinEquiv z))
    rw [sourceAddress_probability, Equiv.symm_apply_apply, SourceCanonicalFields.probability_value, Equiv.symm_apply_apply] at word
    exact keep.trans word
  · intro x y
    have keep := tableKeeps (.inl (distortionLeft (x, y)))
    have word := initialBank_source I hk hl (SourceSlopeLP.firstDistortion (finProdFinEquiv (x, y)))
    rw [sourceAddress_left, Equiv.symm_apply_apply, SourceSlopeLP.firstDistortion_value, Equiv.symm_apply_apply] at word
    exact keep.trans word
  · intro x y
    have keep := tableKeeps (.inl (distortionRight (x, y)))
    have word := initialBank_source I hk hl (SourceSlopeLP.secondDistortion (finProdFinEquiv (x, y)))
    rw [sourceAddress_right, Equiv.symm_apply_apply, SourceSlopeLP.secondDistortion_value, Equiv.symm_apply_apply] at word
    exact keep.trans word

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
