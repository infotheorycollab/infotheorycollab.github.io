import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinInitialBank
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCounterCapacity

/-! # Compute the shared Bernstein LP headers from the installed original source -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Persistent Register persistent dimensionsView)
open BernsteinFieldBank.Prefix
open BernsteinTerminal (sourceSlot terminalSlot distortionLeft distortionRight)
open LPFieldProducer

private theorem fieldLiterals_unchanged_persistent (k l : ℕ) (s : RegisterState (PhysicalBank k l))
    (p : Persistent) (h : p ≠ .curvatureDenominator) :
    (fieldLiterals (physicalFields k l) s).bank (persistent (core (physicalFields k l)) p) =
      s.bank (persistent (core (physicalFields k l)) p) := by
  apply fieldLiterals_preserves
  rintro mem
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
  have hit : r = .persistent p := (core (physicalFields k l)).injective eq
  subst r
  simp [literalKeys, h] at hr

private theorem fieldLiterals_retain_external (k l : ℕ) (s : RegisterState (PhysicalBank k l))
    {r : PhysicalBank k l} (h : r ∉ Set.range (core (physicalFields k l))) :
    (fieldLiterals (physicalFields k l) s).bank r = s.bank r :=
  fieldLiterals_preserves _ _ (fun hit => by obtain ⟨r, _, eq⟩ := List.mem_map.mp hit; exact h ⟨r, eq⟩)

private theorem preparedScalar (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (p : Persistent) (hp : p ≠ .curvatureDenominator) :
    (fieldLiterals (physicalFields I.k I.l) (initialWidthState I hk hl)).bank (persistent (core (physicalFields I.k I.l)) p) =
      (initialBank I hk hl).bank (persistent (core (physicalFields I.k I.l)) p) := by
  refine (fieldLiterals_unchanged_persistent I.k I.l _ p hp).trans (initialWidth_preserves I hk hl ?_ Sum.inl_ne_inr)
  intro h
  let a := physicalMatrixSetup I.k I.l
  exact a.workspace.heightWrites_outside_core _ h ⟨.persistent p, rfl⟩

private theorem headerInputs (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    Inputs (physicalPrefix I.k I.l) (fieldLiterals (physicalFields I.k I.l) (initialWidthState I hk hl))
      (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance := by
  refine ⟨(preparedScalar I hk hl .slope (by decide)).trans (initialBank_slope I hk hl),
    (preparedScalar I hk hl .rewardUpper (by decide)).trans (initialBank_reward I hk hl), ?_⟩
  have ht := initialBank_source I hk hl (SourceCanonicalFields.scalar 2)
  rw [sourceAddress_scalar, SourceCanonicalFields.scalar_value] at ht
  exact (preparedScalar I hk hl .tolerance (by decide)).trans ht

abbrev originalBernsteinMesh (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :=
  straightLineBernsteinMeshes I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance

noncomputable def originalHeaderState (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    RegisterState (PhysicalBank I.k I.l) :=
  bank (physicalPrefix I.k I.l) (fieldLiterals (physicalFields I.k I.l) (initialWidthState I hk hl))
    (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance

noncomputable def originalHeaderRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Routine (StreamAlphabet solver (PhysicalBank k l)) :=
  (withStream solver (initialWidthRoutine solver k l)).followedBy
    ((withStream solver (fieldLiteralsRoutine solver (physicalFields k l))).followedBy
      (streamRoutine solver (physicalPrefix k l)))

private theorem external_terminal_source (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (i : SourceRationalTemplate.RationalField I.k I.l) {r : PhysicalBank I.k I.l}
    (addr : r = sourceAddress I.k I.l i) (hCore : r ∉ Set.range (core (physicalFields I.k I.l)))
    (hMesh : r ∉ Set.range (physicalPrefix I.k I.l).meshScratch) :
    (originalHeaderState I hk hl).bank r = SourceRationalTemplate.fieldValue I i := by
  let t := initialWidthState I hk hl
  let s := fieldLiterals (physicalFields I.k I.l) t
  have hHeader := bank_preserves_external (physicalPrefix I.k I.l) s (SourceSlopeLP.slope I hk hl)
    (Nat.clog 2 (I.k * I.l)) I.tolerance hCore hMesh
  have hLiterals := fieldLiterals_retain_external I.k I.l t hCore
  have hProtected : BernsteinTerminalSetup.Protected (physicalTerminal I.k I.l) r :=
    addr.symm ▸ sourceAddress_terminal_input I.k I.l i
  have outside := ((physicalMatrixSetup I.k I.l).terminal_kept r hProtected).1
  have notLength : r ≠ BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l) := addr.symm ▸ sourceAddress_neq_length I.k I.l i
  exact hHeader.trans (hLiterals.trans ((initialWidth_preserves I hk hl outside notLength).trans (by rw [addr, initialBank_source])))

private theorem prefix_retains_penalty (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) (p : Persistent)
    (h : p = .penalty₁ ∨ p = .penalty₂) : (originalHeaderState I hk hl).bank (persistent (core (physicalFields I.k I.l)) p) =
      (initialBank I hk hl).bank (persistent (core (physicalFields I.k I.l)) p) := by
  let L := physicalPrefix I.k I.l
  have stable : (originalHeaderState I hk hl).bank (persistent L.core p) =
      (fieldLiterals (physicalFields I.k I.l) (initialWidthState I hk hl)).bank (persistent L.core p) := by
    apply bank_preserves
    · exact mesh_ne_core L (by rcases h with rfl | rfl <;> simp)
    · change persistent L.core p ∉ constantsWrites L
      rcases h with rfl | rfl <;> simp [constantsWrites, L.core.injective.eq_iff]
    · rintro ⟨j, eq⟩
      have bad := L.core.injective eq
      rcases h with rfl | rfl <;> cases j <;> cases bad
  exact stable.trans (preparedScalar I hk hl p (by rcases h with rfl | rfl <;> decide))

private theorem originalHeader_terminal (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (measured : (initialWidthState I hk hl).bank (BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l)) =
      (initialWidth I.k I.l I.binaryEncoding.length : ℚ)) :
    BernsteinTerminalSetup.SourceWords (physicalTerminal I.k I.l) (originalHeaderState I hk hl)
      I.p I.d₁ I.d₂ I.D I.tolerance (originalBernsteinMesh I hk hl).N (initialWidth I.k I.l I.binaryEncoding.length) := by
  let e := physicalFields I.k I.l
  let L := physicalPrefix I.k I.l
  let t := initialWidthState I hk hl
  let s := fieldLiterals e t
  let A := SourceSlopeLP.slope I hk hl
  let M : ℚ := Nat.clog 2 (I.k * I.l)
  have literals := bank_literals L s A M I.tolerance
  have radices := bank_radices L s A M I.tolerance
  have scalars := bank_scalars L s A M I.tolerance
  have heightCore : BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l) ∉ Set.range L.core := by
    rintro ⟨r, eq⟩; cases eq
  have heightMesh : BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l) ∉ Set.range L.meshScratch := by
    rintro ⟨r, eq⟩; cases eq
  have leftPenalty := initialBank_source I hk hl (SourceCanonicalFields.scalar 0)
  have rightPenalty := initialBank_source I hk hl (SourceCanonicalFields.scalar 1)
  rw [sourceAddress_scalar, SourceCanonicalFields.scalar_value] at leftPenalty rightPenalty
  refine ⟨literals.1, literals.2.1, literals.2.2.1, literals.2.2.2.1, literals.2.2.2.2, scalars.2.2.1,
    radices.grid, (prefix_retains_penalty I hk hl .penalty₁ (Or.inl rfl)).trans leftPenalty,
    (prefix_retains_penalty I hk hl .penalty₂ (Or.inr rfl)).trans rightPenalty, ?_, ?_, ?_, ?_⟩
  · exact (bank_preserves_external L s A M I.tolerance heightCore heightMesh).trans
      ((fieldLiterals_retain_external I.k I.l t heightCore).trans measured)
  · intro z
    let i := finProdFinEquiv z
    have addr := sourceAddress_probability i
    rw [Equiv.symm_apply_apply] at addr
    exact (external_terminal_source I hk hl (SourceCanonicalFields.probability i) addr.symm
      (by rintro ⟨r, eq⟩; cases eq) (by rintro ⟨r, eq⟩; cases eq)).trans (by simp [i])
  · intro i j
    let u := finProdFinEquiv (i, j)
    have addr := sourceAddress_left (l := I.l) u
    rw [Equiv.symm_apply_apply] at addr
    exact (external_terminal_source I hk hl (SourceSlopeLP.firstDistortion u) addr.symm
      (by rintro ⟨r, eq⟩; cases eq) (by rintro ⟨r, eq⟩; cases eq)).trans (by simp [u, SourceSlopeLP.firstDistortion_value])
  · intro i j
    let u := finProdFinEquiv (i, j)
    have addr := sourceAddress_right (k := I.k) u
    rw [Equiv.symm_apply_apply] at addr
    exact (external_terminal_source I hk hl (SourceSlopeLP.secondDistortion u) addr.symm
      (by rintro ⟨r, eq⟩; cases eq) (by rintro ⟨r, eq⟩; cases eq)).trans (by simp [u, SourceSlopeLP.secondDistortion_value])

/-- Starting from the physically installed input words, form the exact header
and both source and workspace certificates needed by the matrix client. -/
noncomputable def originalHeaderInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (lp : EncodedRationalLP) (spec : HeaderSpec I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance lp) :
    let B := initialWidth I.k I.l I.binaryEncoding.length
    let mesh := originalBernsteinMesh I hk hl
    let S := mesh.n + mesh.N + mesh.J
    let t := originalHeaderState I hk hl
    (originalHeaderRoutine solver I.k I.l).Runs (store solver (initialBank I hk hl) []) (store solver t (LPStreamAppend.headerBuffer lp))
      (initialWidthTime solver I.k I.l I.binaryEncoding.length +
        (fieldLiteralsTime I.k I.l B + streamBudget solver I.k I.l B S)) ×
    PLift (HeaderWords (physicalFields I.k I.l) t mesh.n mesh.N mesh.J (Nat.clog 2 (I.k * I.l)) ∧
      BernsteinTerminalSetup.SourceWords (physicalTerminal I.k I.l) t I.p I.d₁ I.d₂ I.D I.tolerance mesh.N B ∧
      BankFits (height I.k I.l B S) t) := by
  intro B mesh S t
  let e := physicalFields I.k I.l
  let L := physicalPrefix I.k I.l
  let start := initialWidthState I hk hl
  let ready := fieldLiterals e start
  let A := SourceSlopeLP.slope I hk hl
  let M : ℚ := Nat.clog 2 (I.k * I.l)
  let width := initialWidthInTime solver I hk hl
  have litBound : fieldLiteralWidth I.k I.l ≤ B := by
    unfold B initialWidth
    rw [sourceWidth_formula]
    omega
  have readyFit : BankFits B ready := fieldLiterals_fits e start width.2.down.1 le_rfl litBound
  have caps : Caps I.k I.l A M I.tolerance S := caps_mesh_sum _ _ _ _ _
  have hSource := originalHeader_terminal I hk hl width.2.down.2
  have header := streamInTime solver L ready lp [] (headerInputs I hk hl) readyFit caps spec
  have run := Routine.followedByInTime _ _ (withStreamInTime solver _ (initialBank I hk hl) start [] width.1)
    (Routine.followedByInTime _ _ (withStreamInTime solver _ start ready [] (fieldLiteralsInTime solver e start width.2.down.1)) header)
  refine ⟨?_, ⟨headerWords_after_prefix e L rfl start A M I.tolerance, hSource,
    bank_fits L ready (headerInputs I hk hl) readyFit caps⟩⟩
  simpa only [originalHeaderRoutine, originalHeaderState, t, L, ready, e, start, B, List.append_nil] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
