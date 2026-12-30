import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPrefixHeaders
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSetupBounds

/-! # Continue the prepared solver header into the shared field bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open LPFieldProducer BernsteinMeshRegisters

variable {k l : ℕ} {R : Type} [DecidableEq R]

omit [DecidableEq R] in
private theorem literal_outside_dimensions (L : Layout k l R) {p : Persistent}
    (h : p ∈ [.zero, .three, .eight, .slope, .rewardUpper, .tolerance, .eta, .alpha]) :
    persistent L.core p ∉ Set.range (dimensionsView L.core) := by
  rintro ⟨f, he⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    cases f <;> cases L.core.injective he

theorem bank_literals (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) :
    let t := bank L s A M ε
    t.bank (persistent L.core .zero) = 0 ∧ t.bank (persistent L.core .one) = 1 ∧
      t.bank (persistent L.core .two) = 2 ∧ t.bank (persistent L.core .three) = 3 ∧
      t.bank (persistent L.core .eight) = 8 := by
  have hOne : (meshed L s A M ε).bank (persistent L.core .one) = 1 := by
    rw [← mesh_one, meshed, LoadedBernsteinMesh.result_at, final_unit]
    rfl
  have lit := constants_exact L (meshed L s A M ε) hOne
  have rad := bank_radices L s A M ε
  have keep {p : Persistent} (hp : p ∈ [.zero, .three, .eight]) :
      (bank L s A M ε).bank (persistent L.core p) = (beforeDimensions L s A M ε).bank (persistent L.core p) :=
    installed_other _ _ _ (literal_outside_dimensions L (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      tauto))
  exact ⟨(keep (by simp)).trans lit.1, rad.one, rad.two,
    (keep (by simp)).trans lit.2.2.1, (keep (by simp)).trans lit.2.2.2⟩

theorem bank_scalars (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) :
    let t := bank L s A M ε
    let scales := straightLineMeshScales k l A M ε
    t.bank (persistent L.core .slope) = A ∧ t.bank (persistent L.core .rewardUpper) = M ∧
      t.bank (persistent L.core .tolerance) = ε ∧ t.bank (persistent L.core .eta) = scales.eta ∧
      t.bank (persistent L.core .alpha) = scales.alpha := by
  have original := LoadedBernsteinMesh.result_inputs L.mesh k l s A M ε
  have keep (p : Persistent) (hp : p ∈ [.slope, .rewardUpper, .tolerance, .eta, .alpha]) :
      (bank L s A M ε).bank (persistent L.core p) = (meshed L s A M ε).bank (persistent L.core p) := by
    apply bank_keeps_meshed
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl) <;> simp [constantsWrites, L.core.injective.eq_iff]
    · exact literal_outside_dimensions L (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        tauto)
  have eta : (meshed L s A M ε).bank (persistent L.core .eta) = (straightLineMeshScales k l A M ε).eta := by
    rw [← mesh_eta, meshed, LoadedBernsteinMesh.result_at]
    exact (stages_correct k l A M ε).eta
  have alpha : (meshed L s A M ε).bank (persistent L.core .alpha) = (straightLineMeshScales k l A M ε).alpha := by
    rw [← mesh_alpha, meshed, LoadedBernsteinMesh.result_at]
    exact final_alpha k l A M ε
  exact ⟨(keep _ (by simp)).trans original.slope, (keep _ (by simp)).trans original.reward,
    (keep _ (by simp)).trans original.tolerance, (keep _ (by simp)).trans eta,
    (keep _ (by simp)).trans alpha⟩

/-- A canonical field height on a retained tape, chosen using the header's certified width. -/
structure FieldHeightInput (L : Layout k l R) (s : RegisterState R) (source : R) (steps B S H : ℕ) : Prop where
  loaded : s.bank source = (H : ℚ)
  outsideCore : source ∉ Set.range L.core
  outsideMesh : source ∉ Set.range L.meshScratch
  largeEnough : height k l B S ≤ H
  selfFits : minimumSetupHeight steps ≤ H

theorem setupInputs (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ)
    {source : R} {steps B S H : ℕ} (width : FieldHeightInput L s source steps B S H) :
    SetupInputs L.core source (bank L s A M ε) H := by
  have lit := bank_literals L s A M ε
  exact ⟨(bank_preserves_external L s A M ε width.outsideCore width.outsideMesh).trans width.loaded,
    outside_core_outside_setup L.core width.outsideCore, lit.1, lit.2.1, lit.2.2.1⟩

noncomputable def readyBank (L : Layout k l R) (source : R) (steps : ℕ) (s : RegisterState R) (A M ε : ℚ) :
    RegisterState R :=
  setupResult L.core source steps (bank L s A M ε)

theorem readyBank_fits (L : Layout k l R) (s : RegisterState R) {source : R} {A M ε : ℚ}
    {steps B S H : ℕ} (input : Inputs L s A M ε) (fit : BankFits B s) (caps : Caps k l A M ε S)
    (width : FieldHeightInput L s source steps B S H) : BankFits H (readyBank L source steps s A M ε) :=
  setup_fits (setupInputs L s A M ε width) steps width.selfFits ((bank_fits L s input fit caps).mono width.largeEnough)

theorem readyBank_workspaces (L : Layout k l R) (s : RegisterState R) {source : R} {A M ε : ℚ}
    {steps B S H : ℕ} (width : FieldHeightInput L s source steps B S H) (w : Workspace) :
    WorkspaceWords L.core w (readyBank L source steps s A M ε) (evaluateWidth (widthStages steps w) H) :=
  setup_workspace_words (setupInputs L s A M ε width) steps w

theorem readyBank_preserves (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) (source : R) (steps : ℕ)
    {r : R} (h : r ∉ setupWrites L.core) : (readyBank L source steps s A M ε).bank r = (bank L s A M ε).bank r :=
  setup_preserves L.core source steps (bank L s A M ε) r h

variable [Fintype R]

def readyRoutine (solver : KhachiyanBinarySolver) (L : Layout k l R) (source : R) (steps : ℕ) :
    Routine (StreamAlphabet solver R) :=
  (streamRoutine solver L).followedBy (withStream solver (setupRoutine solver L.core source steps))

noncomputable def readyInTime (solver : KhachiyanBinarySolver) (L : Layout k l R)
    (s : RegisterState R) (lp : EncodedRationalLP) (reversed : List Bool) {source : R} {A M ε : ℚ}
    {steps B S H : ℕ} (input : Inputs L s A M ε) (fit : BankFits B s) (caps : Caps k l A M ε S)
    (spec : HeaderSpec k l A M ε lp) (width : FieldHeightInput L s source steps B S H) :
    (readyRoutine solver L source steps).Runs (store solver s reversed)
      (store solver (readyBank L source steps s A M ε) (LPStreamAppend.headerBuffer lp ++ reversed))
      (streamBudget solver k l B S + setupTime solver L.core source steps H) := by
  have headerRun := streamInTime solver L s lp reversed input fit caps spec
  have post := bank_fits L s input fit caps
  have setup := setupInTime solver L.core source steps (bank L s A M ε) (post.mono width.largeEnough)
  exact Routine.followedByInTime _ _ headerRun (withStreamInTime solver _ _ _ _ setup)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
