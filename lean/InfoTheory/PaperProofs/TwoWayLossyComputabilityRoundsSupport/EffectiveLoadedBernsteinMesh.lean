import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLoadedBernsteinLiterals
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLoadedBernsteinMeshBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterEmbedding

/-! # Reuse the physical mesh routine with arbitrary loaded Bernstein inputs -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LoadedBernsteinMesh

open BernsteinMeshRegisters

variable {R : Type} [DecidableEq R]

private def dynamicCells : List Cell := [.slope, .reward, .tolerance]

private def initializedCells : List Cell := Cell.all.filter (· ∉ dynamicCells)

private theorem initializedCells_spec (c : Cell) : c ∈ initializedCells ↔ c ∉ dynamicCells := by
  simp [initializedCells, Cell.mem_all]

private def addresses (view : Cell ↪ R) : List R := initializedCells.map view

omit [DecidableEq R] in
private theorem addresses_spec (view : Cell ↪ R) (c : Cell) :
    view c ∈ addresses view ↔ c ∉ dynamicCells := by
  simp [addresses, view.injective.eq_iff, initializedCells_spec]

private def lookUp (view : Cell ↪ R) (bank : Cell → ℚ) : List Cell → R → ℚ
  | [], _ => 0
  | cell :: rest, r => if view cell = r then bank cell else lookUp view bank rest r

private theorem lookUp_exact (view : Cell ↪ R) (bank : Cell → ℚ) {cells : List Cell} {c : Cell}
    (h : c ∈ cells) : lookUp view bank cells (view c) = bank c := by
  induction cells with
  | nil => simp at h
  | cons cell rest ih =>
    by_cases he : cell = c
    · subst cell
      simp [lookUp]
    · rw [lookUp, ite_eq_right (fun hc => he (view.injective hc))]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))

private def literals (view : Cell ↪ R) (k l : ℕ) : R → ℚ :=
  lookUp view (initialBank k l 0 0 0) initializedCells

private def prepared (view : Cell ↪ R) (k l : ℕ) (s : RegisterState R) : RegisterState R :=
  LoadedBernsteinLiterals.initialized (literals view k l) (addresses view) s

/-- Only the three dynamic inputs come from the caller. -/
structure Inputs (view : Cell ↪ R) (s : RegisterState R) (A M ε : ℚ) : Prop where
  slope : s.bank (view .slope) = A
  reward : s.bank (view .reward) = M
  tolerance : s.bank (view .tolerance) = ε

private theorem prepared_values (view : Cell ↪ R) (k l : ℕ) {s : RegisterState R} {A M ε : ℚ}
    (h : Inputs view s A M ε) (c : Cell) :
    (prepared view k l s).bank (view c) = initialBank k l A M ε c := by
  by_cases hc : c ∈ dynamicCells
  · rw [prepared, LoadedBernsteinLiterals.initialized_other _ _ (fun he => (addresses_spec view c).mp he hc)]
    rcases (show c = .slope ∨ c = .reward ∨ c = .tolerance by simpa [dynamicCells] using hc)
      with (rfl | rfl | rfl)
    · exact h.slope
    · exact h.reward
    · exact h.tolerance
  · rw [prepared, LoadedBernsteinLiterals.initialized_at _ _ ((addresses_spec view c).mpr hc)]
    rw [literals, lookUp_exact view _ ((initializedCells_spec c).mpr hc)]
    cases c <;> (try contradiction) <;> rfl

private theorem prepared_preserves (view : Cell ↪ R) (k l : ℕ) (s : RegisterState R)
    {r : R} (hr : r ∉ Set.range view) : (prepared view k l s).bank r = s.bank r :=
  LoadedBernsteinLiterals.initialized_other _ _ (fun hm =>
    let ⟨c, _, h⟩ := List.mem_map.mp hm
    hr ⟨c, h⟩)

private def inputBank (k l : ℕ) (A M ε : ℚ) : RegisterState Cell :=
  RegisterState.loaded (initialBank k l A M ε)

private def meshEndpoint (k l : ℕ) (A M ε : ℚ) : RegisterState Cell :=
  (stages (inputBank k l A M ε)).finalBank

def routine (solver : KhachiyanBinarySolver) (view : Cell ↪ R) (k l : ℕ) : Routine (Alphabet solver R) :=
  (LoadedBernsteinLiterals.routine solver (literals view k l) (addresses view)).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver view) (meshRoutine solver))

noncomputable def result (view : Cell ↪ R) (k l : ℕ) (s : RegisterState R) (A M ε : ℚ) : RegisterState R :=
  installed view (prepared view k l s).bank (meshEndpoint k l A M ε)

def stageHeight (k l B S : ℕ) : ℕ := loadedMeshHeight (B + literalHeight k l) S

def budget (solver : KhachiyanBinarySolver) (k l B S : ℕ) : ℕ :=
  LoadedBernsteinLiterals.budget initializedCells.length B + meshStepBound solver (B + literalHeight k l) S

omit [DecidableEq R] in
private theorem input_fits (view : Cell ↪ R) (k l : ℕ) {s : RegisterState R} {A M ε : ℚ} {B : ℕ}
    (loaded : Inputs view s A M ε) (fit : BankFits B s) :
    BankFits (B + literalHeight k l) (inputBank k l A M ε) :=
  initialBank_fits (loaded.slope ▸ fit.values (view .slope)) (loaded.reward ▸ fit.values (view .reward))
    (loaded.tolerance ▸ fit.values (view .tolerance))

/-- The routine reuses the loaded scalar words in place and retains every
register outside the mesh address view. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (view : Cell ↪ R) (k l : ℕ)
    (s : RegisterState R) {A M ε : ℚ} {B S : ℕ} (loaded : Inputs view s A M ε) (fit : BankFits B s)
    (caps : let mesh := straightLineBernsteinMeshes k l A M ε; mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S) :
    (routine solver view k l).Runs (memory solver s) (memory solver (result view k l s A M ε))
      (budget solver k l B S) := by
  have unique : (addresses view).Nodup :=
    (Cell.all_nodup.filter _).map view.injective
  have hLiteral := LoadedBernsteinLiterals.inTime solver (literals view k l) (addresses view) s fit unique
  have mesh := meshInTime solver k l A M ε (input_fits view k l loaded fit) caps
  have move := registerRunFromInTime solver view (meshRoutine solver) (prepared view k l s)
    mesh (prepared_values view k l loaded) rfl
  simpa [routine, result, meshEndpoint, inputBank, addresses, budget] using Routine.followedByInTime _ _ hLiteral move

theorem result_at (view : Cell ↪ R) (k l : ℕ) (s : RegisterState R) (A M ε : ℚ) (r : Cell) :
    (result view k l s A M ε).bank (view r) = (stages (RegisterState.loaded (initialBank k l A M ε))).finalBank.bank r :=
  installed_at _ _ _ _

theorem result_other (view : Cell ↪ R) (k l : ℕ) (s : RegisterState R) (A M ε : ℚ) {r : R}
    (hr : r ∉ Set.range view) : (result view k l s A M ε).bank r = s.bank r :=
  (installed_other _ _ _ hr).trans (prepared_preserves view k l s hr)

theorem result_inputs (view : Cell ↪ R) (k l : ℕ) (s : RegisterState R) (A M ε : ℚ) :
    Inputs view (result view k l s A M ε) A M ε := by
  constructor
  · rw [result_at, final_slope]; rfl
  · rw [result_at, final_reward]; rfl
  · rw [result_at, final_tolerance]; rfl

theorem result_fits (view : Cell ↪ R) (k l : ℕ) (s : RegisterState R) {A M ε : ℚ} {B S : ℕ}
    (loaded : Inputs view s A M ε) (fit : BankFits B s)
    (caps : let mesh := straightLineBernsteinMeshes k l A M ε; mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S) :
    BankFits (stageHeight k l B S) (result view k l s A M ε) := by
  have localFit := loadedMesh_fits k l A M ε (input_fits view k l loaded fit) caps
  refine ⟨?_, localFit.held⟩
  intro r
  by_cases hr : r ∈ Set.range view
  · obtain ⟨c, rfl⟩ := hr
    rw [result_at]
    exact localFit.values c
  · rw [result_other view k l s A M ε hr]
    apply (fit.values r).mono
    unfold stageHeight loadedMeshHeight
    dsimp only
    have h₀ : B ≤ listHeight degreeBlock.length (B + literalHeight k l) :=
      (Nat.le_add_right _ _).trans (le_listHeight _ _)
    have h₁ := le_listHeight gridBlock.length (listHeight degreeBlock.length (B + literalHeight k l) + S + 1)
    omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LoadedBernsteinMesh
