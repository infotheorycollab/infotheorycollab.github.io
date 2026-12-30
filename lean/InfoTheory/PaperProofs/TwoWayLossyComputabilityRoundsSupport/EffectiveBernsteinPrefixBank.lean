import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPrefixLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLoadedBernsteinMesh

/-! # Shared timed Bernstein mesh and dimension registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open BernsteinMeshRegisters BernsteinFields

variable {k l : ℕ} {R : Type} [DecidableEq R]

abbrev Inputs (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) :=
  LoadedBernsteinMesh.Inputs L.mesh s A M ε

abbrev Caps (k l : ℕ) (A M ε : ℚ) (S : ℕ) : Prop :=
  let mesh := straightLineBernsteinMeshes k l A M ε
  mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S

def constantsCode (L : Layout k l R) : List (Instruction R) :=
  let r := persistent L.core
  [⟨.sub, r .one, r .one, r .zero⟩, ⟨.add, r .one, r .one, r .two⟩,
   ⟨.add, r .two, r .one, r .three⟩, ⟨.mul, r .two, r .two, r .eight⟩,
   ⟨.mul, r .eight, r .two, r .eight⟩]

noncomputable def meshed (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) : RegisterState R :=
  LoadedBernsteinMesh.result L.mesh k l s A M ε

noncomputable def beforeDimensions (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) : RegisterState R :=
  sequenceResult (constantsCode L) (meshed L s A M ε)

private def dimRegisters (k l : ℕ) (t : RegisterState BernsteinLPDimensions.Register) :
    RegisterState BernsteinLPDimensions.Register :=
  sequenceResult (BernsteinLPDimensions.code k l) t

noncomputable def bank (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) : RegisterState R :=
  let before := beforeDimensions L s A M ε
  let view := dimensionsView L.core
  installed view before.bank (dimRegisters k l (readView view before))

def beforeDimensionsHeight (k l B S : ℕ) : ℕ :=
  listHeight 5 (LoadedBernsteinMesh.stageHeight k l B S)

def height (k l B S : ℕ) : ℕ :=
  listHeight (BernsteinLPDimensions.code k l).length (beforeDimensionsHeight k l B S)

def budget (solver : KhachiyanBinarySolver) (k l B S : ℕ) : ℕ :=
  LoadedBernsteinMesh.budget solver k l B S +
    ((5 * stepBudget solver (beforeDimensionsHeight k l B S) + 1) +
      ((BernsteinLPDimensions.code k l).length * stepBudget solver (height k l B S) + 1))

def constantsWrites (L : Layout k l R) : List R :=
  [persistent L.core .zero, persistent L.core .two, persistent L.core .three, persistent L.core .eight]

theorem constants_preserves (L : Layout k l R) (s : RegisterState R) {r : R} (h : r ∉ constantsWrites L) :
    (sequenceResult (constantsCode L) s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi he
  simp only [constantsCode, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact h (by simp [constantsWrites, he])

theorem constants_exact (L : Layout k l R) (s : RegisterState R) (h : s.bank (persistent L.core .one) = 1) :
    let out := sequenceResult (constantsCode L) s
    out.bank (persistent L.core .zero) = 0 ∧ out.bank (persistent L.core .two) = 2 ∧
      out.bank (persistent L.core .three) = 3 ∧ out.bank (persistent L.core .eight) = 8 := by
  norm_num [constantsCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, L.core.injective.eq_iff, h]

private theorem meshed_one (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) :
    (meshed L s A M ε).bank (persistent L.core .one) = 1 := by
  rw [← mesh_one, meshed, LoadedBernsteinMesh.result_at, final_unit]
  rfl

private theorem before_dimensions_inputs (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) :
    let mesh := straightLineBernsteinMeshes k l A M ε
    let initial := readView (dimensionsView L.core) (beforeDimensions L s A M ε)
    initial.bank .degree = (mesh.n : ℚ) ∧ initial.bank .grid = (mesh.N : ℚ) ∧
      initial.bank .directions = (mesh.J : ℚ) ∧ initial.bank .one = 1 ∧ initial.bank .two = 2 := by
  let t := meshed L s A M ε
  have exactMesh := stages_correct k l A M ε
  change (sequenceResult (constantsCode L) t).bank (persistent L.core .degree) = _ ∧
    (sequenceResult (constantsCode L) t).bank (persistent L.core .grid) = _ ∧
    (sequenceResult (constantsCode L) t).bank (persistent L.core .directions) = _ ∧
    (sequenceResult (constantsCode L) t).bank (persistent L.core .one) = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, (constants_exact L t (meshed_one L s A M ε)).2.1⟩
  · rw [constants_preserves _ _ (by simp [constantsWrites, L.core.injective.eq_iff]), ← mesh_degree]
    exact (LoadedBernsteinMesh.result_at L.mesh k l s A M ε .degree).trans exactMesh.degree
  · rw [constants_preserves _ _ (by simp [constantsWrites, L.core.injective.eq_iff]), ← mesh_grid]
    exact (LoadedBernsteinMesh.result_at L.mesh k l s A M ε .grid).trans exactMesh.grid
  · rw [constants_preserves _ _ (by simp [constantsWrites, L.core.injective.eq_iff]), ← mesh_directions]
    exact (LoadedBernsteinMesh.result_at L.mesh k l s A M ε .directions).trans exactMesh.directions
  · rw [constants_preserves _ _ (by simp [constantsWrites, L.core.injective.eq_iff])]
    exact meshed_one L s A M ε

private theorem dim_read (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ)
    (r : BernsteinLPDimensions.Register) :
    (readView (dimensionsView L.core) (bank L s A M ε)).bank r =
      (dimRegisters k l (readView (dimensionsView L.core) (beforeDimensions L s A M ε))).bank r :=
  installed_at _ _ _ _

theorem bank_counts (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) :
    let mesh := straightLineBernsteinMeshes k l A M ε
    (bank L s A M ε).bank (persistent L.core .columnCount) = (((mesh.n + 1) ^ dimension k l : ℕ) : ℚ) ∧
      (bank L s A M ε).bank (persistent L.core .constraintCount) =
        (paddedBernsteinRowCount k l mesh.n mesh.N mesh.J : ℚ) := by
  let mesh := straightLineBernsteinMeshes k l A M ε
  let initial := readView (dimensionsView L.core) (beforeDimensions L s A M ε)
  obtain ⟨hn, hN, hJ, hOne, hTwo⟩ := before_dimensions_inputs L s A M ε
  have exactCounts := BernsteinLPDimensions.counts_exact k l mesh.n mesh.N mesh.J initial hn hN hJ hOne hTwo
  exact ⟨(dim_read L s A M ε .variables).trans exactCounts.1,
    (dim_read L s A M ε .constraints).trans exactCounts.2⟩

theorem bank_radices (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) :
    let mesh := straightLineBernsteinMeshes k l A M ε
    BernsteinLPDimensions.Radices (readView (dimensionsView L.core) (bank L s A M ε))
      k l mesh.n mesh.N mesh.J := by
  let mesh := straightLineBernsteinMeshes k l A M ε
  let initial := readView (dimensionsView L.core) (beforeDimensions L s A M ε)
  obtain ⟨hn, hN, hJ, hOne, hTwo⟩ := before_dimensions_inputs L s A M ε
  have exactRadices := BernsteinLPDimensions.radices_exact k l mesh.n mesh.N mesh.J initial hn hN hJ hOne hTwo
  exact ⟨(dim_read L s A M ε .degree).trans exactRadices.degree,
    (dim_read L s A M ε .grid).trans exactRadices.grid,
    (dim_read L s A M ε .directions).trans exactRadices.directions,
    (dim_read L s A M ε .one).trans exactRadices.one,
    (dim_read L s A M ε .two).trans exactRadices.two,
    (dim_read L s A M ε .columnBase).trans exactRadices.columnBase,
    (dim_read L s A M ε .simplexBase).trans exactRadices.simplexBase,
    (dim_read L s A M ε .directionBase).trans exactRadices.directionBase,
    (dim_read L s A M ε .simplexPoints).trans exactRadices.simplexPoints,
    (dim_read L s A M ε .leftDirections).trans exactRadices.leftDirections,
    (dim_read L s A M ε .rightDirections).trans exactRadices.rightDirections,
    (dim_read L s A M ε .directionsPerPoint).trans exactRadices.directionsPerPoint⟩

theorem bank_keeps_meshed (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) {r : R}
    (hConst : r ∉ constantsWrites L) (hDim : r ∉ Set.range (dimensionsView L.core)) :
    (bank L s A M ε).bank r = (meshed L s A M ε).bank r :=
  (installed_other _ _ _ hDim).trans (constants_preserves L _ hConst)

theorem bank_preserves (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) {r : R}
    (hMesh : r ∉ Set.range L.mesh) (hConst : r ∉ constantsWrites L)
    (hDim : r ∉ Set.range (dimensionsView L.core)) : (bank L s A M ε).bank r = s.bank r :=
  (bank_keeps_meshed L s A M ε hConst hDim).trans (LoadedBernsteinMesh.result_other _ _ _ _ _ _ _ hMesh)

omit [DecidableEq R] in
theorem dimension_range_core (L : Layout k l R) {r : R} :
    r ∈ Set.range (dimensionsView L.core) → r ∈ Set.range L.core := by
  rintro ⟨field, rfl⟩
  cases field <;> exact ⟨_, rfl⟩

theorem bank_preserves_external (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) {r : R}
    (hCore : r ∉ Set.range L.core) (hMesh : r ∉ Set.range L.meshScratch) :
    (bank L s A M ε).bank r = s.bank r := by
  refine bank_preserves L s A M ε (L.other hCore hMesh) ?_ (fun h => hCore (dimension_range_core L h))
  intro hm
  simp only [constantsWrites, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (rfl | rfl | rfl | rfl) <;> exact hCore ⟨_, rfl⟩

private theorem beforeDimensions_fits (L : Layout k l R) (s : RegisterState R) {A M ε : ℚ} {B S : ℕ}
    (input : Inputs L s A M ε) (fit : BankFits B s) (caps : Caps k l A M ε S) :
    BankFits (beforeDimensionsHeight k l B S) (beforeDimensions L s A M ε) :=
  (fixedList_bounds (constantsCode L) _ (LoadedBernsteinMesh.result_fits L.mesh k l s input fit caps)).2

theorem bank_fits (L : Layout k l R) (s : RegisterState R) {A M ε : ℚ} {B S : ℕ}
    (input : Inputs L s A M ε) (fit : BankFits B s) (caps : Caps k l A M ε S) :
    BankFits (height k l B S) (bank L s A M ε) :=
  let h := beforeDimensions_fits L s input fit caps
  installed_fits _ (h.mono (le_listHeight _ _))
    ((fixedList_bounds (BernsteinLPDimensions.code k l) _ (readView_fits (dimensionsView L.core) h)).2)

variable [Fintype R]

def routine (solver : KhachiyanBinarySolver) (L : Layout k l R) : Routine (Alphabet solver R) :=
  (LoadedBernsteinMesh.routine solver L.mesh k l).followedBy
    ((RationalRegisters.routine solver (constantsCode L)).followedBy
      (RoutineTapeEmbedding.routine (registerWiring solver (dimensionsView L.core))
        (RationalRegisters.routine solver (BernsteinLPDimensions.code k l))))

noncomputable def inTime (solver : KhachiyanBinarySolver) (L : Layout k l R) (s : RegisterState R)
    {A M ε : ℚ} {B S : ℕ} (input : Inputs L s A M ε) (fit : BankFits B s) (caps : Caps k l A M ε S) :
    (routine solver L).Runs (memory solver s) (memory solver (bank L s A M ε)) (budget solver k l B S) := by
  let t := beforeDimensions L s A M ε
  let view := dimensionsView L.core
  have meshRun := LoadedBernsteinMesh.inTime solver L.mesh k l s input fit caps
  have meshFit := LoadedBernsteinMesh.result_fits L.mesh k l s input fit caps
  have constRun := fixedListInTime solver (constantsCode L) (meshed L s A M ε) meshFit
  have dimRun := BernsteinLPDimensions.countsInTime solver k l (readView view t)
    (readView_fits view (beforeDimensions_fits L s input fit caps))
  have embedRun := viewInTime solver view (RationalRegisters.routine solver (BernsteinLPDimensions.code k l)) t dimRun
  exact Routine.followedByInTime _ _ meshRun (Routine.followedByInTime _ _ constRun embedRun)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
