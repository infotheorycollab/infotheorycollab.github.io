import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddCircuit

/-! Linear addition gates with free scalar multiplication and wiring. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

section Wires

variable {F I J : Type*} [Semiring F]

/-- Free transformations of one wire are scalar multiplications. -/
def scaledFieldWires (S : Set ((I → F) → F)) : Set ((I → F) → F) :=
  {u | ∃ v ∈ S, ∃ a : F, u = fun x => a * v x}

theorem scaledFieldWires_include {S : Set ((I → F) → F)} : S ⊆ scaledFieldWires S := by
  intro u hu
  exact ⟨u, hu, 1, funext fun _ => (one_mul _).symm⟩

theorem scaledFieldWires_scale {S : Set ((I → F) → F)} {u : (I → F) → F}
    (hu : u ∈ scaledFieldWires S) (a : F) : (fun x => a * u x) ∈ scaledFieldWires S := by
  rcases hu with ⟨v, hv, b, rfl⟩
  exact ⟨v, hv, a * b, funext fun _ => (mul_assoc _ _ _).symm⟩

theorem scaledFieldWires_mono {S T : Set ((I → F) → F)} (h : S ⊆ T) :
    scaledFieldWires S ⊆ scaledFieldWires T := by
  rintro u ⟨v, hv, a, rfl⟩
  exact ⟨v, h hv, a, rfl⟩

theorem scaledFieldWires_substitute {S : Set ((I → F) → F)} {T : Set ((J → F) → F)}
    {g : (J → F) → I → F} (h : ∀ u ∈ S, u ∘ g ∈ scaledFieldWires T) (u : (I → F) → F)
    (hu : u ∈ scaledFieldWires S) : u ∘ g ∈ scaledFieldWires T := by
  rcases hu with ⟨v, hv, a, rfl⟩
  exact scaledFieldWires_scale (h v hv) a

end Wires

/-- One gate adds two scaled available signals. All earlier signals remain
    available, and inputs and outputs may be scaled without addition. -/
inductive FieldLinearSteps {F I : Type*} [Semiring F] (S : Set ((I → F) → F)) :
    ℕ → Set ((I → F) → F) → Prop
  | none : FieldLinearSteps S 0 S
  | add {n T u v} (h : FieldLinearSteps S n T) (hu : u ∈ scaledFieldWires T)
      (hv : v ∈ scaledFieldWires T) : FieldLinearSteps S (n + 1) (insert (fun x => u x + v x) T)

namespace FieldLinearSteps

variable {F I J : Type*} [Semiring F] {S T U : Set ((I → F) → F)}

theorem available {n : ℕ} (h : FieldLinearSteps S n T) : S ⊆ T := by
  induction h with
  | none => exact Set.Subset.rfl
  | add _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem append {n k : ℕ} (h : FieldLinearSteps S n T) (g : FieldLinearSteps T k U) :
    FieldLinearSteps S (n + k) U := by
  induction g with
  | none => simpa using h
  | add _ hu hv ih => exact .add ih hu hv

/-- Substitute wires from another circuit, with scaling and relabeling free. -/
theorem substitute {n : ℕ} (h : FieldLinearSteps S n T) (g : (J → F) → I → F)
    (V : Set ((J → F) → F)) (hInput : ∀ u ∈ S, u ∘ g ∈ scaledFieldWires V) :
    ∃ W, FieldLinearSteps V n W ∧ ∀ u ∈ T, u ∘ g ∈ scaledFieldWires W := by
  induction h with
  | none => exact ⟨V, .none, hInput⟩
  | @add n T u v _ hu hv ih =>
    obtain ⟨W, hW, hOutput⟩ := ih
    let w (x : J → F) := u (g x) + v (g x)
    refine ⟨insert w W, hW.add (scaledFieldWires_substitute hOutput u hu)
      (scaledFieldWires_substitute hOutput v hv), ?_⟩
    rintro f (rfl | hf)
    · exact scaledFieldWires_include (Set.mem_insert _ _)
    · exact scaledFieldWires_mono (Set.subset_insert _ _) (hOutput f hf)

/-- A counted multiply-add trace also realizes a linear circuit with the
    same number of additions. -/
theorem of_multiplyAdd {n : ℕ} (h : MultiplyAddSteps S n T) : FieldLinearSteps S n T := by
  induction h with
  | none => exact .none
  | gate _ a hu hv ih =>
    exact .add ih (scaledFieldWires_scale (scaledFieldWires_include hu) a) (scaledFieldWires_include hv)

end FieldLinearSteps

/-- A finite linear map admits an actual ordered circuit with the given count. -/
def HasFieldLinearCircuit {F I O : Type*} [Semiring F] (f : (I → F) → O → F) (n : ℕ) : Prop :=
  ∃ T, FieldLinearSteps (multiplyAddInputs F I) n T ∧ ∀ o, (fun x => f x o) ∈ scaledFieldWires T

theorem HasFieldLinearCircuit.of_multiplyAdd {F I O : Type*} [Semiring F]
    {f : (I → F) → O → F} {n : ℕ} (h : HasMultiplyAddCircuit f n) : HasFieldLinearCircuit f n := by
  obtain ⟨T, hT, hOutput⟩ := h
  exact ⟨T, FieldLinearSteps.of_multiplyAdd hT, fun o => scaledFieldWires_include (hOutput o)⟩

theorem HasFieldLinearCircuit.comp {F I J O : Type*} [Semiring F]
    {f : (I → F) → J → F} {g : (J → F) → O → F} {n m : ℕ}
    (hf : HasFieldLinearCircuit f n) (hg : HasFieldLinearCircuit g m) :
    HasFieldLinearCircuit (g ∘ f) (n + m) := by
  obtain ⟨S, hS, hfOut⟩ := hf
  obtain ⟨T, hT, hgOut⟩ := hg
  have hInput : ∀ u ∈ multiplyAddInputs F J, u ∘ f ∈ scaledFieldWires S := by
    rintro u (rfl | ⟨j, rfl⟩)
    · exact scaledFieldWires_include (hS.available (Set.mem_insert _ _))
    · exact hfOut j
  obtain ⟨V, hV, hOut⟩ := hT.substitute f S hInput
  refine ⟨V, hS.append hV, fun o => ?_⟩
  exact scaledFieldWires_substitute hOut _ (hgOut o)

/-- A scalar times one input at every output uses no addition gates. -/
theorem fieldLinearCircuit_wiring {F I O : Type*} [Semiring F] (a : O → F) (r : O → I) :
    HasFieldLinearCircuit (fun x o => a o * x (r o)) 0 := by
  refine ⟨multiplyAddInputs F I, .none, fun o => ?_⟩
  have hw : (fun x : I → F => x (r o)) ∈ multiplyAddInputs F I :=
    Set.mem_insert_of_mem _ ⟨r o, rfl⟩
  exact scaledFieldWires_scale (scaledFieldWires_include hw) (a o)

/-- Reordering inputs and outputs preserves the count. -/
theorem HasFieldLinearCircuit.reindex {F I O I' O' : Type*} [Semiring F]
    {f : (I → F) → O → F} {n : ℕ} (h : HasFieldLinearCircuit f n) (eI : I' ≃ I) (eO : O' ≃ O) :
    HasFieldLinearCircuit (fun x j => f (x ∘ eI.symm) (eO j)) n := by
  have hI : HasFieldLinearCircuit (fun x : I' → F => x ∘ eI.symm) 0 := by
    simpa only [one_mul, Function.comp_def] using fieldLinearCircuit_wiring (fun _ : I => (1 : F)) eI.symm
  have hO : HasFieldLinearCircuit (fun x : O → F => x ∘ eO) 0 := by
    simpa only [one_mul, Function.comp_def] using fieldLinearCircuit_wiring (fun _ : O' => (1 : F)) eO
  simpa only [Nat.zero_add, Nat.add_zero, Function.comp_def] using (hI.comp h).comp hO

/-- Supplying zero outside the selected inputs and reading a subset of the
    outputs is a free wiring operation. -/
theorem HasFieldLinearCircuit.restrictSelected {F I : Type*} [Semiring F]
    {f : (I → F) → I → F} {n : ℕ} (h : HasFieldLinearCircuit f n)
    (p : I → Prop) [DecidablePred p] :
    HasFieldLinearCircuit (fun (x : {i // p i} → F) (j : {i // ¬p i}) =>
      f (fun i => if h : p i then x ⟨i, h⟩ else 0) j.val) n := by
  let g (x : {i // p i} → F) (i : I) := if hi : p i then x ⟨i, hi⟩ else 0
  have hi : HasFieldLinearCircuit g 0 := by
    refine ⟨multiplyAddInputs F _, .none, fun i => scaledFieldWires_include ?_⟩
    by_cases hp : p i
    · exact Set.mem_insert_of_mem _ ⟨⟨i, hp⟩, funext fun _ => by simp [g, hp]⟩
    · have he : (fun x => g x i) = 0 := funext fun _ => by simp [g, hp]
      rw [he]
      exact Set.mem_insert _ _
  have ho : HasFieldLinearCircuit (fun (x : I → F) (j : {i // ¬p i}) => x j.val) 0 := by
    simpa only [one_mul] using fieldLinearCircuit_wiring (fun _ : {i // ¬p i} => (1 : F)) Subtype.val
  simpa only [Nat.zero_add, Nat.add_zero, Function.comp_def] using (hi.comp h).comp ho

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
