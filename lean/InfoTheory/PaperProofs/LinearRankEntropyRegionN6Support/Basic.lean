import Mathlib

/-!
# Rank vectors, linear rank cones and the subspace distance

The rank vector of a tuple of subspaces, the conic hull of all rank vectors over a collection of
fields, its closure (the closed linear rank cone), and the subspace distance
`dim (U + U') - dim (U ∩ U')` with its triangle inequality and the rank-Lipschitz bound.
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

/-- Coordinates indexed by the subsets of `[n]`. -/
abbrev RankSpace (n : ℕ) : Type := Finset (Fin n) → ℝ

section Dim

variable {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]

/-- The dimension of a subspace, as a real number. -/
noncomputable def rdim (U : Submodule K W) : ℝ := (finrank K U : ℝ)

/-- The rank vector `S ↦ dim (∑_{i ∈ S} V i)` of a tuple of subspaces. -/
noncomputable def rankVec {n : ℕ} (V : Fin n → Submodule K W) : RankSpace n :=
  fun S => (finrank K ↥(S.sup V) : ℝ)

/-- The subspace distance `dim (U + U') - dim (U ∩ U')`. -/
noncomputable def sdist (U U' : Submodule K W) : ℝ :=
  (finrank K ↥(U ⊔ U') : ℝ) - (finrank K ↥(U ⊓ U') : ℝ)

/-- The distance of two tuples: the sum of the subspace distances. -/
noncomputable def tupleDist {n : ℕ} (V V' : Fin n → Submodule K W) : ℝ :=
  ∑ i, sdist (V i) (V' i)

theorem rankVec_apply {n : ℕ} (V : Fin n → Submodule K W) (S : Finset (Fin n)) :
    rankVec V S = rdim (S.sup V) := rfl

theorem rdim_nonneg (U : Submodule K W) : 0 ≤ rdim U := Nat.cast_nonneg _

@[simp] theorem rdim_bot : rdim (⊥ : Submodule K W) = 0 := by simp [rdim]

theorem rdim_map_inj {W' : Type*} [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    (hf : Function.Injective f) (U : Submodule K W) : rdim (U.map f) = rdim U := by
  unfold rdim
  exact_mod_cast (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf U)).symm

variable [FiniteDimensional K W]

theorem rdim_mono {U U' : Submodule K W} (h : U ≤ U') : rdim U ≤ rdim U' := by
  unfold rdim; exact_mod_cast Submodule.finrank_mono h

theorem rdim_sup_add_inf (U U' : Submodule K W) :
    rdim (U ⊔ U') + rdim (U ⊓ U') = rdim U + rdim U' := by
  unfold rdim; exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem rdim_sup_le (U U' : Submodule K W) : rdim (U ⊔ U') ≤ rdim U + rdim U' := by
  have := rdim_sup_add_inf U U'; have := rdim_nonneg (U ⊓ U'); linarith

theorem sdist_eq (U U' : Submodule K W) :
    sdist U U' = rdim U + rdim U' - 2 * rdim (U ⊓ U') := by
  have := rdim_sup_add_inf U U'
  change rdim (U ⊔ U') - rdim (U ⊓ U') = _
  linarith

theorem sdist_nonneg (U U' : Submodule K W) : 0 ≤ sdist U U' :=
  sub_nonneg.2 (rdim_mono (le_trans inf_le_left le_sup_left))

@[simp] theorem sdist_self (U : Submodule K W) : sdist U U = 0 := by
  rw [sdist_eq, inf_idem]; ring

theorem sdist_comm (U U' : Submodule K W) : sdist U U' = sdist U' U := by
  rw [sdist_eq, sdist_eq, inf_comm]; ring

theorem sdist_of_le {U U' : Submodule K W} (h : U ≤ U') : sdist U U' = rdim U' - rdim U := by
  rw [sdist_eq, inf_eq_left.2 h]; ring

theorem eq_of_sdist_eq_zero {U U' : Submodule K W} (h : sdist U U' = 0) : U = U' := by
  have h1 : finrank K ↥(U ⊔ U') = finrank K ↥(U ⊓ U') := by
    have : (finrank K ↥(U ⊔ U') : ℝ) = finrank K ↥(U ⊓ U') := by
      unfold sdist at h; linarith
    exact_mod_cast this
  have h2 : U ⊓ U' = U ⊔ U' :=
    Submodule.eq_of_le_of_finrank_eq (le_trans inf_le_left le_sup_left) h1.symm
  exact le_antisymm (le_trans (le_sup_left.trans h2.ge) inf_le_right)
    (le_trans (le_sup_right.trans h2.ge) inf_le_left)

/-- **Lemma 1, first part.** The triangle inequality for the subspace distance. -/
theorem sdist_triangle (U U' U'' : Submodule K W) :
    sdist U U'' ≤ sdist U U' + sdist U' U'' := by
  rw [sdist_eq, sdist_eq, sdist_eq]
  have h1 := rdim_sup_add_inf (U ⊓ U') (U' ⊓ U'')
  have h2 : rdim ((U ⊓ U') ⊔ (U' ⊓ U'')) ≤ rdim U' :=
    rdim_mono (sup_le inf_le_right inf_le_left)
  have h3 : rdim ((U ⊓ U') ⊓ (U' ⊓ U'')) ≤ rdim (U ⊓ U'') :=
    rdim_mono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  linarith

theorem abs_rdim_sub_le (U U' : Submodule K W) : |rdim U - rdim U'| ≤ sdist U U' := by
  rw [sdist_eq, abs_le]
  have h1 := rdim_mono (inf_le_left : U ⊓ U' ≤ U)
  have h2 := rdim_mono (inf_le_right : U ⊓ U' ≤ U')
  constructor <;> linarith

private theorem rdim_sup_diff {X X' Y Y' : Submodule K W} (hX : X ≤ X') (hY : Y ≤ Y') :
    rdim (X' ⊔ Y') - rdim (X ⊔ Y) ≤ (rdim X' - rdim X) + (rdim Y' - rdim Y) := by
  have h1 := rdim_sup_add_inf X' (X ⊔ Y)
  have h2 : rdim X ≤ rdim (X' ⊓ (X ⊔ Y)) := rdim_mono (le_inf hX le_sup_left)
  have h3 := rdim_sup_add_inf Y' (X' ⊔ (X ⊔ Y))
  have h4 : rdim Y ≤ rdim (Y' ⊓ (X' ⊔ (X ⊔ Y))) :=
    rdim_mono (le_inf hY (le_sup_right.trans le_sup_right))
  have h5 : rdim (X' ⊔ Y') ≤ rdim (Y' ⊔ (X' ⊔ (X ⊔ Y))) :=
    rdim_mono (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
  linarith

theorem sdist_sup_le (A A' B B' : Submodule K W) :
    sdist (A ⊔ B) (A' ⊔ B') ≤ sdist A A' + sdist B B' := by
  have h := rdim_sup_diff (X := A ⊓ A') (X' := A ⊔ A') (Y := B ⊓ B') (Y' := B ⊔ B')
    (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left)
  have h1 : rdim ((A ⊔ B) ⊔ (A' ⊔ B')) = rdim ((A ⊔ A') ⊔ (B ⊔ B')) := by
    rw [sup_sup_sup_comm]
  have h2 : rdim ((A ⊓ A') ⊔ (B ⊓ B')) ≤ rdim ((A ⊔ B) ⊓ (A' ⊔ B')) :=
    rdim_mono (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
  change rdim _ - rdim _ ≤ (rdim _ - rdim _) + (rdim _ - rdim _)
  linarith

theorem sdist_finsetSup_le {ι : Type*} (S : Finset ι) (V V' : ι → Submodule K W) :
    sdist (S.sup V) (S.sup V') ≤ ∑ i ∈ S, sdist (V i) (V' i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert ha]
    exact (sdist_sup_le _ _ _ _).trans (by linarith)

theorem tupleDist_nonneg {n : ℕ} (V V' : Fin n → Submodule K W) : 0 ≤ tupleDist V V' :=
  Finset.sum_nonneg fun _ _ => sdist_nonneg _ _

theorem tupleDist_triangle {n : ℕ} (V V' V'' : Fin n → Submodule K W) :
    tupleDist V V'' ≤ tupleDist V V' + tupleDist V' V'' := by
  unfold tupleDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => sdist_triangle _ _ _

/-- **Lemma 1, second part.** Rank vectors are 1-Lipschitz for the tuple distance, coordinate by
coordinate (that is, in the sup norm). -/
theorem abs_rankVec_sub_le {n : ℕ} (V V' : Fin n → Submodule K W) (S : Finset (Fin n)) :
    |rankVec V S - rankVec V' S| ≤ tupleDist V V' :=
  (abs_rdim_sub_le _ _).trans <| (sdist_finsetSup_le S V V').trans <|
    Finset.sum_le_univ_sum_of_nonneg fun _ => sdist_nonneg _ _

/-- The norm form of Lemma 1, second part. -/
theorem norm_rankVec_sub_le {n : ℕ} (V V' : Fin n → Submodule K W) :
    ‖rankVec V - rankVec V'‖ ≤ tupleDist V V' :=
  (pi_norm_le_iff_of_nonneg (tupleDist_nonneg V V')).2 fun S => by
    simpa [Real.norm_eq_abs] using abs_rankVec_sub_le V V' S

end Dim

section Transport

variable {K : Type u} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {W' : Type*} [AddCommGroup W'] [Module K W']

theorem finsetSup_map {ι : Type*} (f : W →ₗ[K] W') (S : Finset ι) (V : ι → Submodule K W) :
    S.sup (fun i => (V i).map f) = (S.sup V).map f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sup_insert, Finset.sup_insert, ih, Submodule.map_sup]

/-- An injective linear map does not change the rank vector. -/
theorem rankVec_map {n : ℕ} (f : W →ₗ[K] W') (hf : Function.Injective f)
    (V : Fin n → Submodule K W) : rankVec (fun i => (V i).map f) = rankVec V := by
  funext S
  rw [rankVec_apply, rankVec_apply, finsetSup_map, rdim_map_inj f hf]

theorem sdist_map (f : W →ₗ[K] W') (hf : Function.Injective f) (U U' : Submodule K W) :
    sdist (U.map f) (U'.map f) = sdist U U' := by
  change rdim _ - rdim _ = rdim _ - rdim _
  rw [← Submodule.map_sup, ← Submodule.map_inf f hf, rdim_map_inj f hf, rdim_map_inj f hf]

theorem tupleDist_map {n : ℕ} (f : W →ₗ[K] W') (hf : Function.Injective f)
    (V V' : Fin n → Submodule K W) :
    tupleDist (fun i => (V i).map f) (fun i => (V' i).map f) = tupleDist V V' := by
  unfold tupleDist; simp only [sdist_map f hf]

end Transport

section Cones

/-- A collection of fields. -/
abbrev FieldClass : Type (u + 1) := ∀ (K : Type u) [Field K], Prop

/-- The collection contains at least one field. -/
def FieldClass.Nonempty (Φ : FieldClass.{u}) : Prop := ∃ (K : Type u) (_ : Field K), Φ K

/-- `h` is the rank vector of `n` subspaces of a finite-dimensional space over a field in `Φ`. -/
def IsRankVector (Φ : FieldClass.{u}) (n : ℕ) (h : RankSpace n) : Prop :=
  ∃ (K : Type u) (_ : Field K) (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
    (_ : FiniteDimensional K W) (V : Fin n → Submodule K W), Φ K ∧ rankVec V = h

open scoped NNReal in
/-- The conic hull of the rank vectors: all finite nonnegative combinations, including `0`. -/
def rankCone (Φ : FieldClass.{u}) (n : ℕ) : Set (RankSpace n) :=
  (Submodule.span ℝ≥0 {h | IsRankVector Φ n h} : Set (RankSpace n))

/-- The closed `n`-variable linear rank cone over `Φ`. -/
def closedRankCone (Φ : FieldClass.{u}) (n : ℕ) : Set (RankSpace n) :=
  closure (rankCone Φ n)

open scoped NNReal

theorem rankCone_subset (Φ : FieldClass.{u}) (n : ℕ) : rankCone Φ n ⊆ closedRankCone Φ n :=
  subset_closure

theorem IsRankVector.mem_rankCone {Φ : FieldClass.{u}} {n : ℕ} {h : RankSpace n}
    (hh : IsRankVector Φ n h) : h ∈ rankCone Φ n := Submodule.subset_span hh

theorem isRankVector_rankVec {Φ : FieldClass.{u}} {K : Type u} [Field K] (hK : Φ K) {W : Type u}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n : ℕ} (V : Fin n → Submodule K W) :
    IsRankVector Φ n (rankVec V) := ⟨K, _, W, _, _, ‹_›, V, hK, rfl⟩

theorem isClosed_closedRankCone (Φ : FieldClass.{u}) (n : ℕ) : IsClosed (closedRankCone Φ n) :=
  isClosed_closure

theorem zero_mem_closedRankCone (Φ : FieldClass.{u}) (n : ℕ) : 0 ∈ closedRankCone Φ n :=
  subset_closure (Submodule.zero_mem _)

theorem add_mem_closedRankCone {Φ : FieldClass.{u}} {n : ℕ} {x y : RankSpace n}
    (hx : x ∈ closedRankCone Φ n) (hy : y ∈ closedRankCone Φ n) :
    x + y ∈ closedRankCone Φ n :=
  map_mem_closure₂ continuous_add hx hy fun _ ha _ hb => Submodule.add_mem _ ha hb

theorem smul_mem_closedRankCone {Φ : FieldClass.{u}} {n : ℕ} {x : RankSpace n} {c : ℝ}
    (hc : 0 ≤ c) (hx : x ∈ closedRankCone Φ n) : c • x ∈ closedRankCone Φ n := by
  refine map_mem_closure (continuous_const_smul c) hx fun a ha => ?_
  exact Submodule.smul_mem (Submodule.span ℝ≥0 {h | IsRankVector Φ n h}) (⟨c, hc⟩ : ℝ≥0) ha

/-- A linear functional that is nonnegative on all rank vectors is nonnegative on the closed
cone. -/
theorem nonneg_on_closedRankCone {Φ : FieldClass.{u}} {n : ℕ} (ℓ : RankSpace n →ₗ[ℝ] ℝ)
    (h : ∀ x, IsRankVector Φ n x → 0 ≤ ℓ x) {x : RankSpace n} (hx : x ∈ closedRankCone Φ n) :
    0 ≤ ℓ x := by
  have hc : IsClosed {y : RankSpace n | 0 ≤ ℓ y} :=
    isClosed_le continuous_const ℓ.continuous_of_finiteDimensional
  refine closure_minimal (fun y hy => ?_) hc hx
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Set.mem_ofPred_eq, map_add] at *; linarith
  | smul c a _ ha =>
    have : ℓ (c • a) = (c : ℝ) * ℓ a := by
      rw [NNReal.smul_def, map_smul, smul_eq_mul]
    simp only [Set.mem_ofPred_eq, this] at *; exact mul_nonneg c.2 ha

end Cones

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
