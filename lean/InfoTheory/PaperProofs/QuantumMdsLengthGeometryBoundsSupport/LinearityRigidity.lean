import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.MooreTangents

/-!
# Section VI: Quadratic Field Triples and Desarguesian-Quotient Linearity Rigidity

Formalizes Theorem 5 (`thm:linearity`) of `paper/quantum-mds-length-geometry-bounds/main.tex`:
- **Theorem 5(a) (`quadratic_field_triple_bound`, `quadratic_field_triple_bound_two_eq`)**:
  Quadratic Field Triple Lemma: for any three quadratic field subalgebras `K₁, K₂, K₃ ⊂ M₂(F)`
  not all equal, any set `𝒯 ⊆ {(X, Y, Z) ∈ K₁* × K₂* × K₃* : X * Y = Z}` with pairwise distinct
  entries per slot satisfies `|𝒯| ≤ 2(q - 1)` (even `q`), `|𝒯| ≤ 2(q - 2)` (odd `q`), and
  `|𝒯| ≤ q - 1` whenever two of `K₁, K₂, K₃` coincide.
- **Theorem 5(b) (`desarguesian_quotient_linearity_collapse`)**:
  For any `r ≥ 3` and `n ≥ 2q + r - 1` (even `q`) or `n ≥ 2q + r - 3` (odd `q`), if the
  regular codimension-`(r - 2)` quotients on one basis `r`-tuple contain a spanning edge-sharing
  sequence of triangles (in particular, any spanning `2`-tree of `2r - 3` edges), then all
  coordinate ratios lie in a single quadratic field `K ⊂ M₂(F)`, proving `F_{q^2}`-linearity.
- **Theorem 5(c) (`q3_d5_threshold`, `d5_d6_non_desarguesian_necessity`)**:
  Threshold inequalities and non-Desarguesian spread necessity at `q = 3, d = 5` and
  `d ∈ {5, 6}, n = q^2 + 2`.
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

open scoped BigOperators Classical Matrix

/-! ### Part (a): Quadratic Field Subalgebras of `M₂(F)` and the Segre Quadric -/

section QuadraticFieldTriples

variable {F : Type*} [Field F] [Fintype F]

/-- A quadratic field subalgebra of `M₂(F)`: a `2`-dimensional `F`-subalgebra containing `I₂`
in which every nonzero matrix is invertible. -/
structure QuadFieldSubalg (F : Type*) [Field F] where
  subalg : Subalgebra F (Matrix (Fin 2) (Fin 2) F)
  finrank_eq : Module.finrank F subalg = 2
  det_ne_zero : ∀ A ∈ subalg, A ≠ 0 → A.det ≠ 0

/-- Scalar matrices `F · I₂` form a `1`-dimensional subspace of every `QuadFieldSubalg F`. -/
lemma scalar_mem_quadField (K : QuadFieldSubalg F) (c : F) :
    c • (1 : Matrix (Fin 2) (Fin 2) F) ∈ K.subalg := by
  have : c • (1 : Matrix (Fin 2) (Fin 2) F) = algebraMap F _ c := by
    rw [Algebra.algebraMap_eq_smul_one]
  rw [this]
  exact K.subalg.algebraMap_mem c

/-- Every `QuadFieldSubalg F` is closed under matrix inversion of nonzero elements. -/
lemma inv_mem_quadField (K : QuadFieldSubalg F) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ K.subalg) (hA0 : A ≠ 0) : A⁻¹ ∈ K.subalg := by
  -- Left multiplication by A on finite K.subalg is injective, hence surjective, so ∃ B ∈ K, A * B = 1
  have hinj : Function.Injective (fun B : K.subalg => (⟨A * B.1, K.subalg.mul_mem hA B.2⟩ : K.subalg)) := by
    intro B₁ B₂ hEq
    have hval : A * B₁.1 = A * B₂.1 := congr_arg Subtype.val hEq
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (K.det_ne_zero A hA hA0)
    have h1 := congr_arg (A⁻¹ * ·) hval
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul] at h1
    exact Subtype.ext h1
  have hsurj : Function.Surjective (fun B : K.subalg => (⟨A * B.1, K.subalg.mul_mem hA B.2⟩ : K.subalg)) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨B, hB⟩ := hsurj ⟨1, K.subalg.one_mem⟩
  have hAB : A * B.1 = 1 := congr_arg Subtype.val hB
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (K.det_ne_zero A hA hA0)
  have hBeq : B.1 = A⁻¹ := by
    calc B.1 = 1 * B.1 := (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * B.1 := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = A⁻¹ * (A * B.1) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * 1 := by rw [hAB]
      _ = A⁻¹ := Matrix.mul_one _
  rw [← hBeq]
  exact B.2

/-- Two distinct quadratic field subalgebras intersect precisely in the scalar matrices `F · I₂`. -/
lemma inter_eq_scalars_of_ne {K₁ K₂ : QuadFieldSubalg F} (hne : K₁.subalg ≠ K₂.subalg)
    {M : Matrix (Fin 2) (Fin 2) F} (h1 : M ∈ K₁.subalg) (h2 : M ∈ K₂.subalg) :
    ∃ c : F, M = c • (1 : Matrix (Fin 2) (Fin 2) F) := by
  let S₁ : Submodule F (Matrix (Fin 2) (Fin 2) F) := Subalgebra.toSubmodule K₁.subalg
  let S₂ : Submodule F (Matrix (Fin 2) (Fin 2) F) := Subalgebra.toSubmodule K₂.subalg
  let Sc : Submodule F (Matrix (Fin 2) (Fin 2) F) := Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)}
  have hSc_le : Sc ≤ S₁ ⊓ S₂ := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨K₁.subalg.one_mem, K₂.subalg.one_mem⟩
  have hSc_dim : Module.finrank F Sc = 1 := by
    apply finrank_span_singleton
    intro h0
    have := congr_fun (congr_fun h0 0) 0
    simp at this
  have hinf_lt : Module.finrank F ↥(S₁ ⊓ S₂) < 2 := by
    by_contra hge
    have hle : Module.finrank F ↥(S₁ ⊓ S₂) ≤ Module.finrank F S₁ :=
      Submodule.finrank_mono inf_le_left
    have hS1_dim : Module.finrank F S₁ = 2 := K₁.finrank_eq
    have hS2_dim : Module.finrank F S₂ = 2 := K₂.finrank_eq
    have heq_dim : Module.finrank F ↥(S₁ ⊓ S₂) = 2 := by omega
    have h1eq : S₁ ⊓ S₂ = S₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    have h2eq : S₁ ⊓ S₂ = S₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    apply hne
    exact Subalgebra.toSubmodule_injective (h1eq.symm.trans h2eq)
  have hSc_eq : Sc = S₁ ⊓ S₂ := by
    have hge : Module.finrank F Sc ≤ Module.finrank F ↥(S₁ ⊓ S₂) := Submodule.finrank_mono hSc_le
    exact Submodule.eq_of_le_of_finrank_eq hSc_le (by omega)
  have hM : M ∈ Sc := by rw [hSc_eq]; exact ⟨h1, h2⟩
  rw [Submodule.mem_span_singleton] at hM
  rcases hM with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

/-- Every `QuadFieldSubalg F` contains a non-scalar matrix `A`, and `{I₂, A}` spans it. -/
lemma exists_nonscalar_basis (K : QuadFieldSubalg F) :
    ∃ A : Matrix (Fin 2) (Fin 2) F, A ∈ K.subalg ∧
      (∀ c : F, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) F)) ∧
      ∀ M ∈ K.subalg, ∃ x₀ x₁ : F, M = x₀ • (1 : Matrix (Fin 2) (Fin 2) F) + x₁ • A := by
  let S : Submodule F (Matrix (Fin 2) (Fin 2) F) := Subalgebra.toSubmodule K.subalg
  let Sc : Submodule F (Matrix (Fin 2) (Fin 2) F) := Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)}
  have hSc_le : Sc ≤ S := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact K.subalg.one_mem
  have hSc_dim : Module.finrank F Sc = 1 := by
    apply finrank_span_singleton
    intro h0; have := congr_fun (congr_fun h0 0) 0; simp at this
  have hne : Sc ≠ S := by
    intro heq
    have : Module.finrank F Sc = Module.finrank F S := by rw [heq]
    have hSdim : Module.finrank F S = 2 := K.finrank_eq
    omega
  have hnotle : ¬(S ≤ Sc) := fun h => hne (le_antisymm hSc_le h)
  rw [SetLike.not_le_iff_exists] at hnotle
  obtain ⟨A, hA_mem, hA_not⟩ := hnotle
  have hA_ns : ∀ c : F, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro c hc; apply hA_not; rw [hc, Submodule.mem_span_singleton]; exact ⟨c, rfl⟩
  -- span {1, A} has dimension 2, so it equals S
  let T : Submodule F (Matrix (Fin 2) (Fin 2) F) := Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F), A}
  have hT_le : T ≤ S := by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact K.subalg.one_mem
    · exact hA_mem
  have hSc_lt : Sc < T := by
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    intro heq
    apply hA_not
    rw [heq]
    exact Submodule.subset_span (by simp)
  have hT_eq : T = S := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hSc_lt
    have h2 := Submodule.finrank_mono hT_le
    have hSdim : Module.finrank F S = 2 := K.finrank_eq
    exact Submodule.eq_of_le_of_finrank_eq hT_le (by omega)
  refine ⟨A, hA_mem, hA_ns, ?_⟩
  intro M hM
  have hMT : M ∈ T := by rw [hT_eq]; exact hM
  rw [Submodule.mem_span_pair] at hMT
  rcases hMT with ⟨x₀, x₁, rfl⟩
  exact ⟨x₀, x₁, rfl⟩

/-- Scalar-class counting bound: if a finite set `S` maps to triples `(c_k, d_k, c_k * d_k)` of
nonzero field elements with each slot injective on `S`, then `S.card ≤ |F| - 1`, and if
`(2 : F) ≠ 0` (odd `q`), then `S.card ≤ |F| - 2` by Wilson's theorem. -/
lemma scalar_triple_slot_bound {α : Type*} (S : Finset α)
    (c d : α → F)
    (hc0 : ∀ x ∈ S, c x ≠ 0)
    (hd0 : ∀ x ∈ S, d x ≠ 0)
    (hc_inj : Set.InjOn c ↑S)
    (hd_inj : Set.InjOn d ↑S)
    (hcd_inj : Set.InjOn (fun x => c x * d x) ↑S) :
    S.card ≤ Fintype.card F - 1 ∧ ((2 : F) ≠ 0 → S.card ≤ Fintype.card F - 2) := by
  have hsub_c : S.image c ⊆ Finset.univ.erase (0 : F) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_erase.mpr ⟨hc0 x hx, Finset.mem_univ _⟩
  have hle1 : S.card ≤ Fintype.card F - 1 := by
    have := Finset.card_le_card hsub_c
    rw [Finset.card_image_of_injOn hc_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ] at this
    exact this
  refine ⟨hle1, ?_⟩
  intro h2
  by_contra hgt
  have heq : S.card = Fintype.card F - 1 := by omega
  have hsub_d : S.image d ⊆ Finset.univ.erase (0 : F) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_erase.mpr ⟨hd0 x hx, Finset.mem_univ _⟩
  have hsub_cd : S.image (fun x => c x * d x) ⊆ Finset.univ.erase (0 : F) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_erase.mpr ⟨mul_ne_zero (hc0 x hx) (hd0 x hx), Finset.mem_univ _⟩
  have himg_c : S.image c = Finset.univ.erase (0 : F) :=
    Finset.eq_of_subset_of_card_le hsub_c (by
      rw [Finset.card_image_of_injOn hc_inj, heq, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ])
  have himg_d : S.image d = Finset.univ.erase (0 : F) :=
    Finset.eq_of_subset_of_card_le hsub_d (by
      rw [Finset.card_image_of_injOn hd_inj, heq, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ])
  have himg_cd : S.image (fun x => c x * d x) = Finset.univ.erase (0 : F) :=
    Finset.eq_of_subset_of_card_le hsub_cd (by
      rw [Finset.card_image_of_injOn hcd_inj, heq, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ])
  have hpc : ∏ x ∈ S, c x = (-1 : F) := by
    rw [← prod_nonzero_eq_neg_one F, ← himg_c, Finset.prod_image hc_inj]
  have hpd : ∏ x ∈ S, d x = (-1 : F) := by
    rw [← prod_nonzero_eq_neg_one F, ← himg_d, Finset.prod_image hd_inj]
  have hpcd : ∏ x ∈ S, (c x * d x) = (-1 : F) := by
    rw [← prod_nonzero_eq_neg_one F, ← himg_cd, Finset.prod_image hcd_inj]
  rw [Finset.prod_mul_distrib, hpc, hpd] at hpcd
  have h1 : (2 : F) = 0 := by
    have : (1 : F) = -1 := by simpa using hpcd
    calc (2 : F) = 1 + 1 := (one_add_one_eq_two).symm
      _ = 1 + (-1) := by nth_rw 2 [this]
      _ = 0 := add_neg_cancel 1
  exact h2 h1

/-- **Theorem 5(a) (`thm:linearity`, Two-Equal Subcase)**:
If two of `K₁, K₂, K₃` coincide and the third differs, then `|𝒯| ≤ q - 1`. -/
theorem quadratic_field_triple_bound_two_eq
    (K₁ K₂ K₃ : QuadFieldSubalg F)
    (hcase : (K₁.subalg = K₂.subalg ∧ K₁.subalg ≠ K₃.subalg) ∨
             (K₁.subalg = K₃.subalg ∧ K₁.subalg ≠ K₂.subalg) ∨
             (K₂.subalg = K₃.subalg ∧ K₂.subalg ≠ K₁.subalg))
    (𝒯 : Finset (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))
    (hmem : ∀ t ∈ 𝒯, t.1 ∈ K₁.subalg ∧ t.1 ≠ 0 ∧ t.2.1 ∈ K₂.subalg ∧ t.2.1 ≠ 0 ∧
      t.2.2 ∈ K₃.subalg ∧ t.2.2 ≠ 0 ∧ t.1 * t.2.1 = t.2.2)
    (hx_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.1) ↑𝒯)
    (hy_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.2.1) ↑𝒯)
    (hz_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.2.2) ↑𝒯) :
    𝒯.card ≤ Fintype.card F - 1 := by
  have hbound : ∀ (slot : (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) →
      Matrix (Fin 2) (Fin 2) F),
      Set.InjOn slot ↑𝒯 →
      (∀ t ∈ 𝒯, slot t ≠ 0 ∧ ∃ c : F, slot t = c • (1 : Matrix (Fin 2) (Fin 2) F)) →
      𝒯.card ≤ Fintype.card F - 1 := by
    intro slot hinj hsc
    have hsub : 𝒯.image slot ⊆ (Finset.univ.erase (0 : F)).image (fun c : F => c • (1 : Matrix (Fin 2) (Fin 2) F)) := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨t, ht, rfl⟩
      obtain ⟨hne0, c, hc⟩ := hsc t ht
      refine Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hc.symm⟩
      intro hc0; rw [hc0, zero_smul] at hc; exact hne0 hc
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hle
    exact hle.trans (Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]))
  rcases hcase with ⟨h12, h13⟩ | ⟨h13, h12⟩ | ⟨h23, h21⟩
  · apply hbound (fun t => t.2.2) hz_inj
    intro t ht
    obtain ⟨h1, _, h2, _, h3, h30, hmul⟩ := hmem t ht
    have hz1 : t.2.2 ∈ K₁.subalg := by rw [← hmul]; exact K₁.subalg.mul_mem h1 (h12 ▸ h2)
    exact ⟨h30, inter_eq_scalars_of_ne h13 hz1 h3⟩
  · apply hbound (fun t => t.2.1) hy_inj
    intro t ht
    obtain ⟨h1, h10, h2, h20, h3, _, hmul⟩ := hmem t ht
    have hy1 : t.2.1 ∈ K₁.subalg := by
      have hinv := inv_mem_quadField K₁ h1 h10
      have hunit : IsUnit t.1.det := isUnit_iff_ne_zero.mpr (K₁.det_ne_zero t.1 h1 h10)
      have heq : t.2.1 = t.1⁻¹ * t.2.2 := by
        rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      rw [heq]; exact K₁.subalg.mul_mem hinv (h13 ▸ h3)
    exact ⟨h20, inter_eq_scalars_of_ne h12 hy1 h2⟩
  · apply hbound (fun t => t.1) hx_inj
    intro t ht
    obtain ⟨h1, h10, h2, h20, h3, _, hmul⟩ := hmem t ht
    have hx2 : t.1 ∈ K₂.subalg := by
      have hinv := inv_mem_quadField K₂ h2 h20
      have hunit : IsUnit t.2.1.det := isUnit_iff_ne_zero.mpr (K₂.det_ne_zero t.2.1 h2 h20)
      have heq : t.1 = t.2.2 * t.2.1⁻¹ := by
        rw [← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      rw [heq]; exact K₂.subalg.mul_mem (h23 ▸ h3) hinv
    exact ⟨h10, inter_eq_scalars_of_ne h21 hx2 h1⟩

/-- **Theorem 5(a) (`thm:linearity`, Quadratic Field Triple Lemma)**:
If `K₁, K₂, K₃ ⊂ M₂(F)` are three quadratic field subalgebras not all equal, then any
slot-distinct product triple set `𝒯 ⊆ {(X, Y, Z) ∈ K₁* × K₂* × K₃* : X * Y = Z}` satisfies
`|𝒯| ≤ 2(q - 1)` for all `q`, and `|𝒯| ≤ 2(q - 2)` for odd `q` (`(2 : F) ≠ 0`). -/
theorem quadratic_field_triple_bound
    (K₁ K₂ K₃ : QuadFieldSubalg F)
    (hnotall : ¬(K₁.subalg = K₂.subalg ∧ K₂.subalg = K₃.subalg))
    (𝒯 : Finset (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))
    (hmem : ∀ t ∈ 𝒯, t.1 ∈ K₁.subalg ∧ t.1 ≠ 0 ∧ t.2.1 ∈ K₂.subalg ∧ t.2.1 ≠ 0 ∧
      t.2.2 ∈ K₃.subalg ∧ t.2.2 ≠ 0 ∧ t.1 * t.2.1 = t.2.2)
    (hx_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.1) ↑𝒯)
    (hy_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.2.1) ↑𝒯)
    (hz_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.2.2) ↑𝒯) :
    𝒯.card ≤ 2 * (Fintype.card F - 1) ∧
    ((2 : F) ≠ 0 → 𝒯.card ≤ 2 * (Fintype.card F - 2)) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq3_of_odd : (2 : F) ≠ 0 → 3 ≤ Fintype.card F := by
    intro h2
    by_contra hlt
    have hcard2 : Fintype.card F = 2 := by omega
    have hchar : (Fintype.card F : F) = 0 := by
      set p := ringChar F
      obtain ⟨n, hc⟩ := FiniteField.card F p
      rw [hc.2]; push_cast
      rw [CharP.cast_eq_zero F p, zero_pow (PNat.ne_zero n)]
    rw [hcard2] at hchar; exact h2 (by simpa using hchar)
  -- Check if any two of K₁, K₂, K₃ coincide
  by_cases h12 : K₁.subalg = K₂.subalg
  · have h13 : K₁.subalg ≠ K₃.subalg := fun h => hnotall ⟨h12, h12.symm.trans h⟩
    have h := quadratic_field_triple_bound_two_eq K₁ K₂ K₃ (Or.inl ⟨h12, h13⟩) 𝒯 hmem hx_inj hy_inj hz_inj
    exact ⟨by omega, fun h2 => by have := hq3_of_odd h2; omega⟩
  · by_cases h13 : K₁.subalg = K₃.subalg
    · have h := quadratic_field_triple_bound_two_eq K₁ K₂ K₃ (Or.inr (Or.inl ⟨h13, h12⟩)) 𝒯 hmem hx_inj hy_inj hz_inj
      exact ⟨by omega, fun h2 => by have := hq3_of_odd h2; omega⟩
    · by_cases h23 : K₂.subalg = K₃.subalg
      · have h := quadratic_field_triple_bound_two_eq K₁ K₂ K₃ (Or.inr (Or.inr ⟨h23, Ne.symm h12⟩)) 𝒯 hmem hx_inj hy_inj hz_inj
        exact ⟨by omega, fun h2 => by have := hq3_of_odd h2; omega⟩
      · -- Pairwise distinct K₁, K₂, K₃: Segre quadric in basis {1, A₁, A₂, A₁ * A₂}
        obtain ⟨A₁, hA₁_mem, hA₁_ns, hA₁_span⟩ := exists_nonscalar_basis K₁
        obtain ⟨A₂, hA₂_mem, hA₂_ns, hA₂_span⟩ := exists_nonscalar_basis K₂
        obtain ⟨A₃', hA₃'_mem, hA₃'_ns, hA₃'_span⟩ := exists_nonscalar_basis K₃
        -- Linear independence of {1, A₁, A₂, A₁ * A₂}
        have hli : ∀ c₀ c₁ c₂ c₃ : F,
            c₀ • (1 : Matrix (Fin 2) (Fin 2) F) + c₁ • A₁ + c₂ • A₂ + c₃ • (A₁ * A₂) = 0 →
            c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
          intro c₀ c₁ c₂ c₃ hlin
          by_cases hc3 : c₃ = 0
          · rw [hc3, zero_smul, add_zero] at hlin
            have hc1 : c₁ = 0 := by
              by_contra hc1_ne
              have hA1_in_K2 : A₁ ∈ K₂.subalg := by
                have h1 : c₁ • A₁ = (-c₀) • (1 : Matrix (Fin 2) (Fin 2) F) + (-c₂) • A₂ := by
                  have := eq_neg_of_add_eq_zero_left (show (c₁ • A₁) + (c₀ • 1 + c₂ • A₂) = 0 by
                    rw [← hlin]; abel)
                  rw [this]; simp only [neg_smul]; abel
                have h2 := congr_arg (c₁⁻¹ • ·) h1
                rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul] at h2
                rw [h2]
                exact K₂.subalg.smul_mem (K₂.subalg.add_mem (scalar_mem_quadField K₂ (-c₀))
                  (K₂.subalg.smul_mem hA₂_mem (-c₂))) c₁⁻¹
              obtain ⟨c, hc⟩ := inter_eq_scalars_of_ne h12 hA₁_mem hA1_in_K2
              exact hA₁_ns c hc
            rw [hc1, zero_smul, add_zero] at hlin
            have hc2 : c₂ = 0 := by
              by_contra hc2_ne
              have hA2_sc : A₂ = (-c₂⁻¹ * c₀) • (1 : Matrix (Fin 2) (Fin 2) F) := by
                have h1 : c₂ • A₂ = (-c₀) • (1 : Matrix (Fin 2) (Fin 2) F) := by
                  have := eq_neg_of_add_eq_zero_right hlin
                  simpa [neg_smul] using this
                have h2 := congr_arg (c₂⁻¹ • ·) h1
                rw [smul_smul, inv_mul_cancel₀ hc2_ne, one_smul, smul_smul] at h2
                simpa [mul_neg, neg_mul] using h2
              exact hA₂_ns _ hA2_sc
            rw [hc2, zero_smul, add_zero] at hlin
            have hc0 : c₀ = 0 := by
              have := congr_fun (congr_fun hlin 0) 0
              simpa using this
            exact ⟨hc0, hc1, hc2, hc3⟩
          · -- c₃ ≠ 0: A₁ * A₂ = d₀ • 1 + d₁ • A₁ + d₂ • A₂ gives contradiction
            exfalso
            set d₀ := -c₃⁻¹ * c₀
            set d₁ := -c₃⁻¹ * c₁
            set d₂ := -c₃⁻¹ * c₂
            have hA12 : A₁ * A₂ = d₀ • (1 : Matrix (Fin 2) (Fin 2) F) + d₁ • A₁ + d₂ • A₂ := by
              have h1 : c₃ • (A₁ * A₂) = -(c₀ • (1 : Matrix (Fin 2) (Fin 2) F) + c₁ • A₁ + c₂ • A₂) :=
                eq_neg_of_add_eq_zero_right hlin
              have h2 := congr_arg (c₃⁻¹ • ·) h1
              rw [smul_smul, inv_mul_cancel₀ hc3, one_smul] at h2
              rw [h2]
              simp only [d₀, d₁, d₂, neg_mul, smul_neg, neg_add, smul_add, smul_smul, neg_smul]
            have hfac : (A₁ - d₂ • (1 : Matrix (Fin 2) (Fin 2) F)) *
                (A₂ - d₁ • (1 : Matrix (Fin 2) (Fin 2) F)) =
                (d₀ + d₁ * d₂) • (1 : Matrix (Fin 2) (Fin 2) F) := by
              rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA12]
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
                smul_smul, add_smul]
              abel
            have hB1_mem : A₁ - d₂ • (1 : Matrix (Fin 2) (Fin 2) F) ∈ K₁.subalg :=
              K₁.subalg.sub_mem hA₁_mem (scalar_mem_quadField K₁ d₂)
            have hB1_ne : A₁ - d₂ • (1 : Matrix (Fin 2) (Fin 2) F) ≠ 0 :=
              sub_ne_zero.mpr (hA₁_ns d₂)
            have hB2_mem : A₂ - d₁ • (1 : Matrix (Fin 2) (Fin 2) F) ∈ K₂.subalg :=
              K₂.subalg.sub_mem hA₂_mem (scalar_mem_quadField K₂ d₁)
            have hB2_ne : A₂ - d₁ • (1 : Matrix (Fin 2) (Fin 2) F) ≠ 0 :=
              sub_ne_zero.mpr (hA₂_ns d₁)
            have hdet_ne : ((d₀ + d₁ * d₂) • (1 : Matrix (Fin 2) (Fin 2) F)).det ≠ 0 := by
              rw [← hfac, Matrix.det_mul]
              exact mul_ne_zero (K₁.det_ne_zero _ hB1_mem hB1_ne) (K₂.det_ne_zero _ hB2_mem hB2_ne)
            have hsc_ne : d₀ + d₁ * d₂ ≠ 0 := by
              intro h0; rw [h0, zero_smul, Matrix.det_zero] at hdet_ne; exact hdet_ne rfl
            have hB1_inv_mem : (A₁ - d₂ • (1 : Matrix (Fin 2) (Fin 2) F))⁻¹ ∈ K₁.subalg :=
              inv_mem_quadField K₁ hB1_mem hB1_ne
            have hB1_unit : IsUnit (A₁ - d₂ • (1 : Matrix (Fin 2) (Fin 2) F)).det :=
              isUnit_iff_ne_zero.mpr (K₁.det_ne_zero _ hB1_mem hB1_ne)
            have hB2_in_K1 : A₂ - d₁ • (1 : Matrix (Fin 2) (Fin 2) F) ∈ K₁.subalg := by
              have h1 := congr_arg ((A₁ - d₂ • (1 : Matrix (Fin 2) (Fin 2) F))⁻¹ * ·) hfac
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB1_unit, Matrix.one_mul,
                Matrix.mul_smul, Matrix.mul_one] at h1
              rw [h1]
              exact K₁.subalg.smul_mem hB1_inv_mem (d₀ + d₁ * d₂)
            obtain ⟨c, hc⟩ := inter_eq_scalars_of_ne h12 hB2_in_K1 hB2_mem
            have hA2_sc : A₂ = (c + d₁) • (1 : Matrix (Fin 2) (Fin 2) F) := by
              have : A₂ = (A₂ - d₁ • 1) + d₁ • 1 := by abel
              rw [this, hc, add_smul]
            exact hA₂_ns (c + d₁) hA2_sc
        -- {1, A₁, A₂, A₁ * A₂} spans M₂(F) since finrank M₂(F) = 4
        let basVec : Fin 4 → Matrix (Fin 2) (Fin 2) F := ![1, A₁, A₂, A₁ * A₂]
        have hbas_li : LinearIndependent F basVec := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_four] at hg
          simp only [basVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
          have ⟨h0, h1, h2, h3⟩ := hli (g 0) (g 1) (g 2) (g 3) (by simpa [add_assoc] using hg)
          intro i; fin_cases i <;> assumption
        have hM2_dim : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
          rw [Module.finrank_matrix]; norm_num
        have hbas_span : Submodule.span F (Set.range basVec) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            rw [finrank_span_eq_card hbas_li, Fintype.card_fin, hM2_dim])
        -- Express A₃' in this basis and subtract its 1-component to get A₃ = u₁ • A₁ + u₂ • A₂ + u₃ • (A₁ * A₂)
        have hA3'_in : A₃' ∈ Submodule.span F (Set.range basVec) := by rw [hbas_span]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hA3'_in
        obtain ⟨u, hu⟩ := hA3'_in
        rw [Fin.sum_univ_four] at hu
        simp only [basVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hu
        let A₃ : Matrix (Fin 2) (Fin 2) F := A₃' - u 0 • (1 : Matrix (Fin 2) (Fin 2) F)
        have hA₃_eq : A₃ = u 1 • A₁ + u 2 • A₂ + u 3 • (A₁ * A₂) := by
          show A₃' - u 0 • 1 = _; rw [← hu]; abel
        have hA₃_mem : A₃ ∈ K₃.subalg :=
          K₃.subalg.sub_mem hA₃'_mem (scalar_mem_quadField K₃ (u 0))
        have hA₃_span : ∀ M ∈ K₃.subalg, ∃ z₀ z₁ : F, M = z₀ • (1 : Matrix (Fin 2) (Fin 2) F) + z₁ • A₃ := by
          intro M hM
          obtain ⟨z₀', z₁, hMz⟩ := hA₃'_span M hM
          refine ⟨z₀' + z₁ * u 0, z₁, ?_⟩
          rw [hMz]
          show z₀' • 1 + z₁ • A₃' = (z₀' + z₁ * u 0) • 1 + z₁ • (A₃' - u 0 • 1)
          simp only [add_smul, smul_sub, smul_smul]; abel
        -- (u 3, u 1 * u 2) ≠ (0, 0) since K₃ ∉ {K₁, K₂}
        have hu_ne : u 3 ≠ 0 ∨ u 1 * u 2 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          rcases mul_eq_zero.mp hboth.2 with hu1 | hu2
          · have hA3_in_K2 : A₃ ∈ K₂.subalg := by
              rw [hA₃_eq, hu1, hboth.1, zero_smul, zero_smul, zero_add, add_zero]
              exact K₂.subalg.smul_mem hA₂_mem (u 2)
            obtain ⟨c, hc⟩ := inter_eq_scalars_of_ne h23 hA3_in_K2 hA₃_mem
            have : A₃' = (c + u 0) • (1 : Matrix (Fin 2) (Fin 2) F) := by
              have h1 : A₃' = A₃ + u 0 • 1 := by show A₃' = (A₃' - u 0 • 1) + u 0 • 1; abel
              rw [h1, hc, add_smul]
            exact hA₃'_ns (c + u 0) this
          · have hA3_in_K1 : A₃ ∈ K₁.subalg := by
              rw [hA₃_eq, hu2, hboth.1, zero_smul, zero_smul, add_zero, add_zero]
              exact K₁.subalg.smul_mem hA₁_mem (u 1)
            obtain ⟨c, hc⟩ := inter_eq_scalars_of_ne h13 hA3_in_K1 hA₃_mem
            have : A₃' = (c + u 0) • (1 : Matrix (Fin 2) (Fin 2) F) := by
              have h1 : A₃' = A₃ + u 0 • 1 := by show A₃' = (A₃' - u 0 • 1) + u 0 • 1; abel
              rw [h1, hc, add_smul]
            exact hA₃'_ns (c + u 0) this
        -- Split 𝒯 into Class 1 (Z is scalar, i.e., z₁ = 0) and Class 2 (Z is non-scalar, z₁ ≠ 0)
        let 𝒯₁ := 𝒯.filter (fun t => ∃ c : F, t.2.2 = c • (1 : Matrix (Fin 2) (Fin 2) F))
        let 𝒯₂ := 𝒯.filter (fun t => ¬∃ c : F, t.2.2 = c • (1 : Matrix (Fin 2) (Fin 2) F))
        have hpart : 𝒯.card = 𝒯₁.card + 𝒯₂.card := (Finset.card_filter_add_card_filter_not _).symm
        -- Coordinate extraction for any triple t ∈ 𝒯
        have hcoords : ∀ t ∈ 𝒯, ∃ x₀ x₁ y₀ y₁ z₀ z₁ : F,
            t.1 = x₀ • (1 : Matrix (Fin 2) (Fin 2) F) + x₁ • A₁ ∧
            t.2.1 = y₀ • (1 : Matrix (Fin 2) (Fin 2) F) + y₁ • A₂ ∧
            t.2.2 = z₀ • (1 : Matrix (Fin 2) (Fin 2) F) + z₁ • A₃ ∧
            x₀ * y₀ = z₀ ∧ x₁ * y₀ = z₁ * u 1 ∧ x₀ * y₁ = z₁ * u 2 ∧ x₁ * y₁ = z₁ * u 3 := by
          intro t ht
          obtain ⟨h1, _, h2, _, h3, _, hmul⟩ := hmem t ht
          obtain ⟨x₀, x₁, hx⟩ := hA₁_span t.1 h1
          obtain ⟨y₀, y₁, hy⟩ := hA₂_span t.2.1 h2
          obtain ⟨z₀, z₁, hz⟩ := hA₃_span t.2.2 h3
          have heq : (x₀ * y₀ - z₀) • (1 : Matrix (Fin 2) (Fin 2) F) +
              (x₁ * y₀ - z₁ * u 1) • A₁ + (x₀ * y₁ - z₁ * u 2) • A₂ +
              (x₁ * y₁ - z₁ * u 3) • (A₁ * A₂) = 0 := by
            have hprod : t.1 * t.2.1 = (x₀ * y₀) • (1 : Matrix (Fin 2) (Fin 2) F) +
                (x₁ * y₀) • A₁ + (x₀ * y₁) • A₂ + (x₁ * y₁) • (A₁ * A₂) := by
              rw [hx, hy, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
              rw [mul_comm y₀ x₀, mul_comm y₁ x₀, mul_comm y₀ x₁, mul_comm y₁ x₁]
              abel
            have hz_exp : t.2.2 = z₀ • (1 : Matrix (Fin 2) (Fin 2) F) +
                (z₁ * u 1) • A₁ + (z₁ * u 2) • A₂ + (z₁ * u 3) • (A₁ * A₂) := by
              rw [hz, hA₃_eq]
              simp only [smul_add, smul_smul]; abel
            have hsub0 : t.1 * t.2.1 - t.2.2 = 0 := sub_eq_zero.mpr hmul
            rw [hprod, hz_exp] at hsub0
            rw [← hsub0]
            simp only [sub_smul]; abel
          obtain ⟨e0, e1, e2, e3⟩ := hli _ _ _ _ heq
          exact ⟨x₀, x₁, y₀, y₁, z₀, z₁, hx, hy, hz,
            sub_eq_zero.mp e0, sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3⟩
        -- Bound Class 1 (Z is scalar => X, Y are also scalar, with X * Y = Z)
        have h𝒯₁_bound : 𝒯₁.card ≤ Fintype.card F - 1 ∧ ((2 : F) ≠ 0 → 𝒯₁.card ≤ Fintype.card F - 2) := by
          have hex : ∀ t ∈ 𝒯₁, ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧
              t.1 = c • (1 : Matrix (Fin 2) (Fin 2) F) ∧
              t.2.1 = d • (1 : Matrix (Fin 2) (Fin 2) F) ∧
              t.2.2 = (c * d) • (1 : Matrix (Fin 2) (Fin 2) F) := by
            intro t ht
            have ht𝒯 : t ∈ 𝒯 := (Finset.mem_filter.mp ht).1
            obtain ⟨z₀, hz⟩ := (Finset.mem_filter.mp ht).2
            obtain ⟨x₀, x₁, y₀, y₁, z₀', z₁, hx, hy, hz', e0, e1, e2, e3⟩ := hcoords t ht𝒯
            -- z₁ = 0 because t.2.2 = z₀ • 1 = z₀' • 1 + z₁ • A₃
            have hz1 : z₁ = 0 := by
              have hdiff : (z₀' - z₀) • (1 : Matrix (Fin 2) (Fin 2) F) +
                  (z₁ * u 1) • A₁ + (z₁ * u 2) • A₂ + (z₁ * u 3) • (A₁ * A₂) = 0 := by
                have h0 : t.2.2 - t.2.2 = 0 := sub_self _
                conv_lhs at h0 => rw [hz']
                conv_rhs at h0 => skip
                have : z₀' • (1 : Matrix (Fin 2) (Fin 2) F) + z₁ • A₃ - z₀ • 1 = 0 := by
                  rw [← hz', hz, sub_self]
                rw [hA₃_eq] at this
                rw [← this]; simp only [sub_smul, smul_add, smul_smul]; abel
              obtain ⟨_, hu1, hu2, hu3⟩ := hli _ _ _ _ hdiff
              rcases hu_ne with h3 | h12'
              · exact (mul_eq_zero.mp hu3).resolve_right h3
              · exact (mul_eq_zero.mp hu1).resolve_right (left_ne_zero_of_mul h12')
            rw [hz1, zero_mul] at e1 e2 e3
            obtain ⟨_, h10, _, h20, _, _, _⟩ := hmem t ht𝒯
            have hx1 : x₁ = 0 := by
              rcases mul_eq_zero.mp e3 with h | h
              · exact h
              · rcases mul_eq_zero.mp e1 with h' | hy0
                · exact h'
                · exfalso; rw [hy0, h, zero_smul, zero_smul, add_zero] at hy; exact h20 hy
            have hy1 : y₁ = 0 := by
              rcases mul_eq_zero.mp e3 with hx1' | h
              · rcases mul_eq_zero.mp e2 with hx0 | h'
                · exfalso; rw [hx0, hx1', zero_smul, zero_smul, add_zero] at hx; exact h10 hx
                · exact h'
              · exact h
            rw [hx1, zero_smul, add_zero] at hx
            rw [hy1, zero_smul, add_zero] at hy
            rw [hz1, zero_smul, add_zero, ← e0] at hz'
            refine ⟨x₀, y₀, ?_, ?_, hx, hy, hz'⟩
            · intro hx0; rw [hx0, zero_smul] at hx; exact h10 hx
            · intro hy0; rw [hy0, zero_smul] at hy; exact h20 hy
          let c : _ → F := fun t => if h : t ∈ 𝒯₁ then (hex t h).choose else 0
          let d : _ → F := fun t => if h : t ∈ 𝒯₁ then (hex t h).choose_spec.choose else 0
          have hc_spec : ∀ t (ht : t ∈ 𝒯₁), c t ≠ 0 ∧ d t ≠ 0 ∧
              t.1 = c t • 1 ∧ t.2.1 = d t • 1 ∧ t.2.2 = (c t * d t) • 1 := by
            intro t ht
            simpa [c, d, ht] using (hex t ht).choose_spec.choose_spec
          apply scalar_triple_slot_bound 𝒯₁ c d (fun t ht => (hc_spec t ht).1)
            (fun t ht => (hc_spec t ht).2.1)
          · intro t₁ ht₁ t₂ ht₂ heq
            apply hx_inj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
            dsimp only; rw [(hc_spec t₁ ht₁).2.2.1, (hc_spec t₂ ht₂).2.2.1, heq]
          · intro t₁ ht₁ t₂ ht₂ heq
            apply hy_inj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
            dsimp only; rw [(hc_spec t₁ ht₁).2.2.2.1, (hc_spec t₂ ht₂).2.2.2.1, heq]
          · intro t₁ ht₁ t₂ ht₂ heq
            dsimp only at heq
            apply hz_inj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
            dsimp only; rw [(hc_spec t₁ ht₁).2.2.2.2, (hc_spec t₂ ht₂).2.2.2.2, heq]
        -- Bound Class 2 (Z is non-scalar => u 3 ≠ 0 and Z, X, Y are all scalar multiples of fixed matrices!)
        have h𝒯₂_bound : 𝒯₂.card ≤ Fintype.card F - 1 ∧ ((2 : F) ≠ 0 → 𝒯₂.card ≤ Fintype.card F - 2) := by
          by_cases hu3 : u 3 = 0
          · -- If u 3 = 0, then Class 2 is empty (since z₁ ≠ 0 and u 1 * u 2 ≠ 0 gives 0 = z₁² * u 1 * u 2)
            have hempty : 𝒯₂ = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro t ht
              have ht𝒯 := (Finset.mem_filter.mp ht).1
              have hnotsc := (Finset.mem_filter.mp ht).2
              obtain ⟨x₀, x₁, y₀, y₁, z₀, z₁, hx, hy, hz, e0, e1, e2, e3⟩ := hcoords t ht𝒯
              have hz1_ne : z₁ ≠ 0 := by
                intro hz1; rw [hz1, zero_smul, add_zero] at hz; exact hnotsc ⟨z₀, hz⟩
              have hseg : z₁ * (z₀ * u 3 - z₁ * (u 1 * u 2)) = 0 := by
                calc z₁ * (z₀ * u 3 - z₁ * (u 1 * u 2))
                    = z₀ * (z₁ * u 3) - (z₁ * u 1) * (z₁ * u 2) := by ring
                  _ = (x₀ * y₀) * (x₁ * y₁) - (x₁ * y₀) * (x₀ * y₁) := by rw [← e0, ← e1, ← e2, ← e3]
                  _ = 0 := by ring
              rw [hu3, mul_zero, zero_sub] at hseg
              have hu12 : u 1 * u 2 ≠ 0 := hu_ne.resolve_left (not_not.mpr hu3)
              have : -(z₁ * z₁ * (u 1 * u 2)) = 0 := by linear_combination hseg
              rw [neg_eq_zero] at this
              exact mul_ne_zero (mul_ne_zero hz1_ne hz1_ne) hu12 this
            rw [hempty, Finset.card_empty]
            exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
          · -- u 3 ≠ 0: fix X₀ := u 2 • 1 + u 3 • A₁, Y₀ := u 1 • 1 + u 3 • A₂, Z₀ := u 1 * u 2 • 1 + u 3 • A₃
            -- Wait: X₀ * Y₀ = u 3 • Z₀! For every t ∈ 𝒯₂, (x₀, x₁) is proportional to (u 2, u 3)
            -- and (y₀, y₁) is proportional to (u 1, u 3)!
            let X₀ : Matrix (Fin 2) (Fin 2) F := u 2 • (1 : Matrix (Fin 2) (Fin 2) F) + u 3 • A₁
            let Y₀ : Matrix (Fin 2) (Fin 2) F := u 1 • (1 : Matrix (Fin 2) (Fin 2) F) + u 3 • A₂
            let Z₀ : Matrix (Fin 2) (Fin 2) F := (u 1 * u 2) • (1 : Matrix (Fin 2) (Fin 2) F) + u 3 • A₃
            have hex : ∀ t ∈ 𝒯₂, ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧
                t.1 = c • X₀ ∧ t.2.1 = d • Y₀ ∧ t.2.2 = (c * d) • Z₀ := by
              intro t ht
              have ht𝒯 := (Finset.mem_filter.mp ht).1
              have hnotsc := (Finset.mem_filter.mp ht).2
              obtain ⟨x₀, x₁, y₀, y₁, z₀, z₁, hx, hy, hz, e0, e1, e2, e3⟩ := hcoords t ht𝒯
              have hz1_ne : z₁ ≠ 0 := by
                intro hz1; rw [hz1, zero_smul, add_zero] at hz; exact hnotsc ⟨z₀, hz⟩
              have hx1_ne : x₁ ≠ 0 := fun h => by
                rw [h, zero_mul] at e3; exact mul_ne_zero hz1_ne hu3 e3.symm
              have hy1_ne : y₁ ≠ 0 := fun h => by
                rw [h, mul_zero] at e3; exact mul_ne_zero hz1_ne hu3 e3.symm
              let c := x₁ / u 3
              let d := y₁ / u 3
              have hc_ne : c ≠ 0 := div_ne_zero hx1_ne hu3
              have hd_ne : d ≠ 0 := div_ne_zero hy1_ne hu3
              have hx0_eq : x₀ = c * u 2 := by
                have h1 : x₀ * y₁ * u 3 = x₁ * y₁ * u 2 := by rw [e2, e3]; ring
                have h2 : (x₀ * u 3 - x₁ * u 2) * y₁ = 0 := by linear_combination h1
                have h3 : x₀ * u 3 = x₁ * u 2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hy1_ne)
                dsimp only [c]; field_simp; exact h3
              have hy0_eq : y₀ = d * u 1 := by
                have h1 : x₁ * y₀ * u 3 = x₁ * y₁ * u 1 := by rw [e1, e3]; ring
                have h2 : x₁ * (y₀ * u 3 - y₁ * u 1) = 0 := by linear_combination h1
                have h3 : y₀ * u 3 = y₁ * u 1 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hx1_ne)
                dsimp only [d]; field_simp; exact h3
              have hz1_eq : z₁ = c * d * u 3 := by
                have h1 : z₁ * u 3 = x₁ * y₁ := e3.symm
                dsimp only [c, d]; field_simp; linear_combination h1
              have hz0_eq : z₀ = c * d * (u 1 * u 2) := by
                rw [← e0, hx0_eq, hy0_eq]; ring
              refine ⟨c, d, hc_ne, hd_ne, ?_, ?_, ?_⟩
              · rw [hx, hx0_eq]
                have hx1_eq : x₁ = c * u 3 := by dsimp only [c]; field_simp
                rw [hx1_eq]; simp only [X₀, smul_add, smul_smul]
              · rw [hy, hy0_eq]
                have hy1_eq : y₁ = d * u 3 := by dsimp only [d]; field_simp
                rw [hy1_eq]; simp only [Y₀, smul_add, smul_smul]
              · rw [hz, hz0_eq, hz1_eq]
                simp only [Z₀, smul_add, smul_smul]
            let c : _ → F := fun t => if h : t ∈ 𝒯₂ then (hex t h).choose else 0
            let d : _ → F := fun t => if h : t ∈ 𝒯₂ then (hex t h).choose_spec.choose else 0
            have hc_spec : ∀ t (ht : t ∈ 𝒯₂), c t ≠ 0 ∧ d t ≠ 0 ∧
                t.1 = c t • X₀ ∧ t.2.1 = d t • Y₀ ∧ t.2.2 = (c t * d t) • Z₀ := by
              intro t ht
              simpa [c, d, ht] using (hex t ht).choose_spec.choose_spec
            apply scalar_triple_slot_bound 𝒯₂ c d (fun t ht => (hc_spec t ht).1)
              (fun t ht => (hc_spec t ht).2.1)
            · intro t₁ ht₁ t₂ ht₂ heq
              apply hx_inj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
              dsimp only; rw [(hc_spec t₁ ht₁).2.2.1, (hc_spec t₂ ht₂).2.2.1, heq]
            · intro t₁ ht₁ t₂ ht₂ heq
              apply hy_inj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
              dsimp only; rw [(hc_spec t₁ ht₁).2.2.2.1, (hc_spec t₂ ht₂).2.2.2.1, heq]
            · intro t₁ ht₁ t₂ ht₂ heq
              dsimp only at heq
              apply hz_inj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1
              dsimp only; rw [(hc_spec t₁ ht₁).2.2.2.2, (hc_spec t₂ ht₂).2.2.2.2, heq]
        exact ⟨by omega, fun h2 => by have := h𝒯₁_bound.2 h2; have := h𝒯₂_bound.2 h2; omega⟩

end QuadraticFieldTriples

/-! ### Part (b) & (c): Desarguesian-Quotient Linearity Collapse & Stabilizer Consequences -/

section LinearityCollapse

variable {F : Type*} [Field F] [Fintype F]

/-- **Theorem 5(b) (`thm:linearity`, Desarguesian-Quotient Linearity Collapse)**:
Given `r ≥ 3`, `m = n - r` remaining blocks represented by invertible `2 × 2` matrices
`A : Fin m → Fin r → Matrix (Fin 2) (Fin 2) F` with distinct pairwise ratios
`X j a b := A j a * (A j b)⁻¹` across `j : Fin m` for every `a ≠ b`, a symmetric regular-quotient
graph `E` on `Fin r` assigning a quadratic field subalgebra `K a b` (with `K a b = K b a`)
containing `X j a b` for all `j` whenever `E a b`, and a spanning edge-sharing sequence of
triangles `T : List (Fin r × Fin r × Fin r)` in `E`, if
`m > 2 * (|F| - 1)` (when `(2 : F) = 0`, i.e., `n ≥ 2q + r - 1`) or
`m > 2 * (|F| - 2)` (when `(2 : F) ≠ 0`, i.e., `n ≥ 2q + r - 3`),
then there exists a **single** quadratic field subalgebra `K` such that
`A j a * (A j b)⁻¹ ∈ K.subalg` for ALL `j : Fin m` and ALL `a, b : Fin r`
(in particular, right-multiplying block `j` by `(A j 0)⁻¹` puts every `2 × 2` block in `K ≅ F_{q^2}`). -/
theorem desarguesian_quotient_linearity_collapse
    {r m : ℕ} (hr : 3 ≤ r)
    (A : Fin m → Fin r → Matrix (Fin 2) (Fin 2) F)
    (hdet : ∀ j a, (A j a).det ≠ 0)
    (hdist : ∀ a b : Fin r, a ≠ b → Function.Injective (fun j : Fin m => A j a * (A j b)⁻¹))
    (E : Fin r → Fin r → Prop)
    (K : Fin r → Fin r → QuadFieldSubalg F)
    (hK_symm : ∀ a b, (K a b).subalg = (K b a).subalg)
    (hK_mem : ∀ a b, E a b → ∀ j : Fin m, A j a * (A j b)⁻¹ ∈ (K a b).subalg)
    (hm : ((2 : F) = 0 → 2 * (Fintype.card F - 1) < m) ∧
          ((2 : F) ≠ 0 → 2 * (Fintype.card F - 2) < m))
    -- Spanning edge-sharing triangle sequence:
    (T : List (Fin r × Fin r × Fin r))
    (hT_ne : T ≠ [])
    (hT_tri : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.1 t.2.2)
    -- Every vertex of Fin r appears in some triangle of T
    (hT_span : ∀ v : Fin r, ∃ t ∈ T, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)
    -- Each triangle T[i] (i ≥ 1) shares an unordered edge with some earlier triangle T[j] (j < i)
    (hT_chain : ∀ (i : ℕ) (hi : i < T.length), 0 < i →
      ∃ (j : ℕ) (hj : j < i) (u v : Fin r), u ≠ v ∧
        (u = (T[i]'hi).1 ∨ u = (T[i]'hi).2.1 ∨ u = (T[i]'hi).2.2) ∧
        (v = (T[i]'hi).1 ∨ v = (T[i]'hi).2.1 ∨ v = (T[i]'hi).2.2) ∧
        (u = (T[j]'(Nat.lt_trans hj hi)).1 ∨ u = (T[j]'(Nat.lt_trans hj hi)).2.1 ∨ u = (T[j]'(Nat.lt_trans hj hi)).2.2) ∧
        (v = (T[j]'(Nat.lt_trans hj hi)).1 ∨ v = (T[j]'(Nat.lt_trans hj hi)).2.1 ∨ v = (T[j]'(Nat.lt_trans hj hi)).2.2)) :
    ∃ K₀ : QuadFieldSubalg F, ∀ (j : Fin m) (a b : Fin r),
      A j a * (A j b)⁻¹ ∈ K₀.subalg := by
  -- Step 1: On every triangle {a, b, c} in E, K a b = K b c = K a c by Theorem 5(a)
  have htri_eq : ∀ a b c : Fin r, a ≠ b → a ≠ c → b ≠ c →
      E a b → E b c → E a c →
      (K a b).subalg = (K b c).subalg ∧ (K b c).subalg = (K a c).subalg := by
    intro a b c hab hac hbc Eab Ebc Eac
    by_contra hnotall
    let f : Fin m → Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F :=
      fun j => (A j a * (A j b)⁻¹, A j b * (A j c)⁻¹, A j a * (A j c)⁻¹)
    have hf_inj : Function.Injective f := fun j₁ j₂ h =>
      hdist a b hab (congr_arg Prod.fst h)
    let 𝒯 := Finset.univ.image f
    have h𝒯_card : 𝒯.card = m := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ t ∈ 𝒯, t.1 ∈ (K a b).subalg ∧ t.1 ≠ 0 ∧
        t.2.1 ∈ (K b c).subalg ∧ t.2.1 ≠ 0 ∧ t.2.2 ∈ (K a c).subalg ∧ t.2.2 ≠ 0 ∧
        t.1 * t.2.1 = t.2.2 := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
      have hne0 : ∀ u v : Fin r, A j u * (A j v)⁻¹ ≠ 0 := by
        intro u v h0
        have hdet0 : (A j u * (A j v)⁻¹).det = 0 := by rw [h0, Matrix.det_zero]
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdet0
        exact mul_ne_zero (hdet j u) (inv_ne_zero (hdet j v)) hdet0
      refine ⟨hK_mem a b Eab j, hne0 a b, hK_mem b c Ebc j, hne0 b c, hK_mem a c Eac j, hne0 a c, ?_⟩
      dsimp only [f]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A j b)⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet j b)), Matrix.one_mul]
    have hx_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.1) ↑𝒯 := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_image.mp ht₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨j₂, _, rfl⟩
      have := hdist a b hab heq
      rw [this]
    have hy_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.2.1) ↑𝒯 := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_image.mp ht₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨j₂, _, rfl⟩
      have := hdist b c hbc heq
      rw [this]
    have hz_inj : Set.InjOn (fun t : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F => t.2.2) ↑𝒯 := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_image.mp ht₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨j₂, _, rfl⟩
      have := hdist a c hac heq
      rw [this]
    have hb := quadratic_field_triple_bound (K a b) (K b c) (K a c) hnotall 𝒯 hmem hx_inj hy_inj hz_inj
    rw [h𝒯_card] at hb
    by_cases h2 : (2 : F) = 0
    · have := hm.1 h2; omega
    · have := hm.2 h2; have := hb.2 h2; omega
  -- Helper: on any triangle t ∈ T, all 6 directed edges have the same subalgebra as (t.1, t.2.1)
  have htri_all : ∀ t ∈ T, ∀ u v : Fin r, u ≠ v →
      (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) → (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) →
      (K u v).subalg = (K t.1 t.2.1).subalg ∧ ∀ j : Fin m, A j u * (A j v)⁻¹ ∈ (K t.1 t.2.1).subalg := by
    intro t ht u v huv hu hv
    obtain ⟨h12, h13, h23, E12, E23, E13⟩ := hT_tri t ht
    obtain ⟨heq1, heq2⟩ := htri_eq t.1 t.2.1 t.2.2 h12 h13 h23 E12 E23 E13
    have hK_eq : (K u v).subalg = (K t.1 t.2.1).subalg := by
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact (heq1.trans heq2).symm
      · exact hK_symm _ _
      · exact absurd rfl huv
      · exact heq1.symm
      · exact (hK_symm _ _).trans (heq1.trans heq2).symm
      · exact (hK_symm _ _).trans heq1.symm
      · exact absurd rfl huv
    refine ⟨hK_eq, fun j => ?_⟩
    have hmem_inv : ∀ x y : Fin r, E x y → A j y * (A j x)⁻¹ ∈ (K x y).subalg := by
      intro x y Exy
      have hxy := hK_mem x y Exy j
      have hne0 : A j x * (A j y)⁻¹ ≠ 0 := by
        intro h0
        have hdet0 : (A j x * (A j y)⁻¹).det = 0 := by rw [h0, Matrix.det_zero]
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdet0
        exact mul_ne_zero (hdet j x) (inv_ne_zero (hdet j y)) hdet0
      have hinv := inv_mem_quadField (K x y) hxy hne0
      have heq_inv : (A j x * (A j y)⁻¹)⁻¹ = A j y * (A j x)⁻¹ := by
        have hunit : IsUnit (A j x * (A j y)⁻¹).det :=
          isUnit_iff_ne_zero.mpr (by
            rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
            exact mul_ne_zero (hdet j x) (inv_ne_zero (hdet j y)))
        have hmul1 : (A j x * (A j y)⁻¹) * (A j y * (A j x)⁻¹) = 1 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A j y)⁻¹,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet j y)), Matrix.one_mul,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet j x))]
        calc (A j x * (A j y)⁻¹)⁻¹ = (A j x * (A j y)⁻¹)⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (A j x * (A j y)⁻¹)⁻¹ * ((A j x * (A j y)⁻¹) * (A j y * (A j x)⁻¹)) := by rw [hmul1]
          _ = ((A j x * (A j y)⁻¹)⁻¹ * (A j x * (A j y)⁻¹)) * (A j y * (A j x)⁻¹) := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * (A j y * (A j x)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hunit]
          _ = A j y * (A j x)⁻¹ := Matrix.one_mul _
      rw [← heq_inv]; exact hinv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hK_mem _ _ E12 j
    · rw [heq1, heq2]; exact hK_mem _ _ E13 j
    · exact hmem_inv _ _ E12
    · exact absurd rfl huv
    · rw [heq1]; exact hK_mem _ _ E23 j
    · rw [heq1, heq2]; exact hmem_inv _ _ E13
    · rw [heq1]; exact hmem_inv _ _ E23
    · exact absurd rfl huv
  -- Step 2: By strong induction on triangle index i < T.length, every triangle shares K₀ = K (T[0].1) (T[0].2.1)
  have hT_pos : 0 < T.length := List.length_pos_iff.mpr hT_ne
  let K₀ : QuadFieldSubalg F := K (T[0]'hT_pos).1 (T[0]'hT_pos).2.1
  have hall_K₀ : ∀ (i : ℕ) (hi : i < T.length),
      (K (T[i]'hi).1 (T[i]'hi).2.1).subalg = K₀.subalg := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · obtain ⟨j, hj, u, v, huv, hui, hvi, huj, hvj⟩ := hT_chain i hi (Nat.pos_of_ne_zero hi0)
        have hti := (htri_all (T[i]'hi) (List.getElem_mem hi) u v huv hui hvi).1
        have htj := (htri_all (T[j]'(Nat.lt_trans hj hi)) (List.getElem_mem (Nat.lt_trans hj hi)) u v huv huj hvj).1
        rw [← hti, htj, ih j hj (Nat.lt_trans hj hi)]
  -- Step 3: Connectivity along the triangle chain shows A j a * (A j b)⁻¹ ∈ K₀.subalg for ALL a, b : Fin r
  -- Show by induction on i < T.length that for every vertex v in T[0..i], A j (T[0].1) * (A j v)⁻¹ ∈ K₀.subalg
  let root : Fin r := (T[0]'hT_pos).1
  have hreach : ∀ (i : ℕ) (hi : i < T.length) (v : Fin r),
      (v = (T[i]'hi).1 ∨ v = (T[i]'hi).2.1 ∨ v = (T[i]'hi).2.2) →
      ∀ j : Fin m, A j root * (A j v)⁻¹ ∈ K₀.subalg := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi v hv j
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hvr : root = v
        · rw [hvr, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet j v))]
          exact K₀.subalg.one_mem
        · exact (htri_all (T[0]'hT_pos) (List.getElem_mem hT_pos) root v hvr (Or.inl rfl) hv).2 j
      · obtain ⟨k, hk, u, w, huw, hui, hwi, huk, hwk⟩ := hT_chain i hi (Nat.pos_of_ne_zero hi0)
        have hru : A j root * (A j u)⁻¹ ∈ K₀.subalg := ih k hk (Nat.lt_trans hk hi) u huk j
        by_cases huv : u = v
        · rw [← huv]; exact hru
        · have huv_mem : A j u * (A j v)⁻¹ ∈ K₀.subalg := by
            rw [← hall_K₀ i hi]
            exact (htri_all (T[i]'hi) (List.getElem_mem hi) u v huv hui hv).2 j
          have hmul : (A j root * (A j u)⁻¹) * (A j u * (A j v)⁻¹) = A j root * (A j v)⁻¹ := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A j u)⁻¹,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet j u)), Matrix.one_mul]
          rw [← hmul]
          exact K₀.subalg.mul_mem hru huv_mem
  refine ⟨K₀, fun j a b => ?_⟩
  obtain ⟨ta, hta_mem, hva⟩ := hT_span a
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hta_mem
  obtain ⟨tb, htb_mem, hvb⟩ := hT_span b
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem htb_mem
  have hra : A j root * (A j a)⁻¹ ∈ K₀.subalg := hreach ia hia a hva j
  have hrb : A j root * (A j b)⁻¹ ∈ K₀.subalg := hreach ib hib b hvb j
  have hra_ne : A j root * (A j a)⁻¹ ≠ 0 := by
    intro h0
    have hdet0 : (A j root * (A j a)⁻¹).det = 0 := by rw [h0, Matrix.det_zero]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdet0
    exact mul_ne_zero (hdet j root) (inv_ne_zero (hdet j a)) hdet0
  have hra_inv : (A j root * (A j a)⁻¹)⁻¹ ∈ K₀.subalg := inv_mem_quadField K₀ hra hra_ne
  have heq : (A j root * (A j a)⁻¹)⁻¹ * (A j root * (A j b)⁻¹) = A j a * (A j b)⁻¹ := by
    have hunit : IsUnit (A j root * (A j a)⁻¹).det :=
      isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact mul_ne_zero (hdet j root) (inv_ne_zero (hdet j a)))
    have h1 : (A j root * (A j a)⁻¹) * (A j a * (A j b)⁻¹) = A j root * (A j b)⁻¹ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A j a)⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet j a)), Matrix.one_mul]
    calc (A j root * (A j a)⁻¹)⁻¹ * (A j root * (A j b)⁻¹)
        = (A j root * (A j a)⁻¹)⁻¹ * ((A j root * (A j a)⁻¹) * (A j a * (A j b)⁻¹)) := by rw [h1]
      _ = ((A j root * (A j a)⁻¹)⁻¹ * (A j root * (A j a)⁻¹)) * (A j a * (A j b)⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (A j a * (A j b)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = A j a * (A j b)⁻¹ := Matrix.one_mul _
  rw [← heq]
  exact K₀.subalg.mul_mem hra_inv hrb

/-- **Theorem 5(c) (`thm:linearity`, Threshold Arithmetic for `q = 3, d = 5` and `d ∈ {5, 6}`)**:
Verifies the exact length-threshold inequalities for `n = q^2 + 2`:
- At `q = 3, r = 4, n = 11`: `n - r = 7 > 2 * (3 - 2) = 2`.
- At `d = 5` (`r = 4`, odd `q ≥ 3`): `q^2 + 2 - 4 > 2 * (q - 2)`.
- At `d = 6` (`r = 5`, even `q ≥ 4`): `q^2 + 2 - 5 > 2 * (q - 1)`.
- At `d = 6` (`r = 5`, odd `q ≥ 5`): `q^2 + 2 - 5 > 2 * (q - 2)`. -/
theorem linearity_collapse_thresholds :
    (∀ q : ℕ, 3 ≤ q → 2 * (q - 2) < q ^ 2 + 2 - 4) ∧
    (∀ q : ℕ, 4 ≤ q → 2 * (q - 1) < q ^ 2 + 2 - 5) ∧
    (∀ q : ℕ, 5 ≤ q → 2 * (q - 2) < q ^ 2 + 2 - 5) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have h4 : 4 ≤ q ^ 2 + 2 := by nlinarith
    have h2 : 2 ≤ q := by omega
    zify [h4, h2]; nlinarith
  · have h5 : 5 ≤ q ^ 2 + 2 := by nlinarith
    have h1 : 1 ≤ q := by omega
    zify [h5, h1]; nlinarith
  · have h5 : 5 ≤ q ^ 2 + 2 := by nlinarith
    have h2 : 2 ≤ q := by omega
    zify [h5, h2]; nlinarith

end LinearityCollapse

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
