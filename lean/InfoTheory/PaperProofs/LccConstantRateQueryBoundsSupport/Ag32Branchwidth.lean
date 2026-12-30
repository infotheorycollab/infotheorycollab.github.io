import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32PhaseTransition
import Mathlib.Tactic

/-!
# Matroid Branchwidth, Binary Linear Full `2`-Sum Substitution, Series Connection, and `G₂₄`

Provides the exact algebraic and matroid-theoretic constructions for Theorem 5 (`thm:ag32`):
1. Polymorphic matroid rank `matroidRank`, connectivity `matroidConn`, full binary decomposition
   trees `BinTree`, and `HasBranchwidthLe`, plus the general tripartition upper bound
   `bw(M) ≤ min(⌈|E|/3⌉, r(M), |E| - r(M)) + 1`.
2. Exact branchwidth `bw(AG(3,2)) = 3` (`ag32_branchwidth_le_three` and
   `ag32_not_branchwidth_le_two`).
3. Quotient-free binary linear full `2`-sum substitution `fullSubstCols` (`M₁ ∘ M₂`) and
   `r`-fold series connection `seriesCols`, with exact recovery/blocker characterizations and
   branchwidth preservation (`fullSubst_branchwidth_le`, `series_branchwidth_le`).
4. Explicit `[24, 12, 8]` extended binary Golay code `g24Cols` (`[I₁₂ | B]`): self-duality,
   minimum distance `8` (hence punctured `d₀ = d₀^⊥ = 7`), and `bw(G₂₄) ≤ 9`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

lemma zmod2_add_self_mod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, (by decide : (2 : ZMod 2) = 0), zero_smul]

lemma finrank_submodule_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁] [Module.Finite (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] [Module.Finite (ZMod 2) V₂]
    (U₁ : Submodule (ZMod 2) V₁) (U₂ : Submodule (ZMod 2) V₂) :
    Module.finrank (ZMod 2) (U₁.prod U₂) = Module.finrank (ZMod 2) U₁ + Module.finrank (ZMod 2) U₂ := by
  let e : ↥(U₁.prod U₂) ≃ₗ[ZMod 2] (↥U₁ × ↥U₂) :=
    { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ => (⟨x, hx⟩, ⟨y, hy⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), hx, hy⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

lemma finrank_if_submodule {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (P : Prop) [inst : Decidable P] (A B : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) ↥(if P then A else B) = if P then Module.finrank (ZMod 2) A else Module.finrank (ZMod 2) B := by
  cases inst <;> rfl

lemma finrank_submodule_map_of_injective {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] (f : V₁ →ₗ[ZMod 2] V₂) (hf : Function.Injective f)
    (U : Submodule (ZMod 2) V₁) :
    Module.finrank (ZMod 2) (U.map f) = Module.finrank (ZMod 2) U := by
  have hinj : Function.Injective (f.domRestrict U) := fun _ _ h => Subtype.ext (hf h)
  have hrange : LinearMap.range (f.domRestrict U) = U.map f := by ext v; simp [Submodule.mem_map]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

/-! ### 1. Matroid Rank, Connectivity, and Branchwidth -/

/-- Matroid rank of a subset `A` of columns `cols : E → V` over `ZMod 2`. -/
noncomputable def matroidRank {E V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (cols : E → V) (A : Finset E) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (cols '' (A : Set E)))

/-- Matroid connectivity `λ_M(A) = r(A) + r(E \ A) - r(E)`. -/
noncomputable def matroidConn {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V]
    (cols : E → V) (A : Finset E) : ℕ :=
  matroidRank cols A + matroidRank cols (Finset.univ \ A) - matroidRank cols Finset.univ

lemma matroidRank_mono {E V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (cols : E → V) {A B : Finset E} (h : A ⊆ B) :
    matroidRank cols A ≤ matroidRank cols B :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h)))

lemma matroidRank_le_card {E V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] (cols : E → V) (A : Finset E) :
    matroidRank cols A ≤ A.card := by
  unfold matroidRank
  have himg : cols '' (A : Set E) = ((A.image cols : Finset V) : Set V) := by
    ext v; simp
  rw [himg]
  calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ((A.image cols : Finset V) : Set V))
      ≤ (A.image cols).card := by
        simpa using finrank_span_le_card ((A.image cols : Finset V) : Set V)
    _ ≤ A.card := Finset.card_image_le

lemma matroidRank_le_univ {E V : Type*} [Fintype E] [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (cols : E → V) (A : Finset E) :
    matroidRank cols A ≤ matroidRank cols Finset.univ :=
  matroidRank_mono cols (Finset.subset_univ A)

lemma matroidConn_compl {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (cols : E → V) (A : Finset E) :
    matroidConn cols (Finset.univ \ A) = matroidConn cols A := by
  unfold matroidConn
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A), add_comm]

lemma matroidConn_le_card {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] [DecidableEq V]
    (cols : E → V) (A : Finset E) :
    matroidConn cols A ≤ A.card := by
  unfold matroidConn
  have h1 := matroidRank_le_card cols A
  have h2 := matroidRank_le_univ cols (Finset.univ \ A)
  omega

lemma matroidConn_le_rank {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (cols : E → V) (A : Finset E) :
    matroidConn cols A ≤ matroidRank cols Finset.univ := by
  unfold matroidConn
  have h1 := matroidRank_le_univ cols A
  have h2 := matroidRank_le_univ cols (Finset.univ \ A)
  omega

lemma matroidConn_le_corank {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    (cols : E → V) (A : Finset E) :
    matroidConn cols A ≤ Fintype.card E - matroidRank cols Finset.univ := by
  unfold matroidConn
  have h1 := matroidRank_le_card cols A
  have h2 := matroidRank_le_card cols (Finset.univ \ A)
  have h3 : (Finset.univ \ A).card + A.card = Fintype.card E := by
    simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  omega

/-- Full binary tree with leaves in `E`, representing a rooted subcubic branch decomposition
(rooting an unrooted subcubic tree at any internal edge yields `BinTree.node L R`). -/
inductive BinTree (E : Type*) where
  | leaf (e : E) : BinTree E
  | node (l r : BinTree E) : BinTree E

/-- Set of leaves in a `BinTree`. -/
def BinTree.leaves {E : Type*} [DecidableEq E] : BinTree E → Finset E
  | .leaf e => {e}
  | .node l r => l.leaves ∪ r.leaves

/-- Internal disjointness of leaf sets at every node. -/
def BinTree.DisjointLeaves {E : Type*} [DecidableEq E] : BinTree E → Prop
  | .leaf _ => True
  | .node l r => Disjoint l.leaves r.leaves ∧ l.DisjointLeaves ∧ r.DisjointLeaves

/-- A `BinTree E` is a valid branch decomposition of `E` iff its leaves partition `Finset.univ`. -/
def BinTree.IsDecomp {E : Type*} [Fintype E] [DecidableEq E] (T : BinTree E) : Prop :=
  T.leaves = Finset.univ ∧ T.DisjointLeaves

/-- All edge-induced leaf cuts of a `BinTree`. -/
def BinTree.cuts {E : Type*} [DecidableEq E] : BinTree E → Finset (Finset E)
  | .leaf e => {{e}}
  | .node l r => insert l.leaves (insert r.leaves (l.cuts ∪ r.cuts))

/-- A column system `cols : E → V` has branchwidth at most `w` iff there exists a branch
decomposition tree `T` whose every edge cut `A ∈ T.cuts` satisfies `λ(A) + 1 ≤ w`. -/
def HasBranchwidthLe {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (cols : E → V) (w : ℕ) : Prop :=
  ∃ T : BinTree E, T.IsDecomp ∧ ∀ A ∈ T.cuts, matroidConn cols A + 1 ≤ w

lemma BinTree.leaves_nonempty {E : Type*} [DecidableEq E] (T : BinTree E) : T.leaves.Nonempty := by
  induction T with
  | leaf e => exact ⟨e, Finset.mem_singleton_self e⟩
  | node l _ ihl _ => exact ihl.mono Finset.subset_union_left

lemma BinTree.cut_subset_leaves {E : Type*} [DecidableEq E] (T : BinTree E) :
    ∀ A ∈ T.cuts, A ⊆ T.leaves := by
  induction T with
  | leaf e =>
    intro A hA; simp only [BinTree.cuts, Finset.mem_singleton] at hA; subst hA; exact Finset.Subset.refl _
  | node l r ihl ihr =>
    intro A hA
    simp only [BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hA
    rcases hA with rfl | rfl | hAl | hAr
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · exact (ihl A hAl).trans Finset.subset_union_left
    · exact (ihr A hAr).trans Finset.subset_union_right

/-- Build a caterpillar `BinTree` on any nonempty `Finset E`. -/
lemma exists_caterpillar {E : Type*} [DecidableEq E] (S : Finset E) (hS : S.Nonempty) :
    ∃ T : BinTree E, T.leaves = S ∧ T.DisjointLeaves := by
  induction hcard : S.card generalizing S with
  | zero => exact absurd hcard (Finset.card_pos.mpr hS).ne'
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
      exact ⟨.leaf e, by simp [BinTree.leaves, he], trivial⟩
    · obtain ⟨e, he⟩ := hS
      have hsub_card : (S.erase e).card = k := by
        rw [Finset.card_erase_of_mem he, hcard]; omega
      have hsub_ne : (S.erase e).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨T', hT'l, hT'd⟩ := ih (S.erase e) hsub_ne hsub_card
      refine ⟨.node (.leaf e) T', ?_, ?_⟩
      · simp only [BinTree.leaves, hT'l, Finset.singleton_union, Finset.insert_erase he]
      · refine ⟨?_, trivial, hT'd⟩
        rw [BinTree.leaves, hT'l]
        exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e S)

/-- **General tripartition branchwidth upper bound:**
For any binary linear column system on `N ≥ 1` elements,
`bw(cols) ≤ min(⌈N / 3⌉, r(E), N - r(E)) + 1`. -/
theorem hasBranchwidthLe_tripartition {N : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] [DecidableEq V]
    (hN : 1 ≤ N) (cols : Fin N → V) :
    HasBranchwidthLe cols
      (min (min ((N + 2) / 3) (matroidRank cols Finset.univ)) (N - matroidRank cols Finset.univ) + 1) := by
  have hcut_bound : ∀ A : Finset (Fin N),
      min A.card (Finset.univ \ A).card ≤ (N + 2) / 3 →
      matroidConn cols A + 1 ≤
        min (min ((N + 2) / 3) (matroidRank cols Finset.univ)) (N - matroidRank cols Finset.univ) + 1 := by
    intro A hA
    have h1 : matroidConn cols A ≤ (N + 2) / 3 := by
      rcases le_total A.card (Finset.univ \ A).card with hle | hle
      · rw [min_eq_left hle] at hA; exact le_trans (matroidConn_le_card cols A) hA
      · rw [min_eq_right hle] at hA
        rw [← matroidConn_compl cols A]; exact le_trans (matroidConn_le_card cols _) hA
    have h2 : matroidConn cols A ≤ matroidRank cols Finset.univ := matroidConn_le_rank cols A
    have h3 : matroidConn cols A ≤ N - matroidRank cols Finset.univ := by
      simpa [Fintype.card_fin] using matroidConn_le_corank cols A
    omega
  by_cases hN3 : N ≤ 2
  · obtain ⟨T, hTl, hTd⟩ := exists_caterpillar (Finset.univ : Finset (Fin N))
      (Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega))
    refine ⟨T, ⟨hTl, hTd⟩, fun A hA => hcut_bound A ?_⟩
    have htot : (Finset.univ \ A).card + A.card = N := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    omega
  · -- N ≥ 3: partition Fin N into three nonempty sets of size ≤ (N + 2) / 3 using s1 = N/3, s2 = 2*N/3
    let s1 := N / 3
    let s2 := (2 * N) / 3
    let s := (N + 2) / 3
    let A1 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < s1)
    let A2 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => s1 ≤ i.1 ∧ i.1 < s2)
    let A3 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => s2 ≤ i.1)
    have hA1_ne : A1.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [s1]; omega⟩⟩
    have hA2_ne : A2.Nonempty := ⟨⟨s1, by dsimp [s1]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [s1, s2]; omega⟩⟩
    have hA3_ne : A3.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [s2]; omega⟩⟩
    have hA1_card : A1.card ≤ s := by
      have : A1.card ≤ (Finset.range s).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin N => i.1)
          (fun i hi => by have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by dsimp [s1, s] at *; omega))
          (fun a _ b _ h => Fin.ext h)
      simpa using this
    have hA2_card : A2.card ≤ s := by
      have : A2.card ≤ (Finset.range s).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin N => i.1 - s1)
          (fun i hi => by have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by dsimp [s1, s2, s] at *; omega))
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            dsimp [s1, s2] at *; exact Fin.ext (by omega))
      simpa using this
    have hA3_card : A3.card ≤ s := by
      have : A3.card ≤ (Finset.range s).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin N => i.1 - s2)
          (fun i hi => by have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by dsimp [s2, s] at *; omega))
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            dsimp [s2] at *; exact Fin.ext (by omega))
      simpa using this
    obtain ⟨T1, hT1l, hT1d⟩ := exists_caterpillar A1 hA1_ne
    obtain ⟨T2, hT2l, hT2d⟩ := exists_caterpillar A2 hA2_ne
    obtain ⟨T3, hT3l, hT3d⟩ := exists_caterpillar A3 hA3_ne
    let T : BinTree (Fin N) := .node T1 (.node T2 T3)
    have hdisj23 : Disjoint A2 A3 := Finset.disjoint_left.mpr fun i h2 h3 => by
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
    have hdisj123 : Disjoint A1 (A2 ∪ A3) := Finset.disjoint_left.mpr fun i h1 h23 => by
      have := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h23 with h2 | h3
      · have := (Finset.mem_filter.mp h2).2; omega
      · have := (Finset.mem_filter.mp h3).2; omega
    have hunion : A1 ∪ (A2 ∪ A3) = Finset.univ := by
      ext i; simp only [A1, A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    refine ⟨T, ⟨by simp [T, BinTree.leaves, hT1l, hT2l, hT3l, hunion],
      ⟨by simp [BinTree.leaves, hT1l, hT2l, hT3l, hdisj123], hT1d,
       ⟨by simp [BinTree.leaves, hT2l, hT3l, hdisj23], hT2d, hT3d⟩⟩⟩, ?_⟩
    intro A hA
    simp only [T, BinTree.cuts, Finset.mem_insert, Finset.mem_union, BinTree.leaves, hT1l, hT2l, hT3l] at hA
    apply hcut_bound A
    rcases hA with rfl | rfl | h1 | h2
    · exact le_trans (min_le_left _ _) hA1_card
    · have hcompl : Finset.univ \ (A2 ∪ A3) = A1 := by
        ext i; simp only [A1, A2, A3, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_filter]; omega
      rw [hcompl]; exact le_trans (min_le_right _ _) hA1_card
    · have hsub := T1.cut_subset_leaves A h1; rw [hT1l] at hsub
      exact le_trans (min_le_left _ _) (le_trans (Finset.card_le_card hsub) hA1_card)
    · rcases h2 with rfl | rfl | h2' | h3'
      · exact le_trans (min_le_left _ _) hA2_card
      · exact le_trans (min_le_left _ _) hA3_card
      · have hsub := T2.cut_subset_leaves A h2'; rw [hT2l] at hsub
        exact le_trans (min_le_left _ _) (le_trans (Finset.card_le_card hsub) hA2_card)
      · have hsub := T3.cut_subset_leaves A h3'; rw [hT3l] at hsub
        exact le_trans (min_le_left _ _) (le_trans (Finset.card_le_card hsub) hA3_card)

/-! ### 2. Exact Branchwidth `bw(AG(3,2)) = 3` -/

/-- All 8 columns of `AG(3,2)` in `𝔽₂⁴` (`0..6` = `ag32Cols`, `7` = `ag32Target`). -/
def ag32FullCols : Fin 8 → (Fin 4 → ZMod 2)
  | ⟨0, _⟩ => ![0, 0, 0, 1]
  | ⟨1, _⟩ => ![0, 0, 1, 1]
  | ⟨2, _⟩ => ![0, 1, 0, 1]
  | ⟨3, _⟩ => ![0, 1, 1, 1]
  | ⟨4, _⟩ => ![1, 0, 0, 1]
  | ⟨5, _⟩ => ![1, 0, 1, 1]
  | ⟨6, _⟩ => ![1, 1, 0, 1]
  | ⟨7, _⟩ => ![1, 1, 1, 1]

lemma ag32FullCols_rank_univ : matroidRank ag32FullCols Finset.univ = 4 := by
  unfold matroidRank
  have htop : Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have h0 : (![0, 0, 0, 1] : Fin 4 → ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) :=
      Submodule.subset_span ⟨0, Finset.mem_univ _, rfl⟩
    have h1 : (![0, 0, 1, 1] : Fin 4 → ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) :=
      Submodule.subset_span ⟨1, Finset.mem_univ _, rfl⟩
    have h2 : (![0, 1, 0, 1] : Fin 4 → ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) :=
      Submodule.subset_span ⟨2, Finset.mem_univ _, rfl⟩
    have h4 : (![1, 0, 0, 1] : Fin 4 → ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) :=
      Submodule.subset_span ⟨4, Finset.mem_univ _, rfl⟩
    have he3 : Pi.single (3 : Fin 4) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) := by
      convert h0 using 1; ext i; fin_cases i <;> decide
    have he2 : Pi.single (2 : Fin 4) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) := by
      convert Submodule.add_mem _ h1 h0 using 1; ext i; fin_cases i <;> decide
    have he1 : Pi.single (1 : Fin 4) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) := by
      convert Submodule.add_mem _ h2 h0 using 1; ext i; fin_cases i <;> decide
    have he0 : Pi.single (0 : Fin 4) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (ag32FullCols '' ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))) := by
      convert Submodule.add_mem _ h4 h0 using 1; ext i; fin_cases i <;> decide
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
      ext i; fin_cases i <;> simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)) (Submodule.smul_mem _ _ he2))
      (Submodule.smul_mem _ _ he3)
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- **Theorem 5 (Branchwidth upper bound):** `bw(AG(3,2)) ≤ 3`. -/
theorem ag32_branchwidth_le_three : HasBranchwidthLe ag32FullCols 3 := by
  let T : BinTree (Fin 8) :=
    .node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))
          (.node (.node (.leaf 4) (.leaf 5)) (.node (.leaf 6) (.leaf 7)))
  have hdec : T.IsDecomp := by
    refine ⟨by decide, ?_⟩
    simp [T, BinTree.DisjointLeaves, BinTree.leaves]
  refine ⟨T, hdec, ?_⟩
  have hplane0 : matroidRank ag32FullCols ({0, 1, 2, 3} : Finset (Fin 8)) ≤ 3 := by
    unfold matroidRank
    have hle : Submodule.span (ZMod 2) (ag32FullCols '' (({0, 1, 2, 3} : Finset (Fin 8)) : Set (Fin 8))) ≤
        Submodule.span (ZMod 2) ({ag32FullCols 0, ag32FullCols 1, ag32FullCols 2} : Set (Fin 4 → ZMod 2)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · have h3 : ag32FullCols 3 = ag32FullCols 0 + ag32FullCols 1 + ag32FullCols 2 := by decide
        rw [h3]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
    calc Module.finrank (ZMod 2) _
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({ag32FullCols 0, ag32FullCols 1, ag32FullCols 2} : Set _)) :=
          Submodule.finrank_mono hle
      _ ≤ ({ag32FullCols 0, ag32FullCols 1, ag32FullCols 2} : Finset (Fin 4 → ZMod 2)).card := by
          simpa using finrank_span_le_card ({ag32FullCols 0, ag32FullCols 1, ag32FullCols 2} : Set _)
      _ ≤ 3 := by decide
  have hplane1 : matroidRank ag32FullCols ({4, 5, 6, 7} : Finset (Fin 8)) ≤ 3 := by
    unfold matroidRank
    have hle : Submodule.span (ZMod 2) (ag32FullCols '' (({4, 5, 6, 7} : Finset (Fin 8)) : Set (Fin 8))) ≤
        Submodule.span (ZMod 2) ({ag32FullCols 4, ag32FullCols 5, ag32FullCols 6} : Set (Fin 4 → ZMod 2)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · have h7 : ag32FullCols 7 = ag32FullCols 4 + ag32FullCols 5 + ag32FullCols 6 := by decide
        rw [h7]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
    calc Module.finrank (ZMod 2) _
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({ag32FullCols 4, ag32FullCols 5, ag32FullCols 6} : Set _)) :=
          Submodule.finrank_mono hle
      _ ≤ ({ag32FullCols 4, ag32FullCols 5, ag32FullCols 6} : Finset (Fin 4 → ZMod 2)).card := by
          simpa using finrank_span_le_card ({ag32FullCols 4, ag32FullCols 5, ag32FullCols 6} : Set _)
      _ ≤ 3 := by decide
  intro A hA
  by_cases hcard2 : A.card ≤ 2
  · have := matroidConn_le_card ag32FullCols A; omega
  · have hA4 : A = {0, 1, 2, 3} ∨ A = {4, 5, 6, 7} := by
      simp only [T, BinTree.cuts, BinTree.leaves, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, or_assoc] at hA
      repeat (rcases hA with rfl | hA; · first | exact Or.inl (by decide) | exact Or.inr (by decide) | exact absurd (by decide) hcard2)
    rcases hA4 with rfl | rfl
    · have hc : (Finset.univ \ ({0, 1, 2, 3} : Finset (Fin 8))) = {4, 5, 6, 7} := by decide
      unfold matroidConn; rw [hc, ag32FullCols_rank_univ]; omega
    · have hc : (Finset.univ \ ({4, 5, 6, 7} : Finset (Fin 8))) = {0, 1, 2, 3} := by decide
      unfold matroidConn; rw [hc, ag32FullCols_rank_univ]; omega

/-- Every branch decomposition of a set of size `≥ 4` has a cut `A` with `2 ≤ |A| ≤ |E| - 2`. -/
lemma BinTree.exists_balanced_cut {E : Type*} [Fintype E] [DecidableEq E]
    (T : BinTree E) (hdec : T.IsDecomp) (hcard : 4 ≤ Fintype.card E) :
    ∃ A ∈ T.cuts, 2 ≤ A.card ∧ A.card ≤ Fintype.card E - 2 := by
  -- Helper: any subtree with size ≥ 4 has a cut in `T'.cuts` with `2 ≤ |A| ≤ T'.leaves.card - 2`
  -- Wait: walk down to the larger child while `size > |E| / 2`: first child with `size ≤ |E| / 2`
  -- has parent `size > |E| / 2`, so the larger child of parent has `size ≥ (|E|/2 + 1) / 2 ≥ 2`!
  suffices h : ∀ (S : BinTree E), S.DisjointLeaves → Fintype.card E / 2 < S.leaves.card →
      ∃ A ∈ S.cuts, 2 ≤ A.card ∧ A.card ≤ Fintype.card E / 2 by
    obtain ⟨A, hA, h2, hhi⟩ := h T hdec.2 (by rw [hdec.1, Finset.card_univ]; omega)
    exact ⟨A, hA, h2, by omega⟩
  intro S
  induction S with
  | leaf e =>
    intro _ hgt; simp only [BinTree.leaves, Finset.card_singleton] at hgt; omega
  | node l r ihl ihr =>
    intro ⟨hdisj, hdl, hdr⟩ hgt
    have hsum : l.leaves.card + r.leaves.card = (l.leaves ∪ r.leaves).card :=
      (Finset.card_union_of_disjoint hdisj).symm
    change Fintype.card E / 2 < (l.leaves ∪ r.leaves).card at hgt
    by_cases hl : Fintype.card E / 2 < l.leaves.card
    · obtain ⟨A, hA, h2, hhi⟩ := ihl hdl hl
      exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hA)), h2, hhi⟩
    · by_cases hr : Fintype.card E / 2 < r.leaves.card
      · obtain ⟨A, hA, h2, hhi⟩ := ihr hdr hr
        exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)), h2, hhi⟩
      · by_cases hl2 : 2 ≤ l.leaves.card
        · exact ⟨l.leaves, Finset.mem_insert_self _ _, hl2, by omega⟩
        · exact ⟨r.leaves, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by omega, by omega⟩

/-- Every subset `A ⊆ Fin 8` with `2 ≤ |A| ≤ 6` has `matroidConn ag32FullCols A ≥ 2`. -/
lemma ag32FullCols_conn_ge_two (A : Finset (Fin 8)) (hlo : 2 ≤ A.card) (hhi : A.card ≤ 6) :
    2 ≤ matroidConn ag32FullCols A := by
  -- Every 2 distinct columns of AG(3,2) are linearly independent, every 3 distinct columns are
  -- linearly independent, and every ≥ 5 columns span 𝔽₂⁴ (since any hyperplane in AG(3,2) has ≤ 4 points).
  have hlin2 : ∀ i j : Fin 8, i ≠ j → 2 ≤ matroidRank ag32FullCols {i, j} := by
    intro i j hij
    have hli : LinearIndependent (ZMod 2) (fun b : Fin 2 => if b = 0 then ag32FullCols i else ag32FullCols j) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c 0 • ag32FullCols i + c 1 • ag32FullCols j = 0 := by simpa [Fin.sum_univ_two] using hc
      have hne : ag32FullCols i ≠ ag32FullCols j := by revert hij; fin_cases i <;> fin_cases j <;> decide
      have hi0 : ag32FullCols i ≠ 0 := by fin_cases i <;> decide
      have hj0 : ag32FullCols j ≠ 0 := by fin_cases j <;> decide
      intro b
      rcases zmod2_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_zero_or_one (c 1) with h1 | h1
      · fin_cases b <;> assumption
      · simp [h0, h1] at hc0; exact absurd hc0 hj0
      · simp [h0, h1] at hc0; exact absurd hc0 hi0
      · simp [h0, h1] at hc0
        have : ag32FullCols i = ag32FullCols j := by
          funext k
          have hk := congrFun hc0 k
          have := congrArg (· + ag32FullCols j k) hk
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        exact absurd this hne
    have hsub : Set.range (fun b : Fin 2 => if b = 0 then ag32FullCols i else ag32FullCols j) ⊆
        ag32FullCols '' (({i, j} : Finset (Fin 8)) : Set (Fin 8)) := by
      rintro _ ⟨b, rfl⟩; fin_cases b
      · exact ⟨i, by simp, rfl⟩
      · exact ⟨j, by simp, rfl⟩
    unfold matroidRank
    calc 2 = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun b : Fin 2 => if b = 0 then ag32FullCols i else ag32FullCols j))) := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono hsub)
  have hrank_ge3 : ∀ B : Finset (Fin 8), 3 ≤ B.card → 3 ≤ matroidRank ag32FullCols B := by
    intro B hB
    -- Every 3 distinct points of AG(3,2) are linearly independent (no 3 sum to 0 since last coord is 1!)
    obtain ⟨S, hSB, hS3⟩ := Finset.exists_subset_card_eq hB
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS3
    have hli : LinearIndependent (ZMod 2) (fun idx : Fin 3 =>
        match idx with | 0 => ag32FullCols a | 1 => ag32FullCols b | 2 => ag32FullCols c) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hsum : f 0 • ag32FullCols a + f 1 • ag32FullCols b + f 2 • ag32FullCols c = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hf
      have ha3 : ag32FullCols a 3 = 1 := by fin_cases a <;> decide
      have hb3 : ag32FullCols b 3 = 1 := by fin_cases b <;> decide
      have hc3 : ag32FullCols c 3 = 1 := by fin_cases c <;> decide
      have hne_ab : ag32FullCols a ≠ ag32FullCols b := by revert hab; fin_cases a <;> fin_cases b <;> decide
      have hne_ac : ag32FullCols a ≠ ag32FullCols c := by revert hac; fin_cases a <;> fin_cases c <;> decide
      have hne_bc : ag32FullCols b ≠ ag32FullCols c := by revert hbc; fin_cases b <;> fin_cases c <;> decide
      have h3 := congrFun hsum 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ha3, hb3, hc3, mul_one] at h3
      intro idx
      rcases zmod2_zero_or_one (f 0) with h0 | h0 <;>
        rcases zmod2_zero_or_one (f 1) with h1 | h1 <;>
        rcases zmod2_zero_or_one (f 2) with h2 | h2
      · fin_cases idx <;> assumption
      · simp [h0, h1, h2] at h3
      · simp [h0, h1, h2] at h3
      · simp [h0, h1, h2] at hsum
        have : ag32FullCols b = ag32FullCols c := by
          funext k; have := congrArg (· + ag32FullCols c k) (congrFun hsum k)
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        exact absurd this hne_bc
      · simp [h0, h1, h2] at h3
      · simp [h0, h1, h2] at hsum
        have : ag32FullCols a = ag32FullCols c := by
          funext k; have := congrArg (· + ag32FullCols c k) (congrFun hsum k)
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        exact absurd this hne_ac
      · simp [h0, h1, h2] at hsum
        have : ag32FullCols a = ag32FullCols b := by
          funext k; have := congrArg (· + ag32FullCols b k) (congrFun hsum k)
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        exact absurd this hne_ab
      · simp [h0, h1, h2] at h3; exact absurd h3 (by decide)
    have hsub : Set.range (fun idx : Fin 3 =>
        match idx with | 0 => ag32FullCols a | 1 => ag32FullCols b | 2 => ag32FullCols c) ⊆
        ag32FullCols '' (B : Set (Fin 8)) := by
      rintro _ ⟨idx, rfl⟩; fin_cases idx
      · exact ⟨a, hSB (by simp), rfl⟩
      · exact ⟨b, hSB (by simp), rfl⟩
      · exact ⟨c, hSB (by simp), rfl⟩
    unfold matroidRank
    calc 3 = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun idx : Fin 3 =>
            match idx with | 0 => ag32FullCols a | 1 => ag32FullCols b | 2 => ag32FullCols c))) := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono hsub)
  have hrank_ge4 : ∀ B : Finset (Fin 8), 5 ≤ B.card → 4 ≤ matroidRank ag32FullCols B := by
    intro B hB
    -- Any nonzero v : Fin 4 → ZMod 2 is orthogonal to at most 4 vectors in AG(3,2)!
    have hortho : ∀ v : Fin 4 → ZMod 2, v ≠ 0 →
        (Finset.univ.filter (fun i : Fin 8 => dot2 v (ag32FullCols i) = 0)).card ≤ 4 := by
      decide
    -- So no nonzero v is orthogonal to all of B, hence span(B) = ⊤!
    by_contra hlt
    have hne_top : Submodule.span (ZMod 2) (ag32FullCols '' (B : Set (Fin 8))) ≠ ⊤ := by
      intro htop; unfold matroidRank at hlt; rw [htop, finrank_top, Module.finrank_fin_fun] at hlt; omega
    -- Dual: exists nonzero functional vanishing on span(B)
    have hex : ∃ v : Fin 4 → ZMod 2, v ≠ 0 ∧ ∀ i ∈ B, dot2 v (ag32FullCols i) = 0 := by
      -- Since finrank < 4, there exists t ∉ span(B), so by inColumnSpan_iff_forall_ortho...
      have hex_t : ∃ t : Fin 4 → ZMod 2, t ∉ Submodule.span (ZMod 2) (ag32FullCols '' (B : Set (Fin 8))) := by
        by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun t _ => hall t)
      obtain ⟨t, ht⟩ := hex_t
      have hnot := mt (inColumnSpan_iff_forall_ortho ag32FullCols t B).mpr ht
      push Not at hnot
      obtain ⟨v, hvB, hvt⟩ := hnot
      refine ⟨v, fun hv0 => ?_, hvB⟩
      subst hv0; simp [dot2] at hvt
    obtain ⟨v, hv0, hvB⟩ := hex
    have hsub : B ⊆ Finset.univ.filter (fun i : Fin 8 => dot2 v (ag32FullCols i) = 0) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvB i hi⟩
    have := le_trans (Finset.card_le_card hsub) (hortho v hv0)
    omega
  have hcompl_card : (Finset.univ \ A).card + A.card = 8 := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  unfold matroidConn; rw [ag32FullCols_rank_univ]
  by_cases hA2 : A.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hA2
    have h1 := hlin2 i j hij
    have h2 := hrank_ge4 (Finset.univ \ {i, j}) (by omega)
    omega
  · by_cases hA6 : A.card = 6
    · have h1 := hrank_ge4 A (by omega)
      obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp (show (Finset.univ \ A).card = 2 by omega)
      have h2 := hlin2 i j hij; rw [← heq] at h2
      omega
    · have h1 := hrank_ge3 A (by omega)
      have h2 := hrank_ge3 (Finset.univ \ A) (by omega)
      omega

/-- **Theorem 5 (Branchwidth lower bound):** `bw(AG(3,2)) ≥ 3` (hence `bw(AG(3,2)) = 3`). -/
theorem ag32_not_branchwidth_le_two : ¬ HasBranchwidthLe ag32FullCols 2 := by
  rintro ⟨T, hdec, hle⟩
  obtain ⟨A, hA, hlo, hhi⟩ := T.exists_balanced_cut hdec (by simp)
  have h1 := hle A hA
  have h2 := ag32FullCols_conn_ge_two A hlo (by simpa using hhi)
  omega

/-! ### 3. Quotient-Free Full `2`-Sum Substitution & Series Connection -/

/-- Full `2`-sum substitution of `(g₂, t₂)` (with `φ t₂ = 1`) into every element of `(g₁, t₁)`.
Ground set: `E₁ × E₂`; ambient vector space: `V₁ × (E₁ → V₂)`; target: `(t₁, 0)`. -/
def fullSubstCols {E₁ E₂ V₁ V₂ : Type*} [DecidableEq E₁]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (g₂ : E₂ → V₂) (t₂ : V₂) (φ : V₂ →ₗ[ZMod 2] ZMod 2) :
    (E₁ × E₂) → (V₁ × (E₁ → V₂)) :=
  fun ⟨a, j⟩ => (φ (g₂ j) • g₁ a, Pi.single a (g₂ j + φ (g₂ j) • t₂))

/-- Exact recovery characterization for `fullSubstCols`. -/
theorem fullSubstCols_recovery_iff {E₁ E₂ V₁ V₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1) (S : Finset (E₁ × E₂)) :
    (∑ p ∈ S, fullSubstCols g₁ g₂ t₂ φ p = (t₁, 0)) ↔
      let c : E₁ → ZMod 2 := fun a => ∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), φ (g₂ j)
      (∑ a : E₁, c a • g₁ a = t₁) ∧
      (∀ a : E₁, ∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), g₂ j = c a • t₂) := by
  dsimp only
  set c : E₁ → ZMod 2 := fun a => ∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), φ (g₂ j)
  have hsum_split : ∑ p ∈ S, fullSubstCols g₁ g₂ t₂ φ p =
      (∑ a : E₁, c a • g₁ a,
       fun a => (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), g₂ j) + c a • t₂) := by
    have hprod_sum : ∑ p ∈ S, fullSubstCols g₁ g₂ t₂ φ p =
        ∑ a : E₁, ∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), fullSubstCols g₁ g₂ t₂ φ (a, j) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      · intro p1 _ p2 _ h; exact Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2)
      · intro ⟨a, j⟩ h; exact ⟨(a, j), (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2, rfl⟩
      · intro _ _; rfl
    rw [hprod_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Prod.fst_sum]
      simp only [fullSubstCols, Finset.sum_smul, c]
    · rw [Prod.snd_sum]; funext a
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single a]
      · rw [Prod.snd_sum, Finset.sum_apply]
        simp only [fullSubstCols, Pi.single_eq_same, Finset.sum_add_distrib, Finset.sum_smul, c]
      · intro b _ hba
        rw [Prod.snd_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ => by simp [fullSubstCols, Pi.single_eq_of_ne (Ne.symm hba)]
      · intro h; exact absurd (Finset.mem_univ a) h
  rw [hsum_split, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a => ?_⟩
    have ha := congrFun h2 a
    simp only [Pi.zero_apply] at ha
    have hadd := congrArg (· + c a • t₂) ha
    simpa [add_assoc, zmod2_add_self_mod] using hadd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, funext fun a => ?_⟩
    change (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), g₂ j) + c a • t₂ = 0
    rw [h2 a, zmod2_add_self_mod]

/-- Exact blocker characterization for `fullSubstCols`: `B ⊆ E₁ × E₂` blocks `(t₁, 0)` iff
`{a : E₁ | B_a blocks t₂}` blocks `t₁`. -/
theorem fullSubstCols_blocker_iff {E₁ E₂ V₁ V₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1) (B : Finset (E₁ × E₂)) :
    (¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, fullSubstCols g₁ g₂ t₂ φ p = (t₁, 0)) ↔
      let B₁ : Finset E₁ := Finset.univ.filter (fun a =>
        ¬ ∃ R₂ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (a, j) ∈ B)), ∑ j ∈ R₂, g₂ j = t₂)
      ¬ ∃ R₁ ⊆ Finset.univ \ B₁, ∑ a ∈ R₁, g₁ a = t₁ := by
  dsimp only
  set B₁ : Finset E₁ := Finset.univ.filter (fun a =>
    ¬ ∃ R₂ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (a, j) ∈ B)), ∑ j ∈ R₂, g₂ j = t₂)
  suffices h : (∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, fullSubstCols g₁ g₂ t₂ φ p = (t₁, 0)) ↔
      (∃ R₁ ⊆ Finset.univ \ B₁, ∑ a ∈ R₁, g₁ a = t₁) by
    exact not_congr h
  constructor
  · rintro ⟨R, hRsub, hRsum⟩
    rw [fullSubstCols_recovery_iff g₁ t₁ g₂ t₂ φ hφ R] at hRsum
    rcases hRsum with ⟨h1, h2⟩
    let R₁ : Finset E₁ := Finset.univ.filter (fun a =>
      (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R), φ (g₂ j)) = 1)
    refine ⟨R₁, ?_, ?_⟩
    · intro a ha
      have ha1 : (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R), φ (g₂ j)) = 1 := (Finset.mem_filter.mp ha).2
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ a, ?_⟩
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      refine ⟨Finset.univ.filter (fun j => (a, j) ∈ R), ?_, ?_⟩
      · intro j hj
        have hmemR : (a, j) ∈ R := (Finset.mem_filter.mp hj).2
        have hnotB : (a, j) ∉ B := (Finset.mem_sdiff.mp (hRsub hmemR)).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [hnotB]⟩
      · have h2a := h2 a
        dsimp only at h2a
        rw [ha1, one_smul] at h2a; exact h2a
    · rw [← h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases zmod2_zero_or_one (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R), φ (g₂ j)) with h0 | h1'
      · simp [h0]
      · simp [h1']
  · rintro ⟨R₁, hR₁sub, hR₁sum⟩
    have hrec2 : ∀ a ∈ R₁, ∃ R₂ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (a, j) ∈ B)),
        ∑ j ∈ R₂, g₂ j = t₂ := by
      intro a ha
      have hnotB₁ := (Finset.mem_sdiff.mp (hR₁sub ha)).2
      simpa [B₁] using hnotB₁
    choose fR₂ hfR₂_sub hfR₂_sum using hrec2
    let R : Finset (E₁ × E₂) :=
      R₁.attach.biUnion (fun a => (fR₂ a.1 a.2).image (fun j => (a.1, j)))
    refine ⟨R, ?_, ?_⟩
    · intro ⟨a, j⟩ hp
      rcases Finset.mem_biUnion.mp hp with ⟨⟨a', ha'⟩, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j', hj', hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hnotB := (Finset.mem_sdiff.mp (hfR₂_sub a' ha' hj')).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotB
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩
    · rw [fullSubstCols_recovery_iff g₁ t₁ g₂ t₂ φ hφ R]
      have hslice : ∀ a : E₁, Finset.univ.filter (fun j => (a, j) ∈ R) =
          if ha : a ∈ R₁ then fR₂ a ha else ∅ := by
        intro a; ext j
        by_cases ha : a ∈ R₁
        · simp only [dif_pos ha, Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_biUnion,
            Finset.mem_attach, Finset.mem_image]
          constructor
          · rintro ⟨⟨a', ha'⟩, j', hj', hEq⟩
            have hEa : a' = a := (Prod.mk.inj hEq).1
            have hEj : j' = j := (Prod.mk.inj hEq).2
            subst hEa; subst hEj; exact hj'
          · intro hj; exact ⟨⟨a, ha⟩, j, hj, rfl⟩
        · simp only [dif_neg ha, Finset.notMem_empty, iff_false, Finset.mem_filter, Finset.mem_univ,
            true_and, R, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_image]
          rintro ⟨⟨a', ha'⟩, _, _, hEq⟩; exact ha ((Prod.mk.inj hEq).1 ▸ ha')
      have hc_eq : ∀ a : E₁, (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R), φ (g₂ j)) =
          if a ∈ R₁ then 1 else 0 := by
        intro a; rw [hslice a]
        split_ifs with ha
        · rw [← map_sum, hfR₂_sum a ha, hφ]
        · simp
      dsimp only
      constructor
      · simp_rw [hc_eq]
        have hf : Finset.univ.filter (fun a : E₁ => a ∈ R₁) = R₁ := by ext a; simp
        have hsum_ite : ∑ a : E₁, (if a ∈ R₁ then (1 : ZMod 2) else 0) • g₁ a = ∑ a ∈ R₁, g₁ a := by
          rw [← hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ R₁ <;> simp [ha]
        rw [hsum_ite, hR₁sum]
      · intro a; rw [hc_eq a, hslice a]
        split_ifs with ha
        · rw [one_smul]; exact hfR₂_sum a ha
        · simp

/-- `r`-fold series connection of `(g, t)`: ground set `Fin r × E`, ambient space `Fin r → V`,
columns `(i, j) ↦ Pi.single i (g j)`, target `fun _ => t`. -/
def seriesCols (r : ℕ) {E V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) : (Fin r × E) → (Fin r → V) :=
  fun ⟨i, j⟩ => Pi.single i (g j)

/-- Exact recovery characterization for `seriesCols`. -/
theorem seriesCols_recovery_iff (r : ℕ) {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (g : E → V) (t : V) (S : Finset (Fin r × E)) :
    (∑ p ∈ S, seriesCols r g p = (fun _ : Fin r => t)) ↔
      ∀ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), g j = t := by
  have hsum : ∀ i : Fin r, (∑ p ∈ S, seriesCols r g p) i =
      ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), g j := by
    intro i
    rw [Finset.sum_apply]
    have hfilt : ∑ p ∈ S, seriesCols r g p i =
        ∑ p ∈ S.filter (fun p => p.1 = i), g p.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨i', j'⟩ _ => ?_
      by_cases h : i' = i
      · subst h; simp [seriesCols]
      · simp [seriesCols, Pi.single_eq_of_ne (Ne.symm h), h]
    rw [hfilt]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro ⟨i', j'⟩ hp
      have h1 := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 ▸ h1.1⟩
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hj
      have hi1 := (Finset.mem_filter.mp h1).2
      have hi2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext (hi1.trans hi2.symm) hj
    · intro j hj
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
    · intro _ _; rfl
  constructor
  · intro h i; rw [← hsum i, h]
  · intro h; funext i; rw [hsum i, h i]

/-- Exact blocker characterization for `seriesCols`: `B ⊆ Fin r × E` blocks `fun _ => t` iff
there exists some copy `i : Fin r` where the `i`-th slice of `B` blocks `t`. -/
theorem seriesCols_blocker_iff (r : ℕ) {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (g : E → V) (t : V) (B : Finset (Fin r × E)) :
    (¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, seriesCols r g p = (fun _ : Fin r => t)) ↔
      ∃ i : Fin r, ¬ ∃ R₀ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (i, j) ∈ B)),
        ∑ j ∈ R₀, g j = t := by
  rw [← not_forall]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨R, hRsub, hRsum⟩ i
    rw [seriesCols_recovery_iff] at hRsum
    refine ⟨Finset.univ.filter (fun j => (i, j) ∈ R), ?_, hRsum i⟩
    intro j hj
    have hnotB := (Finset.mem_sdiff.mp (hRsub (Finset.mem_filter.mp hj).2)).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [hnotB]⟩
  · intro hall
    choose fR hfR_sub hfR_sum using hall
    let R : Finset (Fin r × E) := Finset.univ.biUnion (fun i => (fR i).image (fun j => (i, j)))
    refine ⟨R, ?_, ?_⟩
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_biUnion.mp hp with ⟨i', _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j', hj', hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hnotB := (Finset.mem_sdiff.mp (hfR_sub i' hj')).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotB
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩
    · rw [seriesCols_recovery_iff]
      intro i
      have hslice : Finset.univ.filter (fun j => (i, j) ∈ R) = fR i := by
        ext j; simp [R]
      rw [hslice]; exact hfR_sum i

/-! ### 4. Branchwidth Preservation under `fullSubstCols` and `seriesCols` -/

/-- Coerce a `BinTree E` whose leaves avoid `x` into `BinTree {e : E // e ≠ x}`. -/
def BinTree.avoidLeaf {E : Type*} [DecidableEq E] (x : E) :
    (T : BinTree E) → x ∉ T.leaves → BinTree {e : E // e ≠ x}
  | .leaf e, hx => .leaf ⟨e, fun h => hx (h ▸ Finset.mem_singleton_self e)⟩
  | .node l r, hx =>
    .node (l.avoidLeaf x (fun hl => hx (Finset.mem_union_left _ hl)))
          (r.avoidLeaf x (fun hr => hx (Finset.mem_union_right _ hr)))

lemma BinTree.avoidLeaf_spec {E : Type*} [DecidableEq E] (x : E) (T : BinTree E)
    (hx : x ∉ T.leaves) (hd : T.DisjointLeaves) :
    (T.avoidLeaf x hx).leaves.image Subtype.val = T.leaves ∧
    (T.avoidLeaf x hx).DisjointLeaves ∧
    ∀ A ∈ (T.avoidLeaf x hx).cuts, A.image Subtype.val ∈ T.cuts := by
  induction T with
  | leaf e =>
    refine ⟨by simp [BinTree.avoidLeaf, BinTree.leaves], trivial, ?_⟩
    intro A hA; simp only [BinTree.avoidLeaf, BinTree.cuts, Finset.mem_singleton] at hA; subst hA
    simp [BinTree.cuts]
  | node l r ihl ihr =>
    rcases hd with ⟨hdisj, hdl, hdr⟩
    have hxl : x ∉ l.leaves := fun h => hx (Finset.mem_union_left _ h)
    have hxr : x ∉ r.leaves := fun h => hx (Finset.mem_union_right _ h)
    obtain ⟨hll, hld, hlc⟩ := ihl hxl hdl
    obtain ⟨hrl, hrd, hrc⟩ := ihr hxr hdr
    refine ⟨by simp [BinTree.avoidLeaf, BinTree.leaves, Finset.image_union, hll, hrl], ⟨?_, hld, hrd⟩, ?_⟩
    · rw [Finset.disjoint_left]; intro y h1 h2
      exact Finset.disjoint_left.mp hdisj
        (hll ▸ Finset.mem_image_of_mem Subtype.val h1)
        (hrl ▸ Finset.mem_image_of_mem Subtype.val h2)
    · intro A hA
      simp only [BinTree.avoidLeaf, BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hA
      rcases hA with rfl | rfl | hAl | hAr
      · rw [hll]; exact Finset.mem_insert_self _ _
      · rw [hrl]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hlc A hAl)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hrc A hAr)))

/-- Re-root a `BinTree E` at leaf `x`, returning a `BinTree {e : E // e ≠ x}` whose cuts are
each either in `T.cuts` or the complement of a cut in `T.cuts`. -/
lemma BinTree.exists_rerootAt {E : Type*} [Fintype E] [DecidableEq E] (x : E)
    (T : BinTree E) (hdec : T.IsDecomp) (hne : (Finset.univ.erase x : Finset E).Nonempty) :
    ∃ T' : BinTree {e : E // e ≠ x},
      T'.leaves.image Subtype.val = Finset.univ.erase x ∧
      T'.DisjointLeaves ∧
      ∀ A ∈ T'.cuts, (A.image Subtype.val ∈ T.cuts) ∨ (Finset.univ \ (A.image Subtype.val) ∈ T.cuts) := by
  suffices h : ∀ (S : BinTree E), S.DisjointLeaves → x ∈ S.leaves →
      (∀ A ∈ S.cuts, A ∈ T.cuts) →
      (S.leaves = Finset.univ ∨ S.leaves ∈ T.cuts) →
      ∀ (ctx : Option (BinTree {e : E // e ≠ x})),
      (match ctx with
       | none => S.leaves = Finset.univ
       | some c =>
           c.DisjointLeaves ∧
           Disjoint (c.leaves.image Subtype.val) S.leaves ∧
           c.leaves.image Subtype.val ∪ S.leaves = Finset.univ ∧
           (c.leaves.image Subtype.val ∈ T.cuts ∨ Finset.univ \ (c.leaves.image Subtype.val) ∈ T.cuts) ∧
           ∀ A ∈ c.cuts, A.image Subtype.val ∈ T.cuts ∨ Finset.univ \ (A.image Subtype.val) ∈ T.cuts) →
      ∃ T' : BinTree {e : E // e ≠ x},
        T'.leaves.image Subtype.val = Finset.univ.erase x ∧
        T'.DisjointLeaves ∧
        ∀ A ∈ T'.cuts, (A.image Subtype.val ∈ T.cuts) ∨ (Finset.univ \ (A.image Subtype.val) ∈ T.cuts) by
    exact h T hdec.2 (by rw [hdec.1]; exact Finset.mem_univ x) (fun _ hA => hA) (Or.inl hdec.1) none hdec.1
  intro S
  induction S with
  | leaf e =>
    intro _ hx _ _ ctx hctx
    have hex : e = x := (Finset.mem_singleton.mp hx).symm
    subst hex
    cases ctx with
    | none =>
      obtain ⟨y, hy⟩ := hne
      have : y ∈ ({e} : Finset E) := by rw [← BinTree.leaves, hctx]; exact Finset.mem_univ y
      exact absurd (Finset.mem_singleton.mp this) (Finset.mem_erase.mp hy).1
    | some c =>
      rcases hctx with ⟨hcd, hdisj, hunion, _, hccuts⟩
      refine ⟨c, ?_, hcd, hccuts⟩
      ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hy heq; subst heq
        exact Finset.disjoint_left.mp hdisj hy (Finset.mem_singleton_self y)
      · intro hy
        have hmem : y ∈ c.leaves.image Subtype.val ∪ ({e} : Finset E) := by rw [← BinTree.leaves, hunion]; exact Finset.mem_univ y
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact h1
        · exact absurd (Finset.mem_singleton.mp h2) hy
  | node l r ihl ihr =>
    intro ⟨hdisj, hdl, hdr⟩ hx hScuts _ ctx hctx
    have hl_in : l.leaves ∈ T.cuts := hScuts l.leaves (Finset.mem_insert_self _ _)
    have hr_in : r.leaves ∈ T.cuts := hScuts r.leaves (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hl_cuts : ∀ A ∈ l.cuts, A ∈ T.cuts := fun A hA =>
      hScuts A (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hA)))
    have hr_cuts : ∀ A ∈ r.cuts, A ∈ T.cuts := fun A hA =>
      hScuts A (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)))
    -- Helper to combine ctx with a disjoint sibling tree `sib` avoiding `x`
    have step : ∀ (keep sib : BinTree E),
        Disjoint keep.leaves sib.leaves → keep.DisjointLeaves → sib.DisjointLeaves →
        keep.leaves ∪ sib.leaves = l.leaves ∪ r.leaves →
        x ∈ keep.leaves → sib.leaves ∈ T.cuts → keep.leaves ∈ T.cuts →
        (∀ A ∈ sib.cuts, A ∈ T.cuts) →
        ∃ ctx' : Option (BinTree {e : E // e ≠ x}),
          match ctx' with
          | none => keep.leaves = Finset.univ
          | some c' =>
              c'.DisjointLeaves ∧
              Disjoint (c'.leaves.image Subtype.val) keep.leaves ∧
              c'.leaves.image Subtype.val ∪ keep.leaves = Finset.univ ∧
              (c'.leaves.image Subtype.val ∈ T.cuts ∨ Finset.univ \ (c'.leaves.image Subtype.val) ∈ T.cuts) ∧
              ∀ A ∈ c'.cuts, A.image Subtype.val ∈ T.cuts ∨ Finset.univ \ (A.image Subtype.val) ∈ T.cuts := by
      intro keep sib hdk hkeep_d hsib_d hunion_ks hxk hsib_in hkeep_in hsib_cuts
      have hxs : x ∉ sib.leaves := Finset.disjoint_left.mp hdk hxk
      let sib' := sib.avoidLeaf x hxs
      obtain ⟨hsibl, hsibd, hsibc⟩ := sib.avoidLeaf_spec x hxs hsib_d
      cases ctx with
      | none =>
        refine ⟨some sib', hsibd, by rw [hsibl]; exact hdk.symm, ?_, Or.inl (by rw [hsibl]; exact hsib_in), ?_⟩
        · rw [hsibl, Finset.union_comm, hunion_ks]; exact hctx
        · intro A hA; exact Or.inl (hsib_cuts _ (hsibc A hA))
      | some c =>
        rcases hctx with ⟨hcd, hcdisj, hcunion, hcl_in, hccuts⟩
        have hdisj_c_sib : Disjoint c.leaves sib'.leaves := by
          rw [Finset.disjoint_left]; intro y h1 h2
          have hy1 : y.1 ∈ c.leaves.image Subtype.val := Finset.mem_image_of_mem Subtype.val h1
          have hy2 : y.1 ∈ sib.leaves := hsibl ▸ Finset.mem_image_of_mem Subtype.val h2
          have hy2' : y.1 ∈ (BinTree.node l r).leaves := by
            rw [BinTree.leaves, ← hunion_ks]; exact Finset.mem_union_right _ hy2
          exact Finset.disjoint_left.mp hcdisj hy1 hy2'
        have hc'_leaves : (BinTree.node c sib').leaves.image Subtype.val =
            c.leaves.image Subtype.val ∪ sib.leaves := by
          rw [BinTree.leaves, Finset.image_union, hsibl]
        have hc'_disj_keep : Disjoint ((BinTree.node c sib').leaves.image Subtype.val) keep.leaves := by
          rw [hc'_leaves, Finset.disjoint_union_left]
          refine ⟨?_, hdk.symm⟩
          rw [Finset.disjoint_left]; intro y h1 h2
          have hy2' : y ∈ (BinTree.node l r).leaves := by
            rw [BinTree.leaves, ← hunion_ks]; exact Finset.mem_union_left _ h2
          exact Finset.disjoint_left.mp hcdisj h1 hy2'
        have hc'_union : (BinTree.node c sib').leaves.image Subtype.val ∪ keep.leaves = Finset.univ := by
          rw [hc'_leaves, Finset.union_assoc, Finset.union_comm sib.leaves keep.leaves, hunion_ks]
          exact hcunion
        have hc'_compl : Finset.univ \ (BinTree.node c sib').leaves.image Subtype.val = keep.leaves := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · intro hy
            have : y ∈ (BinTree.node c sib').leaves.image Subtype.val ∪ keep.leaves := by rw [hc'_union]; exact Finset.mem_univ y
            exact (Finset.mem_union.mp this).resolve_left hy
          · intro hy h1; exact Finset.disjoint_left.mp hc'_disj_keep h1 hy
        refine ⟨some (.node c sib'), ⟨hdisj_c_sib, hcd, hsibd⟩, hc'_disj_keep, hc'_union,
          Or.inr (by rw [hc'_compl]; exact hkeep_in), ?_⟩
        intro A hA
        simp only [BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hA
        rcases hA with rfl | rfl | hAc | hAs
        · exact hcl_in
        · exact Or.inl (by rw [hsibl]; exact hsib_in)
        · exact hccuts A hAc
        · exact Or.inl (hsib_cuts _ (hsibc A hAs))
    rcases Finset.mem_union.mp hx with hxl | hxr
    · obtain ⟨ctx', hctx'⟩ := step l r hdisj hdl hdr rfl hxl hr_in hl_in hr_cuts
      exact ihl hdl hxl hl_cuts (Or.inr hl_in) ctx' hctx'
    · obtain ⟨ctx', hctx'⟩ := step r l hdisj.symm hdr hdl (Finset.union_comm _ _) hxr hl_in hr_in hl_cuts
      exact ihr hdr hxr hr_cuts (Or.inr hr_in) ctx' hctx'

/-- Map leaf labels along a function. -/
def BinTree.map {E F : Type*} (f : E → F) : BinTree E → BinTree F
  | .leaf e => .leaf (f e)
  | .node l r => .node (l.map f) (r.map f)

/-- Graft a tree `G a` at each leaf `some a`, preserving `none`. -/
def BinTree.graft {E₁ E₂ : Type*} (G : E₁ → BinTree E₂) : BinTree (Option E₁) → BinTree (Option (E₁ × E₂))
  | .leaf none => .leaf none
  | .leaf (some a) => (G a).map (fun j => some (a, j))
  | .node l r => .node (l.graft G) (r.graft G)

/-- Extended column map on `Option E` placing `target` at `none` and `g j` at `some j`. -/
def extCols {E V : Type*} (g : E → V) (t : V) : Option E → V
  | none => t
  | some j => g j

/-- **Theorem 5 (Branchwidth preservation under full `2`-sum substitution):**
If `M₁ = (g₁, t₁)` (no loops, no coloops) has branchwidth `≤ w₁` and `M₂ = (g₂, t₂)`
(with `t₂ ∈ span(g₂)` and `φ t₂ = 1`) has branchwidth `≤ w₂`, then `M₁ ∘ M₂` has
branchwidth `≤ max w₁ w₂`. -/
theorem fullSubst_branchwidth_le {E₁ E₂ V₁ V₂ : Type*}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] [Nonempty E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [Module.Finite (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] [Module.Finite (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1)
    (hg₁_noloop : ∀ a : E₁, g₁ a ≠ 0)
    (hg₁_nocoloop : ∀ a : E₁, g₁ a ∈ Submodule.span (ZMod 2) (extCols g₁ t₁ '' ((Finset.univ.erase (some a) : Finset (Option E₁)) : Set (Option E₁))))
    (ht₂_span : t₂ ∈ Submodule.span (ZMod 2) (g₂ '' ((Finset.univ : Finset E₂) : Set E₂)))
    {w₁ w₂ : ℕ}
    (hbw₁ : HasBranchwidthLe (extCols g₁ t₁) w₁)
    (hbw₂ : HasBranchwidthLe (extCols g₂ t₂) w₂) :
    HasBranchwidthLe (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) (max w₁ w₂) := by
  obtain ⟨T₁, ⟨hT₁l, hT₁d⟩, hT₁w⟩ := hbw₁
  obtain ⟨T₂, ⟨hT₂l, hT₂d⟩, hT₂w⟩ := hbw₂
  have hT₂_ne : (Finset.univ.erase (none : Option E₂)).Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty E₂›
    exact ⟨some j, Finset.mem_erase.mpr ⟨Option.some_ne_none j, Finset.mem_univ _⟩⟩
  obtain ⟨T₂', hT₂'l, hT₂'d, hT₂'c⟩ := T₂.exists_rerootAt none ⟨hT₂l, hT₂d⟩ hT₂_ne
  -- Map T₂' leaves from {x : Option E₂ // x ≠ none} to E₂
  let toE₂ : {x : Option E₂ // x ≠ none} → E₂ := fun x => Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
  have htoE₂_inj : Function.Injective toE₂ := fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
    cases a with
    | none => exact absurd rfl ha
    | some a' => cases b with
      | none => exact absurd rfl hb
      | some b' => simp [toE₂] at h; subst h; rfl
  let G : BinTree E₂ := T₂'.map toE₂
  have hG_leaves : G.leaves = Finset.univ := by
    have hmap : ∀ (S : BinTree {x : Option E₂ // x ≠ none}), (S.map toE₂).leaves = S.leaves.image toE₂ := by
      intro S; induction S with
      | leaf x => simp [BinTree.map, BinTree.leaves]
      | node l r ihl ihr => simp [BinTree.map, BinTree.leaves, ihl, ihr, Finset.image_union]
    rw [hmap]
    ext j; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    have hmem : (some j : Option E₂) ∈ T₂'.leaves.image Subtype.val := by
      rw [hT₂'l]; exact Finset.mem_erase.mpr ⟨Option.some_ne_none j, Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxv⟩
    exact ⟨x, hx, by cases x with | mk v hv => dsimp only at hxv; subst hxv; rfl⟩
  have hG_disj : G.DisjointLeaves := by
    have hmap : ∀ (S : BinTree {x : Option E₂ // x ≠ none}), S.DisjointLeaves → (S.map toE₂).DisjointLeaves := by
      intro S; induction S with
      | leaf _ => intro _; trivial
      | node l r ihl ihr =>
        rintro ⟨hd, hdl, hdr⟩
        have hl : (l.map toE₂).leaves = l.leaves.image toE₂ := by
          clear hd hdl hdr ihl ihr; induction l with
          | leaf _ => simp [BinTree.map, BinTree.leaves]
          | node a b iha ihb => simp [BinTree.map, BinTree.leaves, iha, ihb, Finset.image_union]
        have hr : (r.map toE₂).leaves = r.leaves.image toE₂ := by
          clear hd hdl hdr ihl ihr; induction r with
          | leaf _ => simp [BinTree.map, BinTree.leaves]
          | node a b iha ihb => simp [BinTree.map, BinTree.leaves, iha, ihb, Finset.image_union]
        refine ⟨?_, ihl hdl, ihr hdr⟩
        rw [hl, hr, Finset.disjoint_left]; intro y h1 h2
        rcases Finset.mem_image.mp h1 with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x2, hx2, heq⟩
        exact Finset.disjoint_left.mp hd hx1 (htoE₂_inj heq ▸ hx2)
    exact hmap T₂' hT₂'d
  -- Graft G into every `some a` leaf of T₁
  let T : BinTree (Option (E₁ × E₂)) := T₁.graft (fun _ => G)
  -- Helper: expand a subset A₁ ⊆ Option E₁ to Option (E₁ × E₂)
  let expand (A₁ : Finset (Option E₁)) : Finset (Option (E₁ × E₂)) :=
    Finset.univ.filter (fun p => match p with | none => none ∈ A₁ | some (a, _) => some a ∈ A₁)
  -- Key rank computation: let g₂'(j) = g₂ j + φ(g₂ j) • t₂ ∈ ker φ
  let proj₂ : V₂ →ₗ[ZMod 2] V₂ :=
    { toFun := fun v => v + φ v • t₂
      map_add' := fun u v => by simp [map_add, add_smul]; abel
      map_smul' := fun c v => by simp [map_smul, smul_add, mul_smul] }
  have hproj₂_t₂ : proj₂ t₂ = 0 := by simp [proj₂, hφ, zmod2_add_self_mod]
  have hproj₂_ker : LinearMap.ker proj₂ = Submodule.span (ZMod 2) {t₂} := by
    ext v; simp only [LinearMap.mem_ker, proj₂, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨φ v, ?_⟩
      have := congrArg (· + φ v • t₂) hv
      simpa [add_assoc, zmod2_add_self_mod] using this.symm
    · rintro ⟨c, rfl⟩
      simp [map_smul, hφ, mul_smul, zmod2_add_self_mod]
  -- Rank of proj₂(U) when t₂ ∈ U is dim(U) - 1
  have hrank_proj₂ : ∀ (U : Submodule (ZMod 2) V₂), t₂ ∈ U →
      Module.finrank (ZMod 2) (U.map proj₂) + 1 = Module.finrank (ZMod 2) U := by
    intro U htU
    have hker : LinearMap.ker (proj₂.domRestrict U) =
        Submodule.span (ZMod 2) ({⟨t₂, htU⟩} : Set U) := by
      ext ⟨v, hv⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
      constructor
      · intro hv0
        have hv' : v ∈ Submodule.span (ZMod 2) {t₂} := hproj₂_ker ▸ LinearMap.mem_ker.mpr hv0
        rcases Submodule.mem_span_singleton.mp hv' with ⟨c, rfl⟩
        exact ⟨c, Subtype.ext rfl⟩
      · rintro ⟨c, hc⟩
        have hv' : c • t₂ = v := congrArg Subtype.val hc
        rw [← hv', map_smul, hproj₂_t₂, smul_zero]
    have ht₂_ne : (⟨t₂, htU⟩ : U) ≠ 0 := fun h => by
      have : t₂ = 0 := congrArg Subtype.val h
      rw [this, map_zero] at hφ; exact zero_ne_one hφ
    have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker (proj₂.domRestrict U)) = 1 := by
      rw [hker, finrank_span_singleton ht₂_ne]
    have hrn := LinearMap.finrank_range_add_finrank_ker (proj₂.domRestrict U)
    rw [hdim_ker] at hrn
    have hrange : LinearMap.range (proj₂.domRestrict U) = U.map proj₂ := by
      ext v; simp [Submodule.mem_map]
    rwa [hrange] at hrn
  -- Rank of outer cut `expand A₁`:
  -- span(expand A₁) = span(extCols g₁ t₁ '' A₁) × {f : E₁ → V₂ | ∀ a, f a ∈ if some a ∈ A₁ then span(proj₂ '' g₂ '' univ) else ⊥}
  let W₂ : Submodule (ZMod 2) V₂ := (Submodule.span (ZMod 2) (g₂ '' ((Finset.univ : Finset E₂) : Set E₂))).map proj₂
  let R₂ : ℕ := Module.finrank (ZMod 2) W₂
  have hR₂_add : R₂ + 1 = matroidRank (extCols g₂ t₂) Finset.univ := by
    have heq : Submodule.span (ZMod 2) (extCols g₂ t₂ '' ((Finset.univ : Finset (Option E₂)) : Set (Option E₂))) =
        Submodule.span (ZMod 2) (g₂ '' ((Finset.univ : Finset E₂) : Set E₂)) := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨x, _, rfl⟩
        cases x with
        | none => exact ht₂_span
        | some j => exact Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩
      · exact Submodule.span_mono fun v ⟨j, _, hv⟩ => ⟨some j, Finset.mem_univ _, hv⟩
    unfold matroidRank; rw [heq]; exact hrank_proj₂ _ ht₂_span
  have hrank_expand : ∀ A₁ : Finset (Option E₁),
      matroidRank (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) (expand A₁) =
        matroidRank (extCols g₁ t₁) A₁ + (Finset.univ.filter (fun a : E₁ => some a ∈ A₁)).card * R₂ := by
    intro A₁
    set S_exp := Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) '' (expand A₁ : Set (Option (E₁ × E₂))))
    let U₁ : Submodule (ZMod 2) V₁ := Submodule.span (ZMod 2) (extCols g₁ t₁ '' (A₁ : Set (Option E₁)))
    let U₂ : Submodule (ZMod 2) (E₁ → V₂) :=
      Submodule.pi Set.univ (fun a : E₁ => if some a ∈ A₁ then W₂ else ⊥)
    have hS_eq : S_exp = U₁.prod U₂ := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨p, hp, rfl⟩
        have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        cases p with
        | none =>
          exact ⟨Submodule.subset_span ⟨none, hp', rfl⟩, fun a _ => by
            change (0 : V₂) ∈ (if some a ∈ A₁ then W₂ else ⊥); split_ifs <;> exact Submodule.zero_mem _⟩
        | some aj =>
          rcases aj with ⟨a, j⟩
          refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨some a, hp', rfl⟩), fun b _ => ?_⟩
          change Pi.single (M := fun _ : E₁ => V₂) a (g₂ j + φ (g₂ j) • t₂) b ∈ (if some b ∈ A₁ then W₂ else ⊥)
          by_cases hba : b = a
          · subst hba; rw [Pi.single_eq_same, if_pos hp']
            exact ⟨g₂ j, Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩, rfl⟩
          · rw [Pi.single_eq_of_ne hba]; split_ifs <;> exact Submodule.zero_mem _
      · rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
        -- First show (0, v₂) ∈ S_exp and (v₁, 0) ∈ S_exp
        have hga : ∀ a : E₁, some a ∈ A₁ → (g₁ a, (0 : E₁ → V₂)) ∈ S_exp := by
          intro a ha
          -- Write t₂ = ∑_{j ∈ R} g₂ j for some R : Finset E₂
          have hex : ∃ R : Finset E₂, ∑ j ∈ R, g₂ j = t₂ := by
            rw [Finsupp.mem_span_image_iff_linearCombination] at ht₂_span
            obtain ⟨l, _, hl⟩ := ht₂_span
            refine ⟨Finset.univ.filter (fun j : E₂ => l j = 1), ?_⟩
            rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by intro; simp),
                Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases zmod2_zero_or_one (l j) with h0 | h1
            · simp [h0]
            · simp [h1]
          obtain ⟨R, hR⟩ := hex
          have hsum_mem : ∑ j ∈ R, extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) (some (a, j)) ∈ S_exp :=
            Submodule.sum_mem _ fun j _ => Submodule.subset_span
              ⟨some (a, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩), rfl⟩
          have hsum_eq : ∑ j ∈ R, extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) (some (a, j)) = (g₁ a, 0) := by
            have hφR : ∑ j ∈ R, φ (g₂ j) = 1 := by rw [← map_sum, hR, hφ]
            apply Prod.ext
            · rw [Prod.fst_sum]; simp only [extCols, fullSubstCols, ← Finset.sum_smul, hφR, one_smul]
            · rw [Prod.snd_sum]; funext b; rw [Finset.sum_apply]
              by_cases hba : b = a
              · subst hba
                simp only [extCols, fullSubstCols, Pi.single_eq_same, Finset.sum_add_distrib,
                  ← Finset.sum_smul, hR, hφR, one_smul, zmod2_add_self_mod, Pi.zero_apply]
              · exact Finset.sum_eq_zero fun j _ => by simp [extCols, fullSubstCols, Pi.single_eq_of_ne hba]
          rwa [hsum_eq] at hsum_mem
        have hv1_mem : (v₁, (0 : E₁ → V₂)) ∈ S_exp := by
          have hle : U₁.map (LinearMap.inl (ZMod 2) V₁ (E₁ → V₂)) ≤ S_exp := by
            rw [Submodule.map_span, Submodule.span_le]
            rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            cases x with
            | none =>
              exact Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩
            | some a => exact hga a hx
          exact hle ⟨v₁, hv₁, rfl⟩
        have hv2_mem : ((0 : V₁), v₂) ∈ S_exp := by
          have hv2_sum : ((0 : V₁), v₂) = ∑ a : E₁, ((0 : V₁), Pi.single a (v₂ a)) := by
            apply Prod.ext
            · rw [Prod.fst_sum]; simp
            · rw [Prod.snd_sum]; funext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
              · simp
              · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
              · intro h; exact absurd (Finset.mem_univ b) h
          rw [hv2_sum]
          refine Submodule.sum_mem _ fun a _ => ?_
          have hva := hv₂ a (Set.mem_univ a)
          by_cases ha : some a ∈ A₁
          · simp only [ha, ↓reduceIte] at hva
            rcases hva with ⟨u, hu, hu_eq⟩
            rw [← hu_eq]
            have hle : (Submodule.span (ZMod 2) (g₂ '' ((Finset.univ : Finset E₂) : Set E₂))).map
                ((LinearMap.inr (ZMod 2) V₁ (E₁ → V₂)).comp ((LinearMap.single (R := ZMod 2) (φ := fun _ : E₁ => V₂) a).comp proj₂)) ≤ S_exp := by
              rw [Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨j, _, rfl⟩, rfl⟩
              have hcol : (φ (g₂ j) • g₁ a, Pi.single a (proj₂ (g₂ j))) ∈ S_exp :=
                Submodule.subset_span ⟨some (a, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩), rfl⟩
              have hadd := Submodule.add_mem S_exp hcol (Submodule.smul_mem S_exp (φ (g₂ j)) (hga a ha))
              have heq_pt : ((LinearMap.inr (ZMod 2) V₁ (E₁ → V₂)).comp ((LinearMap.single (R := ZMod 2) (φ := fun _ : E₁ => V₂) a).comp proj₂)) (g₂ j) =
                  (φ (g₂ j) • g₁ a, Pi.single a (proj₂ (g₂ j))) + φ (g₂ j) • (g₁ a, (0 : E₁ → V₂)) := by
                apply Prod.ext
                · simp [zmod2_add_self_mod]
                · simp
              rw [heq_pt]; exact hadd
            exact hle ⟨u, hu, rfl⟩
          · simp only [ha, ↓reduceIte] at hva
            rw [(Submodule.mem_bot (R := ZMod 2)).mp hva, Pi.single_zero]; exact S_exp.zero_mem
        have hadd := Submodule.add_mem S_exp hv1_mem hv2_mem
        simpa using hadd
    unfold matroidRank
    change Module.finrank (ZMod 2) S_exp = _
    rw [hS_eq, finrank_submodule_prod]
    congr 1
    let F : E₁ → Submodule (ZMod 2) V₂ := fun a => if some a ∈ A₁ then W₂ else ⊥
    have hpi : Module.finrank (ZMod 2) U₂ = ∑ a : E₁, Module.finrank (ZMod 2) (F a) := by
      let e : U₂ ≃ₗ[ZMod 2] (∀ a : E₁, ↥(F a)) :=
        { toFun := fun ⟨f, hf⟩ a => ⟨f a, hf a (Set.mem_univ a)⟩
          invFun := fun g => ⟨fun a => (g a).1, fun a _ => (g a).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_pi_fintype]
    rw [hpi]
    have hsum_ite : ∑ a : E₁, Module.finrank (ZMod 2) (F a) =
        ∑ a : E₁, if some a ∈ A₁ then R₂ else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [F]; rw [finrank_if_submodule]; simp [R₂]
    rw [hsum_ite, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  -- Rank of univ in fullSubstCols:
  have hrank_univ : matroidRank (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) Finset.univ =
      matroidRank (extCols g₁ t₁) Finset.univ + Fintype.card E₁ * R₂ := by
    have heq : expand Finset.univ = Finset.univ := by
      ext p; cases p <;> simp [expand]
    rw [← heq, hrank_expand]
    have hf : Finset.univ.filter (fun a : E₁ => (some a : Option E₁) ∈ Finset.univ) = Finset.univ := by
      ext a; simp
    rw [hf, Finset.card_univ]
  -- Outer cut connectivity: matroidConn (expand A₁) = matroidConn A₁
  have hconn_expand : ∀ A₁ : Finset (Option E₁),
      matroidConn (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) (expand A₁) =
        matroidConn (extCols g₁ t₁) A₁ := by
    intro A₁
    have hcompl : Finset.univ \ expand A₁ = expand (Finset.univ \ A₁) := by
      ext p; cases p <;> simp [expand]
    unfold matroidConn
    rw [hcompl, hrank_expand A₁, hrank_expand (Finset.univ \ A₁), hrank_univ]
    have hcard_sum : (Finset.univ.filter (fun a : E₁ => some a ∈ A₁)).card +
        (Finset.univ.filter (fun a : E₁ => some a ∈ Finset.univ \ A₁)).card = Fintype.card E₁ := by
      have hdisj : Disjoint (Finset.univ.filter (fun a : E₁ => some a ∈ A₁))
          (Finset.univ.filter (fun a : E₁ => some a ∈ Finset.univ \ A₁)) :=
        Finset.disjoint_left.mpr fun a h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2).2 (Finset.mem_filter.mp h1).2
      have hunion : Finset.univ.filter (fun a : E₁ => some a ∈ A₁) ∪
          Finset.univ.filter (fun a : E₁ => some a ∈ Finset.univ \ A₁) = Finset.univ := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, iff_true]; exact Classical.em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hmul : (Finset.univ.filter (fun a : E₁ => some a ∈ A₁)).card * R₂ +
        (Finset.univ.filter (fun a : E₁ => some a ∈ Finset.univ \ A₁)).card * R₂ =
        Fintype.card E₁ * R₂ := by rw [← add_mul, hcard_sum]
    omega
  -- Inner cut connectivity: for a₀ : E₁ and A₂ ⊆ E₂, let C = A₂.image (fun j => some (a₀, j)).
  -- Then matroidConn C = matroidConn (extCols g₂ t₂) (A₂.image some)
  have hconn_inner : ∀ (a₀ : E₁) (A₂ : Finset E₂),
      matroidConn (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) (A₂.image (fun j => (some (a₀, j) : Option (E₁ × E₂)))) =
        matroidConn (extCols g₂ t₂) (A₂.image some) := by
    intro a₀ A₂
    set C := A₂.image (fun j => (some (a₀, j) : Option (E₁ × E₂)))
    -- Rank of C: injective linear map Ψ(v) = (φ v • g₁ a₀, Pi.single a₀ (proj₂ v))
    let Ψ : V₂ →ₗ[ZMod 2] (V₁ × (E₁ → V₂)) :=
      { toFun := fun v => (φ v • g₁ a₀, Pi.single a₀ (proj₂ v))
        map_add' := fun u v => by apply Prod.ext <;> simp [map_add, add_smul, Pi.single_add]
        map_smul' := fun c v => by apply Prod.ext <;> simp [map_smul, mul_smul, Pi.single_smul] }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h1 : φ v • g₁ a₀ = 0 := congrArg Prod.fst hv
      have h2 : proj₂ v = 0 := by
        have := congrFun (congrArg Prod.snd hv) a₀
        simpa [Ψ] using this
      have hφ0 : φ v = 0 := by
        rcases zmod2_zero_or_one (φ v) with h0 | h1'
        · exact h0
        · rw [h1', one_smul] at h1; exact absurd h1 (hg₁_noloop a₀)
      simp [proj₂, hφ0] at h2; exact h2
    have hrank_C : matroidRank (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) C =
        matroidRank (extCols g₂ t₂) (A₂.image some) := by
      unfold matroidRank
      have himg : extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) '' (C : Set (Option (E₁ × E₂))) =
          Ψ '' (extCols g₂ t₂ '' ((A₂.image some : Finset (Option E₂)) : Set (Option E₂))) := by
        ext p; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, C]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨g₂ j, ⟨some j, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
          exact ⟨some (a₀, j), ⟨j, hj, rfl⟩, rfl⟩
      rw [himg, ← Submodule.map_span]
      exact finrank_submodule_map_of_injective Ψ hΨ_inj _
    -- Rank of univ \ C: equals rank₁(univ) + (|E₁| - 1) * R₂ + rank(proj₂(span((E₂ \ A₂) ∪ {none})))
    have hrank_compl : matroidRank (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) (Finset.univ \ C) =
        matroidRank (extCols g₁ t₁) Finset.univ + (Fintype.card E₁ - 1) * R₂ +
        (matroidRank (extCols g₂ t₂) (Finset.univ \ A₂.image some) - 1) := by
      set S_c := Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) '' ((Finset.univ \ C : Finset (Option (E₁ × E₂))) : Set (Option (E₁ × E₂))))
      let U₁_all : Submodule (ZMod 2) V₁ := Submodule.span (ZMod 2) (extCols g₁ t₁ '' ((Finset.univ : Finset (Option E₁)) : Set (Option E₁)))
      let W₂_rem : Submodule (ZMod 2) V₂ :=
        (Submodule.span (ZMod 2) (extCols g₂ t₂ '' ((Finset.univ \ A₂.image some : Finset (Option E₂)) : Set (Option E₂)))).map proj₂
      let U₂_c : Submodule (ZMod 2) (E₁ → V₂) :=
        Submodule.pi Set.univ (fun a : E₁ => if a = a₀ then W₂_rem else W₂)
      have hS_eq : S_c = U₁_all.prod U₂_c := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
          have hp' := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hp)).2
          cases p with
          | none =>
            exact ⟨Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩, fun a _ => by
              change (0 : V₂) ∈ (if a = a₀ then W₂_rem else W₂); split_ifs <;> exact Submodule.zero_mem _⟩
          | some aj =>
            rcases aj with ⟨a, j⟩
            refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨some a, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩), fun b _ => ?_⟩
            change Pi.single (M := fun _ : E₁ => V₂) a (g₂ j + φ (g₂ j) • t₂) b ∈ (if b = a₀ then W₂_rem else W₂)
            by_cases hba : b = a
            · subst hba; rw [Pi.single_eq_same]
              by_cases ha0 : b = a₀
              · subst ha0; rw [if_pos rfl]
                have hj_not : j ∉ A₂ := fun hj => hp' (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
                refine ⟨g₂ j, Submodule.subset_span ⟨some j, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩, rfl⟩
                intro hmem; rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
                exact hj_not (Option.some.inj heq ▸ hj')
              · rw [if_neg ha0]
                exact ⟨g₂ j, Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩, rfl⟩
            · rw [Pi.single_eq_of_ne hba]; split_ifs <;> exact Submodule.zero_mem _
        · -- Reverse inclusion: expand(univ.erase (some a₀)) ⊆ univ \ C, and g₁ a₀ ∈ span(univ.erase (some a₀))!
          have hexp_sub : expand (Finset.univ.erase (some a₀)) ⊆ Finset.univ \ C := by
            intro p hp
            have hp' := (Finset.mem_filter.mp hp).2
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hC; rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
            exact (Finset.mem_erase.mp hp').1 rfl
          have hsub_exp : Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) ''
              (expand (Finset.univ.erase (some a₀)) : Set (Option (E₁ × E₂)))) ≤ S_c :=
            Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hexp_sub))
          -- Re-use the exact same proof as hrank_expand for a ≠ a₀
          have hga_ne : ∀ a : E₁, a ≠ a₀ → (g₁ a, (0 : E₁ → V₂)) ∈ S_c := by
            intro a ha
            have hex : ∃ R : Finset E₂, ∑ j ∈ R, g₂ j = t₂ := by
              rw [Finsupp.mem_span_image_iff_linearCombination] at ht₂_span
              obtain ⟨l, _, hl⟩ := ht₂_span
              refine ⟨Finset.univ.filter (fun j : E₂ => l j = 1), ?_⟩
              rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by intro; simp), Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases zmod2_zero_or_one (l j) with h0 | h1
              · simp [h0]
              · simp [h1]
            obtain ⟨R, hR⟩ := hex
            have hsum_mem : ∑ j ∈ R, extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) (some (a, j)) ∈ S_c :=
              Submodule.sum_mem _ fun j _ => hsub_exp (Submodule.subset_span
                ⟨some (a, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_erase.mpr ⟨fun h => ha (Option.some.inj h), Finset.mem_univ _⟩⟩), rfl⟩)
            have hsum_eq : ∑ j ∈ R, extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) (some (a, j)) = (g₁ a, 0) := by
              have hφR : ∑ j ∈ R, φ (g₂ j) = 1 := by rw [← map_sum, hR, hφ]
              apply Prod.ext
              · rw [Prod.fst_sum]; simp only [extCols, fullSubstCols, ← Finset.sum_smul, hφR, one_smul]
              · rw [Prod.snd_sum]; funext b; rw [Finset.sum_apply]
                by_cases hba : b = a
                · subst hba
                  simp only [extCols, fullSubstCols, Pi.single_eq_same, Finset.sum_add_distrib,
                    ← Finset.sum_smul, hR, hφR, one_smul, zmod2_add_self_mod, Pi.zero_apply]
                · exact Finset.sum_eq_zero fun j _ => by simp [extCols, fullSubstCols, Pi.single_eq_of_ne hba]
            rwa [hsum_eq] at hsum_mem
          have hga0 : (g₁ a₀, (0 : E₁ → V₂)) ∈ S_c := by
            have hle : (Submodule.span (ZMod 2) (extCols g₁ t₁ '' ((Finset.univ.erase (some a₀) : Finset (Option E₁)) : Set (Option E₁)))).map
                (LinearMap.inl (ZMod 2) V₁ (E₁ → V₂)) ≤ S_c := by
              rw [Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              cases x with
              | none => exact Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [C]⟩), rfl⟩
              | some a => exact hga_ne a (fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1 (congrArg some h))
            exact hle ⟨g₁ a₀, hg₁_nocoloop a₀, rfl⟩
          rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
          have hv1_mem : (v₁, (0 : E₁ → V₂)) ∈ S_c := by
            have hle : U₁_all.map (LinearMap.inl (ZMod 2) V₁ (E₁ → V₂)) ≤ S_c := by
              rw [Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
              cases x with
              | none => exact Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [C]⟩), rfl⟩
              | some a =>
                by_cases ha : a = a₀
                · subst ha; exact hga0
                · exact hga_ne a ha
            exact hle ⟨v₁, hv₁, rfl⟩
          have hv2_mem : ((0 : V₁), v₂) ∈ S_c := by
            have hv2_sum : ((0 : V₁), v₂) = ∑ a : E₁, ((0 : V₁), Pi.single a (v₂ a)) := by
              apply Prod.ext
              · rw [Prod.fst_sum]; simp
              · rw [Prod.snd_sum]; funext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
                · simp
                · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
                · intro h; exact absurd (Finset.mem_univ b) h
            rw [hv2_sum]
            refine Submodule.sum_mem _ fun a _ => ?_
            have hva := hv₂ a (Set.mem_univ a)
            by_cases ha : a = a₀
            · subst ha; simp only [↓reduceIte] at hva
              rcases hva with ⟨u, hu, hu_eq⟩
              rw [← hu_eq]
              have hle : (Submodule.span (ZMod 2) (extCols g₂ t₂ '' ((Finset.univ \ A₂.image some : Finset (Option E₂)) : Set (Option E₂)))).map
                  ((LinearMap.inr (ZMod 2) V₁ (E₁ → V₂)).comp ((LinearMap.single (R := ZMod 2) (φ := fun _ : E₁ => V₂) a).comp proj₂)) ≤ S_c := by
                rw [Submodule.map_span, Submodule.span_le]
                rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                cases x with
                | none =>
                  simp only [extCols, LinearMap.comp_apply, hproj₂_t₂, map_zero]; exact S_c.zero_mem
                | some j =>
                  have hj_not : some (a, j) ∉ C := by
                    intro hC; rcases Finset.mem_image.mp hC with ⟨j', hj', heq⟩
                    have hjj : j' = j := (Prod.mk.inj (Option.some.inj heq)).2
                    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2 (Finset.mem_image.mpr ⟨j', hj', congrArg some hjj⟩)
                  have hcol : (φ (g₂ j) • g₁ a, Pi.single a (proj₂ (g₂ j))) ∈ S_c :=
                    Submodule.subset_span ⟨some (a, j), Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not⟩), rfl⟩
                  have hadd := Submodule.add_mem S_c hcol (Submodule.smul_mem S_c (φ (g₂ j)) hga0)
                  have heq_pt : (0, Pi.single a (proj₂ (g₂ j))) =
                      (φ (g₂ j) • g₁ a, Pi.single a (proj₂ (g₂ j))) + φ (g₂ j) • (g₁ a, (0 : E₁ → V₂)) := by
                    apply Prod.ext
                    · simp [zmod2_add_self_mod]
                    · simp
                  change (0, Pi.single a (proj₂ (g₂ j))) ∈ S_c
                  rw [heq_pt]; exact hadd
              exact hle ⟨u, hu, rfl⟩
            · simp only [ha, ↓reduceIte] at hva
              rcases hva with ⟨u, hu, hu_eq⟩
              rw [← hu_eq]
              have hle : (Submodule.span (ZMod 2) (g₂ '' ((Finset.univ : Finset E₂) : Set E₂))).map
                  ((LinearMap.inr (ZMod 2) V₁ (E₁ → V₂)).comp ((LinearMap.single (R := ZMod 2) (φ := fun _ : E₁ => V₂) a).comp proj₂)) ≤ S_c := by
                rw [Submodule.map_span, Submodule.span_le]
                rintro _ ⟨_, ⟨j, _, rfl⟩, rfl⟩
                have hj_not : some (a, j) ∉ C := by
                  intro hC; rcases Finset.mem_image.mp hC with ⟨j', _, heq⟩
                  exact ha (Prod.mk.inj (Option.some.inj heq)).1.symm
                have hcol : (φ (g₂ j) • g₁ a, Pi.single a (proj₂ (g₂ j))) ∈ S_c :=
                  Submodule.subset_span ⟨some (a, j), Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not⟩), rfl⟩
                have hadd := Submodule.add_mem S_c hcol (Submodule.smul_mem S_c (φ (g₂ j)) (hga_ne a ha))
                have heq_pt : ((LinearMap.inr (ZMod 2) V₁ (E₁ → V₂)).comp ((LinearMap.single (R := ZMod 2) (φ := fun _ : E₁ => V₂) a).comp proj₂)) (g₂ j) =
                    (φ (g₂ j) • g₁ a, Pi.single a (proj₂ (g₂ j))) + φ (g₂ j) • (g₁ a, (0 : E₁ → V₂)) := by
                  apply Prod.ext
                  · simp [zmod2_add_self_mod]
                  · simp
                rw [heq_pt]; exact hadd
              exact hle ⟨u, hu, rfl⟩
          simpa using Submodule.add_mem S_c hv1_mem hv2_mem
      have ht₂_in_rem : t₂ ∈ Submodule.span (ZMod 2) (extCols g₂ t₂ '' ((Finset.univ \ A₂.image some : Finset (Option E₂)) : Set (Option E₂))) :=
        Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp⟩), rfl⟩
      have hdim_rem : Module.finrank (ZMod 2) W₂_rem = matroidRank (extCols g₂ t₂) (Finset.univ \ A₂.image some) - 1 := by
        have h1 := hrank_proj₂ _ ht₂_in_rem
        change Module.finrank (ZMod 2) W₂_rem + 1 = matroidRank (extCols g₂ t₂) (Finset.univ \ A₂.image some) at h1
        omega
      unfold matroidRank
      change Module.finrank (ZMod 2) S_c = _
      rw [hS_eq, finrank_submodule_prod]
      let Fc : E₁ → Submodule (ZMod 2) V₂ := fun a => if a = a₀ then W₂_rem else W₂
      have hpi : Module.finrank (ZMod 2) U₂_c = ∑ a : E₁, Module.finrank (ZMod 2) (Fc a) := by
        let e : U₂_c ≃ₗ[ZMod 2] (∀ a : E₁, ↥(Fc a)) :=
          { toFun := fun ⟨f, hf⟩ a => ⟨f a, hf a (Set.mem_univ a)⟩
            invFun := fun g => ⟨fun a => (g a).1, fun a _ => (g a).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [e.finrank_eq, Module.finrank_pi_fintype]
      rw [hpi]
      have hsum_ite : ∑ a : E₁, Module.finrank (ZMod 2) (Fc a) =
          Module.finrank (ZMod 2) W₂_rem + (Fintype.card E₁ - 1) * R₂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have hrest : ∑ a ∈ Finset.univ.erase a₀, Module.finrank (ZMod 2) (Fc a) =
            (Fintype.card E₁ - 1) * R₂ := by
          have hcongr : ∀ a ∈ Finset.univ.erase a₀, Module.finrank (ZMod 2) (Fc a) = R₂ :=
            fun a ha => by dsimp only [Fc]; rw [finrank_if_submodule, if_neg (Finset.mem_erase.mp ha).1]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
              Finset.card_univ, smul_eq_mul]
        have ha0_eq : Module.finrank (ZMod 2) (Fc a₀) = Module.finrank (ZMod 2) W₂_rem := by
          dsimp only [Fc]; rw [finrank_if_submodule, if_pos rfl]
        rw [ha0_eq, hrest]
      rw [hsum_ite, hdim_rem]
      change Module.finrank (ZMod 2) U₁_all + (matroidRank (extCols g₂ t₂) (Finset.univ \ A₂.image some) - 1 + (Fintype.card E₁ - 1) * R₂) =
        Module.finrank (ZMod 2) U₁_all + (Fintype.card E₁ - 1) * R₂ + (matroidRank (extCols g₂ t₂) (Finset.univ \ A₂.image some) - 1)
      omega
    unfold matroidConn
    rw [hrank_C, hrank_compl, hrank_univ]
    have hE1_pos : 1 ≤ Fintype.card E₁ := Fintype.card_pos_iff.mpr ⟨a₀⟩
    have hmul : (Fintype.card E₁ - 1) * R₂ + R₂ = Fintype.card E₁ * R₂ := by
      have := Nat.sub_add_cancel hE1_pos
      calc (Fintype.card E₁ - 1) * R₂ + R₂ = (Fintype.card E₁ - 1 + 1) * R₂ := by ring
        _ = Fintype.card E₁ * R₂ := by rw [this]
    have hrem_pos : 1 ≤ matroidRank (extCols g₂ t₂) (Finset.univ \ A₂.image some) := by
      have ht₂_ne : t₂ ≠ 0 := fun h => by rw [h, map_zero] at hφ; exact zero_ne_one hφ
      have h1 : 1 = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({t₂} : Set V₂)) :=
        (finrank_span_singleton ht₂_ne).symm
      rw [h1]
      exact Submodule.finrank_mono (Submodule.span_le.mpr (by
        rintro _ rfl
        exact Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp⟩), rfl⟩))
    omega
  -- Now verify T.IsDecomp and every cut of T is either `expand A₁` or `A₂.image (some ∘ (a₀, ·))`
  have hgraft_leaves : ∀ S : BinTree (Option E₁), (S.graft (fun _ => G)).leaves = expand S.leaves := by
    intro S; induction S with
    | leaf x =>
      cases x with
      | none => ext p; cases p <;> simp [BinTree.graft, BinTree.leaves, expand]
      | some a =>
        have hmap : ∀ (U : BinTree E₂), (U.map (fun j => (some (a, j) : Option (E₁ × E₂)))).leaves =
            U.leaves.image (fun j => some (a, j)) := by
          intro U; induction U with
          | leaf _ => simp [BinTree.map, BinTree.leaves]
          | node l r ihl ihr => simp [BinTree.map, BinTree.leaves, ihl, ihr, Finset.image_union]
        simp only [BinTree.graft, BinTree.leaves, hmap, hG_leaves]
        ext p; cases p with
        | none => simp [expand]
        | some aj => rcases aj with ⟨a', j'⟩; simp [expand, eq_comm]
    | node l r ihl ihr =>
      simp only [BinTree.graft, BinTree.leaves, ihl, ihr]
      ext p; cases p <;> simp [expand]
  have hgraft_disj : ∀ S : BinTree (Option E₁), S.DisjointLeaves → (S.graft (fun _ => G)).DisjointLeaves := by
    intro S; induction S with
    | leaf x =>
      intro _; cases x with
      | none => trivial
      | some a =>
        have hmap : ∀ (U : BinTree E₂), U.DisjointLeaves → (U.map (fun j => (some (a, j) : Option (E₁ × E₂)))).DisjointLeaves := by
          intro U; induction U with
          | leaf _ => intro _; trivial
          | node l r ihl ihr =>
            rintro ⟨hd, hdl, hdr⟩
            have hl : (l.map (fun j => (some (a, j) : Option (E₁ × E₂)))).leaves = l.leaves.image (fun j => some (a, j)) := by
              clear hd hdl hdr ihl ihr; induction l with
              | leaf _ => simp [BinTree.map, BinTree.leaves]
              | node u v ihu ihv => simp [BinTree.map, BinTree.leaves, ihu, ihv, Finset.image_union]
            have hr : (r.map (fun j => (some (a, j) : Option (E₁ × E₂)))).leaves = r.leaves.image (fun j => some (a, j)) := by
              clear hd hdl hdr ihl ihr; induction r with
              | leaf _ => simp [BinTree.map, BinTree.leaves]
              | node u v ihu ihv => simp [BinTree.map, BinTree.leaves, ihu, ihv, Finset.image_union]
            refine ⟨?_, ihl hdl, ihr hdr⟩
            rw [hl, hr, Finset.disjoint_left]; intro y h1 h2
            rcases Finset.mem_image.mp h1 with ⟨j1, hj1, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨j2, hj2, heq⟩
            exact Finset.disjoint_left.mp hd hj1 ((Prod.mk.inj (Option.some.inj heq)).2 ▸ hj2)
        exact hmap G hG_disj
    | node l r ihl ihr =>
      rintro ⟨hd, hdl, hdr⟩
      refine ⟨?_, ihl hdl, ihr hdr⟩
      rw [hgraft_leaves l, hgraft_leaves r, Finset.disjoint_left]
      intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      cases p with
      | none => exact Finset.disjoint_left.mp hd h1' h2'
      | some aj => exact Finset.disjoint_left.mp hd h1' h2'
  have hgraft_cuts : ∀ (S : BinTree (Option E₁)) (C : Finset (Option (E₁ × E₂))),
      C ∈ (S.graft (fun _ => G)).cuts →
      (∃ A₁ ∈ S.cuts, C = expand A₁) ∨
      (∃ (a₀ : E₁) (A₂ : Finset E₂), A₂ ∈ G.cuts ∧ C = A₂.image (fun j => some (a₀, j))) := by
    intro S; induction S with
    | leaf x =>
      intro C hC; cases x with
      | none =>
        left; simp only [BinTree.graft, BinTree.cuts, Finset.mem_singleton] at hC; subst hC
        exact ⟨{none}, Finset.mem_singleton_self _, by ext p; cases p <;> simp [expand]⟩
      | some a =>
        right
        have hmap_cuts : ∀ (U : BinTree E₂) (D : Finset (Option (E₁ × E₂))),
            D ∈ (U.map (fun j => (some (a, j) : Option (E₁ × E₂)))).cuts →
            ∃ A₂ ∈ U.cuts, D = A₂.image (fun j => some (a, j)) := by
          intro U; induction U with
          | leaf j =>
            intro D hD; simp only [BinTree.map, BinTree.cuts, Finset.mem_singleton] at hD; subst hD
            exact ⟨{j}, Finset.mem_singleton_self _, by simp⟩
          | node l r ihl ihr =>
            intro D hD
            have hl : (l.map (fun j => (some (a, j) : Option (E₁ × E₂)))).leaves = l.leaves.image (fun j => some (a, j)) := by
              clear hD ihl ihr; induction l with
              | leaf _ => simp [BinTree.map, BinTree.leaves]
              | node u v ihu ihv => simp [BinTree.map, BinTree.leaves, ihu, ihv, Finset.image_union]
            have hr : (r.map (fun j => (some (a, j) : Option (E₁ × E₂)))).leaves = r.leaves.image (fun j => some (a, j)) := by
              clear hD ihl ihr; induction r with
              | leaf _ => simp [BinTree.map, BinTree.leaves]
              | node u v ihu ihv => simp [BinTree.map, BinTree.leaves, ihu, ihv, Finset.image_union]
            simp only [BinTree.map, BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hD
            rcases hD with rfl | rfl | hDl | hDr
            · exact ⟨l.leaves, Finset.mem_insert_self _ _, hl⟩
            · exact ⟨r.leaves, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hr⟩
            · obtain ⟨A₂, hA₂, rfl⟩ := ihl D hDl
              exact ⟨A₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hA₂)), rfl⟩
            · obtain ⟨A₂, hA₂, rfl⟩ := ihr D hDr
              exact ⟨A₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hA₂)), rfl⟩
        obtain ⟨A₂, hA₂, rfl⟩ := hmap_cuts G C hC
        exact ⟨a, A₂, hA₂, rfl⟩
    | node l r ihl ihr =>
      intro C hC
      simp only [BinTree.graft, BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | rfl | hCl | hCr
      · left; exact ⟨l.leaves, Finset.mem_insert_self _ _, hgraft_leaves l⟩
      · left; exact ⟨r.leaves, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hgraft_leaves r⟩
      · rcases ihl C hCl with ⟨A₁, hA₁, rfl⟩ | h2
        · left; exact ⟨A₁, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hA₁)), rfl⟩
        · right; exact h2
      · rcases ihr C hCr with ⟨A₁, hA₁, rfl⟩ | h2
        · left; exact ⟨A₁, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hA₁)), rfl⟩
        · right; exact h2
  refine ⟨T, ⟨by rw [hgraft_leaves, hT₁l]; ext p; cases p <;> simp [expand], hgraft_disj T₁ hT₁d⟩, ?_⟩
  intro C hC
  rcases hgraft_cuts T₁ C hC with ⟨A₁, hA₁, rfl⟩ | ⟨a₀, A₂, hA₂, rfl⟩
  · rw [hconn_expand A₁]; exact le_trans (hT₁w A₁ hA₁) (le_max_left _ _)
  · rw [hconn_inner a₀ A₂]
    -- Lift A₂ ∈ G.cuts back to T₂'.cuts then T₂.cuts
    have hmap_cuts : ∀ (U : BinTree {x : Option E₂ // x ≠ none}) (D : Finset E₂),
        D ∈ (U.map toE₂).cuts → ∃ B ∈ U.cuts, D = B.image toE₂ := by
      intro U; induction U with
      | leaf x =>
        intro D hD; simp only [BinTree.map, BinTree.cuts, Finset.mem_singleton] at hD; subst hD
        exact ⟨{x}, Finset.mem_singleton_self _, by simp⟩
      | node l r ihl ihr =>
        intro D hD
        have hl : (l.map toE₂).leaves = l.leaves.image toE₂ := by
          clear hD ihl ihr; induction l with
          | leaf _ => simp [BinTree.map, BinTree.leaves]
          | node u v ihu ihv => simp [BinTree.map, BinTree.leaves, ihu, ihv, Finset.image_union]
        have hr : (r.map toE₂).leaves = r.leaves.image toE₂ := by
          clear hD ihl ihr; induction r with
          | leaf _ => simp [BinTree.map, BinTree.leaves]
          | node u v ihu ihv => simp [BinTree.map, BinTree.leaves, ihu, ihv, Finset.image_union]
        simp only [BinTree.map, BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hD
        rcases hD with rfl | rfl | hDl | hDr
        · exact ⟨l.leaves, Finset.mem_insert_self _ _, hl⟩
        · exact ⟨r.leaves, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hr⟩
        · obtain ⟨B, hB, rfl⟩ := ihl D hDl
          exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hB)), rfl⟩
        · obtain ⟨B, hB, rfl⟩ := ihr D hDr
          exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hB)), rfl⟩
    obtain ⟨B, hB, rfl⟩ := hmap_cuts T₂' A₂ hA₂
    have himg_eq : (B.image toE₂).image some = B.image Subtype.val := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        cases y with | mk v hv => cases v with | none => exact absurd rfl hv | some j' => rfl
      · rintro ⟨y, hy, rfl⟩
        cases y with | mk v hv => cases v with | none => exact absurd rfl hv | some j' => exact ⟨j', ⟨⟨some j', hv⟩, hy, rfl⟩, rfl⟩
    rw [himg_eq]
    rcases hT₂'c B hB with h1 | h2
    · exact le_trans (hT₂w _ h1) (le_max_right _ _)
    · rw [← matroidConn_compl]
      exact le_trans (hT₂w _ h2) (le_max_right _ _)

/-- **Theorem 5 (Branchwidth preservation under `r`-fold series connection):**
Notice that `r`-fold series connection of `(g, t)` is literally `fullSubstCols` with the
`(r + 1)`-circuit `U_{r, r+1}` (`g₁ i = Pi.single i (1 : ZMod 2)`, `t₁ = fun _ => 1`)!
Since `U_{r, r+1}` has branchwidth `≤ 2` (every cut has `λ ≤ 1`), `fullSubst_branchwidth_le`
immediately gives `bw(series r (g, t)) ≤ max 2 w`! -/
theorem series_branchwidth_le (r : ℕ) (hr : 1 ≤ r) {E V : Type*}
    [Fintype E] [DecidableEq E] [Nonempty E]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (g : E → V) (t : V) (φ : V →ₗ[ZMod 2] ZMod 2) (hφ : φ t = 1)
    (ht_span : t ∈ Submodule.span (ZMod 2) (g '' ((Finset.univ : Finset E) : Set E)))
    {w : ℕ} (hbw : HasBranchwidthLe (extCols g t) w) :
    HasBranchwidthLe (extCols (seriesCols r g) (fun _ => t)) (max 2 w) := by
  -- Use a caterpillar on `Fin r` grafted with `G` (the rerooted tree of `(g, t)`) and `none` at root!
  -- Actually, `extCols (seriesCols r g) (fun _ => t)` is linearly isomorphic to
  -- `extCols (fullSubstCols (fun i : Fin r => Pi.single i (1 : ZMod 2)) g t φ) (fun _ => 1, 0)`!
  -- Wait: let's prove that linear equivalence directly!
  let g₁ : Fin r → (Fin r → ZMod 2) := fun i => Pi.single i 1
  let t₁ : Fin r → ZMod 2 := fun _ => 1
  -- Linear map Φ : (Fin r → ZMod 2) × (Fin r → V) → (Fin r → V), (c, f) ↦ fun i => c i • t + f i
  let Φ : ((Fin r → ZMod 2) × (Fin r → V)) →ₗ[ZMod 2] (Fin r → V) :=
    { toFun := fun ⟨c, f⟩ i => c i • t + f i
      map_add' := fun ⟨c1, f1⟩ ⟨c2, f2⟩ => by funext i; simp [add_smul]; abel
      map_smul' := fun a ⟨c, f⟩ => by funext i; simp [smul_add, mul_smul] }
  -- Check Φ maps extCols (fullSubstCols g₁ g t φ) (t₁, 0) to extCols (seriesCols r g) (fun _ => t)!
  have hΦ_cols : ∀ p : Option (Fin r × E),
      Φ (extCols (fullSubstCols g₁ g t φ) (t₁, 0) p) = extCols (seriesCols r g) (fun _ => t) p := by
    intro p; cases p with
    | none => funext i; simp [Φ, extCols, t₁]
    | some ij =>
      rcases ij with ⟨i, j⟩
      funext k; simp only [Φ, extCols, fullSubstCols, seriesCols, g₁, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hki : k = i
      · subst hki; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          add_comm (g j), ← add_assoc, zmod2_add_self_mod, zero_add]
      · simp [Pi.single_eq_of_ne hki]
  -- Moreover, Φ restricted to the span of fullSubstCols is INJECTIVE because `f i ∈ ker φ`!
  -- Even simpler: every column `fullSubstCols g₁ g t φ (i, j)` lies in the subspace
  -- `K = {(c, f) | ∀ i, φ (f i) = 0}`, and Φ is injective on `K` (since φ(c i • t + f i) = c i)!
  have hΦ_inj_on_span : ∀ A : Finset (Option (Fin r × E)),
      matroidRank (extCols (seriesCols r g) (fun _ => t)) A =
        matroidRank (extCols (fullSubstCols g₁ g t φ) (t₁, 0)) A := by
    intro A
    unfold matroidRank
    have himg : extCols (seriesCols r g) (fun _ => t) '' (A : Set (Option (Fin r × E))) =
        Φ '' (extCols (fullSubstCols g₁ g t φ) (t₁, 0) '' (A : Set (Option (Fin r × E)))) := by
      ext v; simp only [Set.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, hΦ_cols p⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (hΦ_cols p).symm⟩
    rw [himg, ← Submodule.map_span]
    -- Show Φ is injective on span(fullSubstCols '' A) since every vector (c, f) there has ∀ i, φ(f i) = 0
    have hker : ∀ v ∈ Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g t φ) (t₁, 0) '' (A : Set (Option (Fin r × E)))),
        ∀ i : Fin r, φ (v.2 i) = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (fun i => by simp) (fun x y _ _ hx hy i => by simp [map_add, hx i, hy i])
        (fun a x _ hx i => by simp [map_smul, hx i]) hv
      rintro _ ⟨p, _, rfl⟩ i
      cases p with
      | none => simp [extCols]
      | some ij =>
        rcases ij with ⟨i₀, j⟩
        simp only [extCols, fullSubstCols]
        by_cases hi : i = i₀
        · subst hi; simp [map_add, map_smul, hφ, CharTwo.add_self_eq_zero]
        · simp [Pi.single_eq_of_ne hi]
    have hinj : Function.Injective (Φ.domRestrict (Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g t φ) (t₁, 0) '' (A : Set (Option (Fin r × E)))))) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨c, f⟩, hcf⟩ h0
      apply Subtype.ext; apply Prod.ext
      · funext i
        have hi := congrFun h0 i
        have hφi := congrArg φ hi
        simp only [LinearMap.domRestrict_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          map_add, map_smul, map_zero, hφ, smul_eq_mul, mul_one, hker ⟨c, f⟩ hcf i, add_zero] at hφi
        exact hφi
      · funext i
        have hi := congrFun h0 i
        have hφi := congrArg φ hi
        simp only [LinearMap.domRestrict_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          map_add, map_smul, map_zero, hφ, smul_eq_mul, mul_one, hker ⟨c, f⟩ hcf i, add_zero] at hφi
        simp only [LinearMap.domRestrict_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          hφi, zero_smul, zero_add] at hi
        exact hi
    have hrange : LinearMap.range (Φ.domRestrict (Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g t φ) (t₁, 0) '' (A : Set (Option (Fin r × E)))))) =
        (Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g t φ) (t₁, 0) '' (A : Set (Option (Fin r × E))))).map Φ := by
      ext v; simp [Submodule.mem_map]
    rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  -- So it suffices to prove HasBranchwidthLe (extCols (fullSubstCols g₁ g t φ) (t₁, 0)) (max 2 w)
  have hbw_U : HasBranchwidthLe (extCols g₁ t₁) 2 := by
    have hrank_U : matroidRank (extCols g₁ t₁) Finset.univ = r := by
      unfold matroidRank
      have htop : Submodule.span (ZMod 2) (extCols g₁ t₁ '' ((Finset.univ : Finset (Option (Fin r))) : Set (Option (Fin r)))) = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ZMod 2) := by
          funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hv]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, Finset.mem_univ _, rfl⟩)
      rw [htop, finrank_top, Module.finrank_fin_fun]
    obtain ⟨T, hTl, hTd⟩ := exists_caterpillar (Finset.univ : Finset (Option (Fin r))) ⟨none, Finset.mem_univ none⟩
    refine ⟨T, ⟨hTl, hTd⟩, fun A _ => ?_⟩
    have hcorank := matroidConn_le_corank (extCols g₁ t₁) A
    rw [hrank_U, Fintype.card_option, Fintype.card_fin] at hcorank
    omega
  have hg₁_noloop : ∀ i : Fin r, g₁ i ≠ 0 := fun i h => by
    have := congrFun h i; simp [g₁] at this
  have hg₁_nocoloop : ∀ i : Fin r, g₁ i ∈ Submodule.span (ZMod 2)
      (extCols g₁ t₁ '' ((Finset.univ.erase (some i) : Finset (Option (Fin r))) : Set (Option (Fin r)))) := by
    intro i
    have hsum : g₁ i = t₁ + ∑ j ∈ Finset.univ.erase i, g₁ j := by
      funext k; rw [Pi.add_apply, Finset.sum_apply]
      by_cases hki : k = i
      · subst hki
        have h0 : ∑ j ∈ Finset.univ.erase k, g₁ j k = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [g₁, Pi.single_eq_of_ne (Ne.symm (Finset.mem_erase.mp hj).1)]
        simp [g₁, t₁, h0]
      · rw [Finset.sum_eq_single k]
        · simp [g₁, t₁, Pi.single_eq_of_ne hki, CharTwo.add_self_eq_zero]
        · intro j _ hjk; simp [g₁, Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro hk; exact absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) hk
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(Option.some_ne_none i).symm, Finset.mem_univ _⟩), rfl⟩)
      (Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨some j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (Option.some.inj h), Finset.mem_univ _⟩), rfl⟩)
  obtain ⟨T, hdec, hTw⟩ := fullSubst_branchwidth_le g₁ t₁ g t φ hφ hg₁_noloop hg₁_nocoloop ht_span hbw_U hbw
  refine ⟨T, hdec, fun A hA => ?_⟩
  have hconn : matroidConn (extCols (seriesCols r g) (fun _ => t)) A =
      matroidConn (extCols (fullSubstCols g₁ g t φ) (t₁, 0)) A := by
    unfold matroidConn; rw [hΦ_inj_on_span, hΦ_inj_on_span, hΦ_inj_on_span]
  rw [hconn]; exact hTw A hA

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
