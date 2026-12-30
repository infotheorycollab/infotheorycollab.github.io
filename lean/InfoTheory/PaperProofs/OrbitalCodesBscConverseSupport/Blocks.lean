import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.WeightCount
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.GeneralWords
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Block systems as cosets of overgroups of a point stabilizer.

Let `H ≤ Sym(α)`, `x ∈ α`, and let `A ≤ H` contain the stabilizer `H_x`. For a left coset
`c = gA`, the block `blk A x c = {g' x : g' ∈ c}` depends only on `c`; the blocks partition the
`H`-orbit of `x` into `[H : A]` sets of equal size `sz A = |x^A|`, and the normal core of `A`
maps every block into itself. For `H_x ≤ A ≤ B`, `sz B = [B : A] sz A`.

`exists_cover_chain` walks up a chain of minimal overgroups of `H_x` to the first block size
at least `D`, and `isCoatom_subgroupOf` turns a covering pair into a maximal subgroup. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] {H : Subgroup (Equiv.Perm α)}

/-- The stabilizer of `x` in `H`. -/
def pstab (H : Subgroup (Equiv.Perm α)) (x : α) : Subgroup H where
  carrier := {h | (h : Equiv.Perm α) x = x}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply] at *
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Subgroup.coe_inv] at *
    rw [Equiv.Perm.inv_eq_iff_eq]; exact ha.symm

theorem mem_pstab {x : α} {h : H} : h ∈ pstab H x ↔ (h : Equiv.Perm α) x = x := Iff.rfl

open Classical in
/-- The `H`-orbit of `x`. -/
noncomputable def orbitF (H : Subgroup (Equiv.Perm α)) (x : α) : Finset α :=
  Finset.univ.filter fun y => ∃ g : H, (g : Equiv.Perm α) x = y

theorem mem_orbitF {x y : α} : y ∈ orbitF H x ↔ ∃ g : H, (g : Equiv.Perm α) x = y := by
  classical
  unfold orbitF; simp

open Classical in
/-- The block of the coset `c ∈ H/A` containing the images of `x`. -/
noncomputable def blk (A : Subgroup H) (x : α) (c : H ⧸ A) : Finset α :=
  Finset.univ.filter fun y => ∃ g : H, (g : H ⧸ A) = c ∧ (g : Equiv.Perm α) x = y

theorem mem_blk {A : Subgroup H} {x y : α} {c : H ⧸ A} :
    y ∈ blk A x c ↔ ∃ g : H, (g : H ⧸ A) = c ∧ (g : Equiv.Perm α) x = y := by
  classical
  unfold blk; simp

theorem mem_blk_mk (A : Subgroup H) (x : α) (g : H) :
    (g : Equiv.Perm α) x ∈ blk A x (g : H ⧸ A) := mem_blk.mpr ⟨g, rfl, rfl⟩

theorem blk_subset_orbitF (A : Subgroup H) (x : α) (c : H ⧸ A) : blk A x c ⊆ orbitF H x := by
  intro y hy
  obtain ⟨g, -, hg⟩ := mem_blk.mp hy
  exact mem_orbitF.mpr ⟨g, hg⟩

theorem blk_disjoint {A : Subgroup H} {x : α} (hA : pstab H x ≤ A) {c c' : H ⧸ A}
    (hcc : c ≠ c') : Disjoint (blk A x c) (blk A x c') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨g, rfl, hg⟩ := mem_blk.mp hy
  obtain ⟨g', rfl, hg'⟩ := mem_blk.mp hy'
  apply hcc
  rw [QuotientGroup.eq]
  apply hA
  rw [mem_pstab, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply,
    hg', ← hg]
  simp

/-- The normal core of `A` maps each block into itself. -/
theorem core_maps_blk {A : Subgroup H} {x : α} {k : H} (hk : k ∈ A.normalCore) (c : H ⧸ A)
    {y : α} (hy : y ∈ blk A x c) : (k : Equiv.Perm α) y ∈ blk A x c := by
  obtain ⟨g, rfl, rfl⟩ := mem_blk.mp hy
  refine mem_blk.mpr ⟨k * g, ?_, by simp⟩
  rw [QuotientGroup.eq]
  have := (A.normalCore.inv_mem hk) g⁻¹
  simpa [mul_assoc] using this

/-- All blocks have the size of the block of the identity coset. -/
theorem card_blk (A : Subgroup H) (x : α) (c : H ⧸ A) :
    (blk A x c).card = (blk A x (1 : H)).card := by
  symm
  refine Finset.card_bij (fun y _ => (c.out : Equiv.Perm α) y) (fun y hy => ?_)
    (fun y _ y' _ h => (c.out : Equiv.Perm α).injective h) (fun z hz => ?_)
  · obtain ⟨g, hg, rfl⟩ := mem_blk.mp hy
    refine mem_blk.mpr ⟨c.out * g, ?_, by simp⟩
    have hgA : g ∈ A := by
      have := QuotientGroup.eq.mp hg
      simpa using this
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hgA
  · obtain ⟨g, hg, rfl⟩ := mem_blk.mp hz
    have hcg : ((c.out : H) : H ⧸ A) = (g : H ⧸ A) := by rw [QuotientGroup.out_eq', hg]
    have hh : (c.out)⁻¹ * g ∈ A := QuotientGroup.eq.mp hcg
    refine ⟨(((c.out)⁻¹ * g : H) : Equiv.Perm α) x,
      mem_blk.mpr ⟨(c.out)⁻¹ * g, ?_, rfl⟩, ?_⟩
    · rw [QuotientGroup.eq, mul_one]; exact A.inv_mem hh
    · simp

/-- Block size of `A`: the size of the `A`-orbit of `x`. -/
noncomputable def sz (A : Subgroup H) (x : α) : ℕ := (blk A x (1 : H)).card

open Classical in
theorem orbitF_eq_biUnion (A : Subgroup H) (x : α) :
    orbitF H x = Finset.univ.biUnion (blk A x) := by
  ext y
  rw [Finset.mem_biUnion]
  constructor
  · intro hy
    obtain ⟨g, rfl⟩ := mem_orbitF.mp hy
    exact ⟨g, Finset.mem_univ _, mem_blk_mk A x g⟩
  · rintro ⟨c, -, hc⟩
    exact blk_subset_orbitF A x c hc

open Classical in
theorem card_orbitF {A : Subgroup H} {x : α} (hA : pstab H x ≤ A) :
    (orbitF H x).card = A.index * sz A x := by
  rw [orbitF_eq_biUnion A x, Finset.card_biUnion (fun c _ c' _ h => blk_disjoint hA h)]
  simp_rw [card_blk A x]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sz, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]

theorem sz_pstab (x : α) : sz (pstab H x) x = 1 := by
  rw [sz, Finset.card_eq_one]
  refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_blk.mpr ⟨1, rfl, rfl⟩, fun y hy => ?_⟩⟩
  obtain ⟨g, hg, rfl⟩ := mem_blk.mp hy
  have : g ∈ pstab H x := by
    have := QuotientGroup.eq.mp hg
    simpa using this
  exact this

theorem sz_mul {A B : Subgroup H} {x : α} (hA : pstab H x ≤ A) (hAB : A ≤ B) :
    sz B x = A.relIndex B * sz A x := by
  have h1 := card_orbitF hA
  have h2 := card_orbitF (hA.trans hAB)
  have h3 := Subgroup.relIndex_mul_index hAB
  have hpos : 0 < B.index := Subgroup.index_pos
  rw [← h3, h2] at h1
  rw [mul_comm (A.relIndex B), mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

theorem sz_top (x : α) : sz (⊤ : Subgroup H) x = (orbitF H x).card := by
  rw [card_orbitF (le_top : pstab H x ≤ ⊤), Subgroup.index_top, one_mul]

/-- A covering pair gives a maximal subgroup. -/
theorem isCoatom_subgroupOf {A₁ A₂ : Subgroup H} (h12 : A₁ ≤ A₂) (hne : A₁ ≠ A₂)
    (hcov : ∀ B : Subgroup H, A₁ ≤ B → B ≤ A₂ → B = A₁ ∨ B = A₂) :
    IsCoatom (A₁.subgroupOf A₂) := by
  refine ⟨fun h => hne (le_antisymm h12 ((Subgroup.subgroupOf_eq_top).mp h)), fun Z hZ => ?_⟩
  have hmap : (A₁.subgroupOf A₂).map A₂.subtype = A₁ := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr h12]
  have hZZ : (Z.map A₂.subtype).subgroupOf A₂ = Z :=
    Subgroup.comap_map_eq_self_of_injective A₂.subtype_injective Z
  have hle : A₁ ≤ Z.map A₂.subtype := hmap ▸ Subgroup.map_mono hZ.le
  rcases hcov _ hle (Subgroup.map_subtype_le Z) with h | h
  · exfalso
    apply hZ.ne
    rw [← hZZ, h]
  · rw [← hZZ, h, Subgroup.subgroupOf_self]

/-- Walk up minimal overgroups from `A` to the first block size at least `D`. -/
theorem exists_cover_chain (x : α) (D : ℕ) (hD : D ≤ (orbitF H x).card) :
    ∀ A : Subgroup H, pstab H x ≤ A → sz A x < D →
      ∃ A₁ A₂ : Subgroup H, A ≤ A₁ ∧ A₁ ≤ A₂ ∧ A₁ ≠ A₂ ∧
        (∀ B : Subgroup H, A₁ ≤ B → B ≤ A₂ → B = A₁ ∨ B = A₂) ∧
        sz A₁ x < D ∧ D ≤ sz A₂ x := by
  intro A
  induction hn : A.index using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro hA hsz
    have hAtop : A ≠ ⊤ := by
      rintro rfl
      rw [sz_top] at hsz
      omega
    -- a minimal proper overgroup of `A`
    classical
    have hex : ∃ k, ∃ B : Subgroup H, A < B ∧ Nat.card B = k :=
      ⟨_, ⊤, lt_top_iff_ne_top.mpr hAtop, rfl⟩
    set k := Nat.find hex with hk
    obtain ⟨B, hAB, hBk⟩ := Nat.find_spec hex
    have hmin : ∀ B' : Subgroup H, A < B' → Nat.card B ≤ Nat.card B' := by
      intro B' hB'
      rw [hBk]
      exact Nat.find_min' hex ⟨B', hB', rfl⟩
    have hcov : ∀ C : Subgroup H, A ≤ C → C ≤ B → C = A ∨ C = B := by
      intro C hAC hCB
      by_cases hCA : C = A
      · exact Or.inl hCA
      · right
        have hAC' : A < C := lt_of_le_of_ne hAC (Ne.symm hCA)
        have h1 := hmin C hAC'
        have h2 : Nat.card C ≤ Nat.card B := Subgroup.card_le_of_le hCB
        exact Subgroup.eq_of_le_of_card_ge hCB (by omega)
    by_cases hB : D ≤ sz B x
    · exact ⟨A, B, le_rfl, hAB.le, hAB.ne, hcov, hsz, hB⟩
    · push_neg at hB
      have hlt : B.index < n := by
        rw [← hn]
        exact Subgroup.index_strictAnti hAB
      obtain ⟨A₁, A₂, h1, h2, h3, h4, h5, h6⟩ :=
        ih B.index hlt B rfl (hA.trans hAB.le) hB
      exact ⟨A₁, A₂, hAB.le.trans h1, h2, h3, h4, h5, h6⟩

section Codes

variable (v : α → Bool)

/-- `|vH| ≤ [H : K] |vK|` for `K ≤ H`. -/
theorem card_orb_le_index_mul (K : Subgroup H) :
    (orb v H).card ≤ K.index * (orb v (K.map H.subtype)).card := by
  have h := card_orb_le_relIndex_mul v (Subgroup.map_subtype_le K)
  have hri : (K.map H.subtype).relIndex H = K.index := by
    rw [Subgroup.relIndex]
    congr 1
    exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective K
  rwa [hri] at h

/-- Words of `vK` have the weights of `v` on every set that `K` maps into itself. -/
theorem wt_of_mem_orb {K : Subgroup H} {β : Finset α}
    (hβ : ∀ k ∈ K, ∀ y ∈ β, (k : Equiv.Perm α) y ∈ β) {w : α → Bool}
    (hw : w ∈ orb v (K.map H.subtype)) : wt β w = wt β v := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hw
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hσ
  exact wt_comp_of_maps β v _ (hβ k hk)

end Codes

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
