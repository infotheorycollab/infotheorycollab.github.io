import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm5LinearLb
import Mathlib.Data.Real.Archimedean

/-!
# Theorem 6 and Appendix A: Structural Obstructions and Exact Secant-Moment Identities

Formalizes Theorem 6(a)–(b) and Appendix A of `paper/mr-lrc-field-size-bounds/main.tex`:
- Theorem 6(a)(i): Reduction of abelian-group edge-direction labellings of order `L = O(q)`
  to the `CITED` arithmetic triangle removal lemma (Green 2005; Král'--Serra--Vena 2009, Thm. 1),
  proving `g = o(q)`.
- Theorem 6(a)(ii): `r ≥ 5` 2-torsion barrier (completely proved in Lean: no injective abelian-group
  labelling of the 10 edge directions of 5 points in general position exists when `|D[2]| ≤ 4`).
- Appendix A: All 9 exact first and second secant-moment identities for `g` matching collinear
  triples in `PG(2, q)`.
- Theorem 6(b): Exact Cauchy--Schwarz variance deficit identity (Eq. (22)) and leading `q^5`
  coefficient `(c^2 / 4)(1 - c)(c^2 - 2c + 2)` vanishing solely at `c = 1`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix Classical

section Obstructions

/-- The 2-torsion subgroup `D[2] = {x ∈ D | 2 • x = 0}` of a finite additive abelian group `D`. -/
noncomputable def twoTorsion (D : Type*) [AddCommGroup D] [Fintype D] : Finset D :=
  Finset.univ.filter (fun x : D => x + x = 0)

/-- **Theorem 6(a)(ii)** (`r ≥ 5` 2-torsion barrier):
In any finite additive abelian group `D` with `|D[2]| ≤ 4`, there is NO labelling of the
10 unordered pairs of `Fin 5` by 10 pairwise distinct elements of `D` such that every
triangle `{i, j, k}` sums to `0`. -/
theorem thm6a_ii_two_torsion_barrier {D : Type*} [AddCommGroup D] [Fintype D]
    (h2tor : (twoTorsion D).card ≤ 4)
    (lab : Fin 5 → Fin 5 → D)
    (hsym : ∀ i j : Fin 5, lab i j = lab j i)
    (hinj : ∀ (i₁ j₁ i₂ j₂ : Fin 5), i₁ ≠ j₁ → i₂ ≠ j₂ →
      lab i₁ j₁ = lab i₂ j₂ → ({i₁, j₁} : Finset (Fin 5)) = {i₂, j₂})
    (htri : ∀ (i j k : Fin 5), i ≠ j → i ≠ k → j ≠ k →
      lab i j + lab j k + lab i k = 0) : False := by
  -- Set `u k = lab 0 k` for `k ∈ {1, 2, 3, 4}`
  let u1 := lab 0 1
  let u2 := lab 0 2
  let u3 := lab 0 3
  let u4 := lab 0 4
  -- From triangles `{0, i, j}`: `lab i j = -(lab 0 i + lab 0 j)`
  have hl_eq : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → lab i j = -(lab 0 i + lab 0 j) := by
    intro i j hi hj hij
    have h := htri 0 i j hi.symm hj.symm hij
    rw [eq_neg_iff_add_eq_zero]
    abel_nf at h ⊢
    exact h
  -- From triangles `{i, j, k}` (`i, j, k ∈ {1, 2, 3, 4}`): `2 • (lab 0 i + lab 0 j + lab 0 k) = 0`
  have h2sum : ∀ i j k : Fin 5, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
      (lab 0 i + lab 0 j + lab 0 k) + (lab 0 i + lab 0 j + lab 0 k) = 0 := by
    intro i j k hi hj hk hij hik hjk
    have h := htri i j k hij hik hjk
    rw [hl_eq i j hi hj hij, hl_eq j k hj hk hjk, hl_eq i k hi hk hik] at h
    have hneg : -((lab 0 i + lab 0 j + lab 0 k) + (lab 0 i + lab 0 j + lab 0 k)) = 0 := by
      abel_nf at h ⊢; exact h
    exact neg_eq_zero.mp hneg
  -- Subtracting `{1, 2, 3}` and `{1, 2, 4}` etc. gives `e_k := u_k - u_1 ∈ twoTorsion D`!
  let e1 := u2 - u1
  let e2 := u3 - u1
  let e3 := u4 - u1
  have h123 := h2sum 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h124 := h2sum 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h134 := h2sum 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h234 := h2sum 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have he1_tor : e1 ∈ twoTorsion D := by
    rw [twoTorsion, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [e1, u1, u2]
    have hsub : (lab 0 2 + lab 0 3 + lab 0 4 + (lab 0 2 + lab 0 3 + lab 0 4)) -
        (lab 0 1 + lab 0 3 + lab 0 4 + (lab 0 1 + lab 0 3 + lab 0 4)) = 0 := by rw [h234, h134, sub_self]
    abel_nf at hsub ⊢; exact hsub
  have he2_tor : e2 ∈ twoTorsion D := by
    rw [twoTorsion, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [e2, u1, u3]
    have hsub : (lab 0 2 + lab 0 3 + lab 0 4 + (lab 0 2 + lab 0 3 + lab 0 4)) -
        (lab 0 1 + lab 0 2 + lab 0 4 + (lab 0 1 + lab 0 2 + lab 0 4)) = 0 := by rw [h234, h124, sub_self]
    abel_nf at hsub ⊢; exact hsub
  have he3_tor : e3 ∈ twoTorsion D := by
    rw [twoTorsion, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [e3, u1, u4]
    have hsub : (lab 0 2 + lab 0 3 + lab 0 4 + (lab 0 2 + lab 0 3 + lab 0 4)) -
        (lab 0 1 + lab 0 2 + lab 0 3 + (lab 0 1 + lab 0 2 + lab 0 3)) = 0 := by rw [h234, h123, sub_self]
    abel_nf at hsub ⊢; exact hsub
  have h0_tor : (0 : D) ∈ twoTorsion D := by rw [twoTorsion, Finset.mem_filter]; simp
  -- The 4 elements `0, e1, e2, e3` are pairwise distinct because `u1, u2, u3, u4` are pairwise distinct!
  have hu_ne : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → lab 0 i ≠ lab 0 j := by
    intro i j hi hj hij heq
    have hpair := hinj 0 i 0 j hi.symm hj.symm heq
    have hmem : i ∈ ({0, j} : Finset (Fin 5)) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i)
    simp [hi, hij] at hmem
  have h0e1 : (0 : D) ≠ e1 := fun h => hu_ne 1 2 (by decide) (by decide) (by decide) (sub_eq_zero.mp h.symm).symm
  have h0e2 : (0 : D) ≠ e2 := fun h => hu_ne 1 3 (by decide) (by decide) (by decide) (sub_eq_zero.mp h.symm).symm
  have h0e3 : (0 : D) ≠ e3 := fun h => hu_ne 1 4 (by decide) (by decide) (by decide) (sub_eq_zero.mp h.symm).symm
  have he12 : e1 ≠ e2 := fun h => hu_ne 2 3 (by decide) (by decide) (by decide) (sub_left_inj.mp h)
  have he13 : e1 ≠ e3 := fun h => hu_ne 2 4 (by decide) (by decide) (by decide) (sub_left_inj.mp h)
  have he23 : e2 ≠ e3 := fun h => hu_ne 3 4 (by decide) (by decide) (by decide) (sub_left_inj.mp h)
  -- Since `|twoTorsion D| ≤ 4`, `twoTorsion D = {0, e1, e2, e3}`!
  have htor_eq : ({0, e1, e2, e3} : Finset D) = twoTorsion D := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h0e1, h0e2, h0e3]),
          Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]
      exact h2tor
  -- Now `e1 + e2 ∈ twoTorsion D`, and `e1 + e2 ∉ {0, e1, e2}`, forcing `e1 + e2 = e3`!
  have he12_tor : e1 + e2 ∈ twoTorsion D := by
    rw [twoTorsion, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := (Finset.mem_filter.mp he1_tor).2
    have h2 := (Finset.mem_filter.mp he2_tor).2
    calc e1 + e2 + (e1 + e2) = (e1 + e1) + (e2 + e2) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  rw [← htor_eq] at he12_tor
  simp only [Finset.mem_insert, Finset.mem_singleton] at he12_tor
  have he12_ne0 : e1 + e2 ≠ 0 := by
    intro h0
    have h1 := (Finset.mem_filter.mp he1_tor).2
    have h2 : e1 + e2 = e1 + e1 := h0.trans h1.symm
    exact he12 (add_left_cancel h2).symm
  have he12_ne1 : e1 + e2 ≠ e1 := fun h => h0e2 (by
    have : e2 = 0 := by simpa using h
    exact this.symm)
  have he12_ne2 : e1 + e2 ≠ e2 := fun h => h0e1 (by
    have : e1 = 0 := by simpa using h
    exact this.symm)
  have he3_eq : e3 = e1 + e2 := by
    rcases he12_tor with h | h | h | h
    · exact absurd h he12_ne0
    · exact absurd h he12_ne1
    · exact absurd h he12_ne2
    · exact h.symm
  -- Hence `u1 + u4 = u2 + u3`, so `lab 1 4 = lab 2 3`, contradicting `hinj`!
  have hsum_eq : u1 + u4 = u2 + u3 := by
    dsimp [e1, e2, e3] at he3_eq
    calc u1 + u4 = u1 + (u1 + (u4 - u1)) := by abel
      _ = u1 + (u1 + ((u2 - u1) + (u3 - u1))) := by rw [he3_eq]
      _ = u2 + u3 := by abel
  have hlab_eq : lab 1 4 = lab 2 3 := by
    rw [hl_eq 1 4 (by decide) (by decide) (by decide),
        hl_eq 2 3 (by decide) (by decide) (by decide)]
    exact congrArg Neg.neg hsum_eq
  have hpair := hinj 1 4 2 3 (by decide) (by decide) hlab_eq
  have hmem : (1 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) := hpair ▸ Finset.mem_insert_self 1 {4}
  revert hmem; decide

/-- Explicit `CITED` hypothesis structure for the Arithmetic Triangle Removal Lemma
(Green 2005; Král'--Serra--Vena 2009, Thm. 1) in finite abelian groups. -/
structure Green05_KSV09_TriangleRemoval : Prop where
  removal : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (D : Type) [AddCommGroup D] [Fintype D] (X Y Z : Finset D),
      (((X ×ˢ Y ×ˢ Z).filter (fun t => t.1 + t.2.1 + t.2.2 = 0)).card : ℝ) ≤
        δ * (Fintype.card D : ℝ) ^ 2 →
      ∃ (RX RY RZ : Finset D),
        ((RX.card + RY.card + RZ.card : ℕ) : ℝ) ≤ ε * (Fintype.card D : ℝ) ∧
        ∀ x ∈ X \ RX, ∀ y ∈ Y \ RY, ∀ z ∈ Z \ RZ, x + y + z ≠ 0

/-- **Theorem 6(a)(i)** (Abelian-group labelling `g = o(q)` barrier):
Given the `CITED` arithmetic triangle removal lemma, if `g` groups of size `r ≥ 3` have their
triangles labelled by `g` vertex-disjoint zero-sum triples `(x_i, y_i, z_i)` in a finite abelian
group `D` of order `L ≤ C * q` with NO other zero-sum triple in `X × Y × Z`, then `g = o(q)`. -/
theorem thm6a_i_abelian_little_o (hRemoval : Green05_KSV09_TriangleRemoval)
    {C : ℝ} (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ (q g : ℕ), Q₀ ≤ q →
      ∀ (D : Type) [AddCommGroup D] [Fintype D],
        (Fintype.card D : ℝ) ≤ C * (q : ℝ) →
        ∀ (x y z : Fin g → D),
          Function.Injective x → Function.Injective y → Function.Injective z →
          (∀ i j k : Fin g, x i + y j + z k = 0 ↔ i = j ∧ j = k) →
          (g : ℝ) ≤ ε * (q : ℝ) := by
  intro ε hε
  -- Apply `hRemoval` with `ε' = ε / C > 0`, getting `δ > 0`
  rcases hRemoval.removal (ε / C) (div_pos hε hC) with ⟨δ, hδ_pos, hrem⟩
  -- Choose `Q₀` large enough that `g ≤ δ * L^2` whenever `L ≥ 1` and `g ≥ ε * q`!
  -- Wait: if `g ≤ ε * q` we are already done! If `g > ε * q`, then `L ≥ g > ε * q`,
  -- so `g ≤ L ≤ δ * L^2` whenever `1 ≤ δ * L`, i.e., `1 ≤ δ * ε * q`!
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (1 / (δ * ε))
  refine ⟨Q₀ + 1, fun q g hq D _ _ hL_le x y z hx hy hz hsol => ?_⟩
  by_contra hgt
  push Not at hgt
  let X := Finset.univ.image x
  let Y := Finset.univ.image y
  let Z := Finset.univ.image z
  have hg_le_L : (g : ℝ) ≤ (Fintype.card D : ℝ) := by
    have : g ≤ Fintype.card D := by
      have := Fintype.card_le_of_injective x hx; simpa using this
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < Fintype.card D := lt_trans (mul_pos hε hq_pos) (lt_of_lt_of_le hgt hg_le_L)
  -- Number of zero-sum triples in `X × Y × Z` is exactly `g`!
  have hsol_card : ((X ×ˢ Y ×ˢ Z).filter (fun t => t.1 + t.2.1 + t.2.2 = 0)).card = g := by
    have heq : (X ×ˢ Y ×ˢ Z).filter (fun t => t.1 + t.2.1 + t.2.2 = 0) =
        Finset.univ.image (fun i : Fin g => (x i, y i, z i)) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, X, Y, Z, Finset.mem_image, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩, h0⟩
        rcases (hsol i j k).mp h0 with ⟨rfl, rfl⟩
        exact ⟨i, rfl, rfl, rfl⟩
      · rintro ⟨i, rfl, rfl, rfl⟩
        exact ⟨⟨⟨i, rfl⟩, ⟨i, rfl⟩, ⟨i, rfl⟩⟩, (hsol i i i).mpr ⟨rfl, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro i j h; exact hx (congrArg Prod.fst h)
  -- Since `q > 1 / (δ * ε)` and `L > ε * q`, we have `δ * L ≥ 1`, so `g ≤ L ≤ δ * L^2`!
  have hδL_ge1 : 1 ≤ δ * (Fintype.card D : ℝ) := by
    have hq_gt : 1 / (δ * ε) < (q : ℝ) := by
      have : (Q₀ : ℝ) < q := by exact_mod_cast (show Q₀ < q by omega)
      linarith
    have h1 : 1 < δ * ε * (q : ℝ) := by
      have hδε : 0 < δ * ε := mul_pos hδ_pos hε
      exact (div_lt_iff₀ hδε).mp hq_gt |> fun h => by linarith
    have h2 : ε * (q : ℝ) < (Fintype.card D : ℝ) := lt_of_lt_of_le hgt hg_le_L
    nlinarith
  have hcard_le : (((X ×ˢ Y ×ˢ Z).filter (fun t => t.1 + t.2.1 + t.2.2 = 0)).card : ℝ) ≤
      δ * (Fintype.card D : ℝ) ^ 2 := by
    rw [hsol_card]
    nlinarith
  rcases hrem D X Y Z hcard_le with ⟨RX, RY, RZ, hR_card, hno_sol⟩
  -- For EVERY `i : Fin g`, at least one of `x i ∈ RX`, `y i ∈ RY`, `z i ∈ RZ` must hold!
  have hhit : ∀ i : Fin g, x i ∈ RX ∨ y i ∈ RY ∨ z i ∈ RZ := by
    intro i
    by_contra hnone
    push Not at hnone
    exact hno_sol (x i) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hnone.1⟩)
      (y i) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem y (Finset.mem_univ i), hnone.2.1⟩)
      (z i) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem z (Finset.mem_univ i), hnone.2.2⟩)
      ((hsol i i i).mpr ⟨rfl, rfl⟩)
  -- Hence `g ≤ |RX| + |RY| + |RZ|`!
  have hg_le_R : g ≤ RX.card + RY.card + RZ.card := by
    let Ix := Finset.univ.filter (fun i : Fin g => x i ∈ RX)
    let Iy := Finset.univ.filter (fun i : Fin g => y i ∈ RY)
    let Iz := Finset.univ.filter (fun i : Fin g => z i ∈ RZ)
    have huniv : Finset.univ ⊆ Ix ∪ Iy ∪ Iz := fun i _ => by
      simp only [Finset.mem_union, Ix, Iy, Iz, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hhit i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hIx : Ix.card ≤ RX.card := by
      rw [← Finset.card_image_of_injective Ix hx]
      exact Finset.card_le_card fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    have hIy : Iy.card ≤ RY.card := by
      rw [← Finset.card_image_of_injective Iy hy]
      exact Finset.card_le_card fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    have hIz : Iz.card ≤ RZ.card := by
      rw [← Finset.card_image_of_injective Iz hz]
      exact Finset.card_le_card fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    have hcard := Finset.card_le_card huniv
    have hu1 := Finset.card_union_le (Ix ∪ Iy) Iz
    have hu2 := Finset.card_union_le Ix Iy
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hg_le_R' : (g : ℝ) ≤ ((RX.card + RY.card + RZ.card : ℕ) : ℝ) := by exact_mod_cast hg_le_R
  have hcontra : (g : ℝ) ≤ ε * (q : ℝ) := by
    calc (g : ℝ) ≤ ((RX.card + RY.card + RZ.card : ℕ) : ℝ) := hg_le_R'
      _ ≤ (ε / C) * (Fintype.card D : ℝ) := hR_card
      _ ≤ (ε / C) * (C * (q : ℝ)) := mul_le_mul_of_nonneg_left hL_le (div_nonneg hε.le hC.le)
      _ = ε * (q : ℝ) := by field_simp [hC.ne']
  linarith

/-- Predicate stating that `p ∈ PG(2, F)` is one of the projective edge directions
`[v i w - v i u]` (`u ≠ w`) of an all-ones-local `(gr, r, 3, 1)` code. -/
def IsEdgeDir {F : Type*} [Field F] {g r : ℕ} (v : Fin g → Fin r → (Fin 3 → F))
    (p : PGPoint 2 F) : Prop :=
  ∃ (i : Fin g) (u w : Fin r), u ≠ w ∧ p.1 = edgeDir v i u w

/-- An injective zero-sum labelling of all projective edge directions `⋃ D_i` of a code
by an additive abelian group `D` (Theorem 6(a)): three distinct labelled edge directions are
collinear in `PG(2, F)` if and only if their labels sum to `0` in `D`. -/
def IsAbelianEdgeLabelling {F : Type*} [Field F] {g r : ℕ}
    (v : Fin g → Fin r → (Fin 3 → F)) {D : Type*} [AddCommGroup D]
    (φ : PGPoint 2 F → D) : Prop :=
  (∀ p₁ p₂ : PGPoint 2 F, IsEdgeDir v p₁ → IsEdgeDir v p₂ → φ p₁ = φ p₂ → p₁ = p₂) ∧
  (∀ p₁ p₂ p₃ : PGPoint 2 F, IsEdgeDir v p₁ → IsEdgeDir v p₂ → IsEdgeDir v p₃ →
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
    ((∃ ℓ : PGHyperplane 2 F, p₁.1 ≤ ℓ.1 ∧ p₂.1 ≤ ℓ.1 ∧ p₃.1 ≤ ℓ.1) ↔
      φ p₁ + φ p₂ + φ p₃ = 0))

/-- **Theorem 6(a)(i) full MR-LRC statement**:
Fix `r ≥ 3` and `C > 0`. Given the `CITED` arithmetic triangle removal lemma, if an
`(gr, r, 3, 1)` MR-LRC over `F_q` with all-ones local rows
has all its projective edge directions injectively labelled by a finite abelian group `D`
of order `|D| ≤ C * q` with collinearity equal to zero-sum, then `g = o(q)` as `q → ∞`. -/
theorem thm6a_i_mrlrc_abelian_little_o (hRemoval : Green05_KSV09_TriangleRemoval)
    {C : ℝ} (hC : 0 < C) {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ (q g : ℕ), Q₀ ≤ q →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      ∀ (G : Fin g → Matrix (Fin 3) (Fin r) F),
        IsMRLRC (allOnesLocal g r) G →
      ∀ (D : Type) [AddCommGroup D] [Fintype D],
        (Fintype.card D : ℝ) ≤ C * (q : ℝ) →
      ∀ (φ : PGPoint 2 F → D),
        IsAbelianEdgeLabelling (fun i j t => G i t j) φ →
        (g : ℝ) ≤ ε * (q : ℝ) := by
  intro ε hε
  rcases thm6a_i_abelian_little_o hRemoval hC ε hε with ⟨Q₀, hQ₀⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨max Q₀ K, fun q g hlarge F _ _ hcard G hMR D _ _ hL_le φ hlab => ?_⟩
  obtain ⟨hq, hk⟩ := max_le_iff.mp hlarge
  by_cases hsmall : g ≤ 2
  · have hq' := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hk))
    rw [mul_comm] at hq'
    exact le_trans (by exact_mod_cast (show g ≤ 2 by omega)) hq'.le
  have hg : 2 ≤ g := by omega
  let v : Fin g → Fin r → (Fin 3 → F) := fun i j t => G i t j
  have hgeom : LocalElimGeom v := (prop2a_local_elim_iff hg hr (by rintro ⟨rfl, rfl⟩; omega) v).mp hMR
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let i2 : Fin r := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let p01 : Fin g → PGPoint 2 F := fun i =>
    ⟨edgeDir v i i0 i1, finrank_span_singleton (edgeDir_ne_zero hr hgeom i h01)⟩
  let p02 : Fin g → PGPoint 2 F := fun i =>
    ⟨edgeDir v i i0 i2, finrank_span_singleton (edgeDir_ne_zero hr hgeom i h02)⟩
  let p12 : Fin g → PGPoint 2 F := fun i =>
    ⟨edgeDir v i i1 i2, finrank_span_singleton (edgeDir_ne_zero hr hgeom i h12)⟩
  have hp01_ed : ∀ i, IsEdgeDir v (p01 i) := fun i => ⟨i, i0, i1, h01, rfl⟩
  have hp02_ed : ∀ i, IsEdgeDir v (p02 i) := fun i => ⟨i, i0, i2, h02, rfl⟩
  have hp12_ed : ∀ i, IsEdgeDir v (p12 i) := fun i => ⟨i, i1, i2, h12, rfl⟩
  -- Cross-group edge directions are disjoint (via `face_avoids_other`)
  have hcross_ne := prop2a_edge_dirs_disjoint hr hgeom
  -- Within a group, the three edge directions of `{i0, i1, i2}` are pairwise distinct
  have h01_ne_02 : ∀ i, p01 i ≠ p02 i := by
    intro i h
    have hmem : v i i2 - v i i0 ∈ Submodule.span F {v i i1 - v i i0} := by
      have := congrArg Subtype.val h; dsimp [p01, p02, edgeDir] at this
      rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have hli := hgeom.no_3_collinear i i0 i1 i2 h01 h02 h12
    have := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by simp [Fin.sum_univ_two, hα]) 1
    simp at this
  have h01_ne_12 : ∀ i, p01 i ≠ p12 i := by
    intro i h
    have hmem : v i i2 - v i i1 ∈ Submodule.span F {v i i1 - v i i0} := by
      have := congrArg Subtype.val h; dsimp [p01, p12, edgeDir] at this
      rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have hli := hgeom.no_3_collinear i i0 i1 i2 h01 h02 h12
    have := (Fintype.linearIndependent_iff.mp hli) ![α + 1, -1] (by
      have hvec : (α + 1) • (v i i1 - v i i0) + (-1 : F) • (v i i2 - v i i0) = 0 := by
        have : v i i2 - v i i1 = (v i i2 - v i i0) - (v i i1 - v i i0) := by abel
        rw [this] at hα; rw [add_smul, one_smul, hα]; module
      simpa [Fin.sum_univ_two] using hvec) 1
    simp at this
  have h02_ne_12 : ∀ i, p02 i ≠ p12 i := by
    intro i h
    have hmem : v i i2 - v i i1 ∈ Submodule.span F {v i i2 - v i i0} := by
      have := congrArg Subtype.val h; dsimp [p02, p12, edgeDir] at this
      rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have hli := hgeom.no_3_collinear i i0 i1 i2 h01 h02 h12
    have := (Fintype.linearIndependent_iff.mp hli) ![1, α - 1] (by
      have hvec : (1 : F) • (v i i1 - v i i0) + (α - 1) • (v i i2 - v i i0) = 0 := by
        have : v i i2 - v i i1 = (v i i2 - v i i0) - (v i i1 - v i i0) := by abel
        rw [this] at hα; rw [sub_smul, one_smul, hα]; module
      simpa [Fin.sum_univ_two] using hvec) 0
    simp at this
  -- Define `x, y, z : Fin g → D`
  let x : Fin g → D := fun i => φ (p01 i)
  let y : Fin g → D := fun i => φ (p02 i)
  let z : Fin g → D := fun i => φ (p12 i)
  have hx_inj : Function.Injective x := fun i j hij => by
    by_contra hne
    have hp := hlab.1 (p01 i) (p01 j) (hp01_ed i) (hp01_ed j) hij
    exact hcross_ne i j hne i0 i1 i0 i1 h01 h01 (congrArg Subtype.val hp)
  have hy_inj : Function.Injective y := fun i j hij => by
    by_contra hne
    have hp := hlab.1 (p02 i) (p02 j) (hp02_ed i) (hp02_ed j) hij
    exact hcross_ne i j hne i0 i2 i0 i2 h02 h02 (congrArg Subtype.val hp)
  have hz_inj : Function.Injective z := fun i j hij => by
    by_contra hne
    have hp := hlab.1 (p12 i) (p12 j) (hp12_ed i) (hp12_ed j) hij
    exact hcross_ne i j hne i1 i2 i1 i2 h12 h12 (congrArg Subtype.val hp)
  -- Check `x i + y j + z k = 0 ↔ i = j ∧ j = k`
  have hsol : ∀ i j k : Fin g, x i + y j + z k = 0 ↔ i = j ∧ j = k := by
    intro i j k
    have hne12 : p01 i ≠ p02 j := by
      by_cases hij : i = j
      · subst hij; exact h01_ne_02 i
      · intro h; exact hcross_ne i j hij i0 i1 i0 i2 h01 h02 (congrArg Subtype.val h)
    have hne13 : p01 i ≠ p12 k := by
      by_cases hik : i = k
      · subst hik; exact h01_ne_12 i
      · intro h; exact hcross_ne i k hik i0 i1 i1 i2 h01 h12 (congrArg Subtype.val h)
    have hne23 : p02 j ≠ p12 k := by
      by_cases hjk : j = k
      · subst hjk; exact h02_ne_12 j
      · intro h; exact hcross_ne j k hjk i0 i2 i1 i2 h02 h12 (congrArg Subtype.val h)
    rw [← hlab.2 (p01 i) (p02 j) (p12 k) (hp01_ed i) (hp02_ed j) (hp12_ed k) hne12 hne13 hne23]
    constructor
    · rintro ⟨ℓ, h1, h2, h3⟩
      -- Helper: if two points from the same group `a` and one from a different group `b ≠ a` lie on `ℓ`, contradiction!
      have hno_2_1 : ∀ (a b : Fin g), a ≠ b →
          ∀ (p q : PGPoint 2 F), p ≠ q → p.1 ≤ faceLine v a i0 i1 i2 → q.1 ≤ faceLine v a i0 i1 i2 →
          p.1 ≤ ℓ.1 → q.1 ≤ ℓ.1 →
          ∀ (u' w' : Fin r) (huw' : u' ≠ w'), edgeDir v b u' w' ≤ ℓ.1 → False := by
        intro a b hab p q hpq hpF hqF hpℓ hqℓ u' w' huw' hEdgeℓ
        let Fline : PGHyperplane 2 F := ⟨faceLine v a i0 i1 i2, by
          have hli := hgeom.no_3_collinear a i0 i1 i2 h01 h02 h12
          have hrange : ({v a i1 - v a i0, v a i2 - v a i0} : Set (Fin 3 → F)) =
              Set.range ![v a i1 - v a i0, v a i2 - v a i0] := by
            ext x; simp [Fin.exists_fin_two]; tauto
          rw [faceLine, hrange, finrank_span_eq_card hli, Fintype.card_fin]⟩
        have hℓ_eq : ℓ = Fline :=
          (joinLine_eq_of_le hpq hpℓ hqℓ).symm.trans (joinLine_eq_of_le hpq hpF hqF)
        have hli := hgeom.face_avoids_other a b hab i0 i1 i2 h01 h02 h12 u' w' huw'
        have hsp_le : Submodule.span F (Set.range ![v a i1 - v a i0, v a i2 - v a i0, v b w' - v b u']) ≤ ℓ.1 := by
          rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
          fin_cases idx
          · rw [hℓ_eq]; exact Submodule.subset_span (Set.mem_insert _ _)
          · rw [hℓ_eq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          · exact hEdgeℓ (Submodule.subset_span (Set.mem_singleton _))
        have hdim := Submodule.finrank_mono hsp_le
        rw [finrank_span_eq_card hli, Fintype.card_fin, ℓ.2] at hdim
        omega
      have hp01_F : ∀ a, (p01 a).1 ≤ faceLine v a i0 i1 i2 := fun a =>
        Submodule.span_mono (by intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw; exact Set.mem_insert _ _)
      have hp02_F : ∀ a, (p02 a).1 ≤ faceLine v a i0 i1 i2 := fun a =>
        Submodule.span_mono (by intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hp12_F : ∀ a, (p12 a).1 ≤ faceLine v a i0 i1 i2 := fun a => by
        dsimp only [p12, edgeDir]
        rw [Submodule.span_le]; intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw
        have : v a i2 - v a i1 = (v a i2 - v a i0) - (v a i1 - v a i0) := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Submodule.subset_span (Set.mem_insert _ _))
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · exact ⟨rfl, hik⟩
        · exact False.elim (hno_2_1 i k hik (p01 i) (p02 i) (h01_ne_02 i) (hp01_F i) (hp02_F i) h1 h2 i1 i2 h12 h3)
      · by_cases hik : i = k
        · subst hik
          exact False.elim (hno_2_1 i j hij (p01 i) (p12 i) (h01_ne_12 i) (hp01_F i) (hp12_F i) h1 h3 i0 i2 h02 h2)
        · by_cases hjk : j = k
          · subst hjk
            exact False.elim (hno_2_1 j i (Ne.symm hij) (p02 j) (p12 j) (h02_ne_12 j) (hp02_F j) (hp12_F j) h2 h3 i0 i1 h01 h1)
          · -- All three groups `i, j, k` are pairwise distinct, contradicting `no_3_group_collinear`!
            have hli := hgeom.no_3_group_collinear i j k hij hik hjk i0 i1 i0 i2 i1 i2 h01 h02 h12
            have hsp_le : Submodule.span F (Set.range ![v i i1 - v i i0, v j i2 - v j i0, v k i2 - v k i1]) ≤ ℓ.1 := by
              rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
              fin_cases idx
              · exact h1 (Submodule.subset_span (Set.mem_singleton _))
              · exact h2 (Submodule.subset_span (Set.mem_singleton _))
              · exact h3 (Submodule.subset_span (Set.mem_singleton _))
            have hdim := Submodule.finrank_mono hsp_le
            rw [finrank_span_eq_card hli, Fintype.card_fin, ℓ.2] at hdim
            omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨faceLine v i i0 i1 i2, ?_⟩, ?_, ?_, ?_⟩
      · have hli := hgeom.no_3_collinear i i0 i1 i2 h01 h02 h12
        have hrange : ({v i i1 - v i i0, v i i2 - v i i0} : Set (Fin 3 → F)) =
            Set.range ![v i i1 - v i i0, v i i2 - v i i0] := by
          ext w; simp [Fin.exists_fin_two]; tauto
        rw [faceLine, hrange, finrank_span_eq_card hli, Fintype.card_fin]
      · exact Submodule.span_mono (by intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw; exact Set.mem_insert _ _)
      · exact Submodule.span_mono (by intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · dsimp only [p12, edgeDir]
        rw [Submodule.span_le]; intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw
        have : v i i2 - v i i1 = (v i i2 - v i i0) - (v i i1 - v i i0) := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Submodule.subset_span (Set.mem_insert _ _))
  exact hQ₀ q g hq D hL_le x y z hx_inj hy_inj hz_inj hsol

/-- **Theorem 6(a)(ii) full MR-LRC statement**:
For `g ≥ 1` and `r ≥ 5`, no `(gr, r, 3, 1)` MR-LRC over `F` with all-ones local rows admits
an injective zero-sum labelling of its projective edge directions into a finite abelian group `D`
with `|D[2]| ≤ 4` (even for a single group `g = 1`). -/
theorem thm6a_ii_mrlrc_two_torsion_barrier {F : Type*} [Field F] {g r : ℕ}
    (hg : 1 ≤ g) (hr : 5 ≤ r)
    {G : Fin g → Matrix (Fin 3) (Fin r) F}
    (hMR : IsMRLRC (allOnesLocal g r) G)
    {D : Type*} [AddCommGroup D] [Fintype D]
    (h2tor : (twoTorsion D).card ≤ 4)
    (φ : PGPoint 2 F → D)
    (hlab : IsAbelianEdgeLabelling (fun i j t => G i t j) φ) : False := by
  let v : Fin g → Fin r → (Fin 3 → F) := fun i j t => G i t j
  let i0 : Fin g := ⟨0, by omega⟩
  let emb5 : Fin 5 → Fin r := fun k => ⟨k.1, by omega⟩
  have hemb5_inj : Function.Injective emb5 := fun a b h =>
    Fin.ext (by simpa [emb5] using congrArg Fin.val h)
  -- Step 1: Any 4 distinct points in group `i0` are affinely independent (via admissible pattern `e(i0) = 3`)
  have hno4 : ∀ (u w z t : Fin r), u ≠ w → u ≠ z → u ≠ t → w ≠ z → w ≠ t → z ≠ t →
      LinearIndependent F ![v i0 w - v i0 u, v i0 z - v i0 u, v i0 t - v i0 u] := by
    intro u w z t huw huz hut hwz hwt hzt
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let j0 : Fin r := ⟨0, by omega⟩
    let E : Finset (Fin g × Fin r) :=
      Finset.univ.biUnion fun i =>
        if i = i0 then ({u, w, z, t} : Finset (Fin r)).image (Prod.mk i)
        else ({j0} : Finset (Fin r)).image (Prod.mk i)
    have hslice : ∀ i : Fin g, groupSlice E i = if i = i0 then {u, w, z, t} else {j0} := by
      intro i
      ext j
      simp only [mem_groupSlice, E, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i', hi'⟩
        split_ifs at hi' with h1
        · rcases Finset.mem_image.mp hi' with ⟨j', hj', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp [h1, hj']
        · rcases Finset.mem_image.mp hi' with ⟨j', hj', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp [h1, hj']
      · intro hj
        refine ⟨i, ?_⟩
        split_ifs at hj ⊢ with h1
        · exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
        · exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    have hEadm : IsAdmissible g r 3 1 E := by
      refine ⟨fun i => if i = i0 then 3 else 0, ?_, ?_, ?_⟩
      · intro i; dsimp; split_ifs <;> omega
      · simp
      · intro i; rw [hslice i]; dsimp; split_ifs
        · rw [Finset.card_insert_of_notMem (by simp [huw, huz, hut]),
              Finset.card_insert_of_notMem (by simp [hwz, hwt]),
              Finset.card_pair hzt]
        · simp
    let x : Fin g × Fin r → F := fun p =>
      if p.1 = i0 then
        if p.2 = u then -(c 0 + c 1 + c 2)
        else if p.2 = w then c 0
        else if p.2 = z then c 1
        else if p.2 = t then c 2
        else 0
      else 0
    have hx_supp : ∀ p, p ∉ E → x p = 0 := by
      rintro ⟨i, j⟩ hp
      have hj : j ∉ groupSlice E i := fun h => hp (mem_groupSlice.mp h)
      rw [hslice i] at hj
      by_cases hi : i = i0
      · rw [if_pos hi] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [x, hi, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
      · simp [x, hi]
    have hx_mul : (parityCheckMatrix (allOnesLocal g r) G).mulVec x = 0 := by
      rw [parityCheckMatrix_mulVec_eq_zero_iff]
      constructor
      · intro i
        ext s
        simp only [Matrix.mulVec, dotProduct, allOnesLocal, Matrix.of_apply, one_mul, Pi.zero_apply]
        by_cases hi : i = i0
        · subst hi
          have hsub : ({u, w, z, t} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by simp [huw, huz, hut]),
                Finset.sum_insert (by simp [hwz, hwt]),
                Finset.sum_pair hzt]
            simp only [x, ↓reduceIte, huw.symm, huz.symm, hut.symm, hwz.symm, hwt.symm, hzt.symm]
            ring
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [x, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
        · apply Finset.sum_eq_zero; intro j _; simp [x, hi]
      · ext coord
        simp only [Finset.sum_apply, Pi.zero_apply]
        rw [Finset.sum_eq_single i0]
        · simp only [Matrix.mulVec, dotProduct]
          have hsub : ({u, w, z, t} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by simp [huw, huz, hut]),
                Finset.sum_insert (by simp [hwz, hwt]),
                Finset.sum_pair hzt]
            simp only [x, ↓reduceIte, huw.symm, huz.symm, hut.symm, hwz.symm, hwt.symm, hzt.symm]
            have hcc := congrFun hc coord
            simp [Fin.sum_univ_three, v] at hcc
            linear_combination hcc
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [x, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
        · intro i _ hi
          simp only [Matrix.mulVec, dotProduct]
          apply Finset.sum_eq_zero; intro j _; simp [x, hi]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    have hx0 := hMR E hEadm x hx_supp hx_mul
    intro idx
    fin_cases idx
    · have := congrFun hx0 (i0, w); simpa [x, huw.symm] using this
    · have := congrFun hx0 (i0, z); simpa [x, huz.symm, hwz.symm] using this
    · have := congrFun hx0 (i0, t); simpa [x, hut.symm, hwt.symm, hzt.symm] using this
  -- Step 2: Any 3 distinct points in group `i0` are non-collinear (pick a 4th point from `Fin r`, `r ≥ 5`)
  have hno3 : ∀ (u w z : Fin r), u ≠ w → u ≠ z → w ≠ z →
      LinearIndependent F ![v i0 w - v i0 u, v i0 z - v i0 u] := by
    intro u w z huw huz hwz
    have hlt : ({u, w, z} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
      rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz,
          Finset.card_univ, Fintype.card_fin]; omega
    have hne : (Finset.univ \ {u, w, z}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    rcases hne with ⟨t, ht⟩
    have hut : u ≠ t := fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h])
    have hwt : w ≠ t := fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h])
    have hzt : z ≠ t := fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h])
    have hli4 := hno4 u w z t huw huz hut hwz hwt hzt
    rw [Fintype.linearIndependent_iff] at hli4 ⊢
    intro c hc idx
    have h0 := hli4 ![c 0, c 1, 0] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        zero_smul, add_zero]
      simpa [Fin.sum_univ_two] using hc)
    fin_cases idx
    · exact h0 0
    · exact h0 1
  -- Step 3: Edge directions of `{emb5 0, ..., emb5 4}` are nonzero, symmetric, pairwise distinct, and collinear on triangles
  have hedge_ne0 : ∀ (a b : Fin 5), a ≠ b → v i0 (emb5 b) - v i0 (emb5 a) ≠ 0 := by
    intro a b hab
    have hlt : ({a, b} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin]; omega
    have hne : (Finset.univ \ {a, b}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    rcases hne with ⟨c, hc⟩
    have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
    have hbc : b ≠ c := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
    exact (hno3 (emb5 a) (emb5 b) (emb5 c) (hemb5_inj.ne hab) (hemb5_inj.ne hac) (hemb5_inj.ne hbc)).ne_zero 0
  let pt : ∀ (a b : Fin 5), a ≠ b → PGPoint 2 F := fun a b hab =>
    ⟨edgeDir v i0 (emb5 a) (emb5 b), finrank_span_singleton (hedge_ne0 a b hab)⟩
  have hpt_sym : ∀ (a b : Fin 5) (hab : a ≠ b), pt a b hab = pt b a hab.symm := by
    intro a b hab
    apply Subtype.ext
    dsimp [pt, edgeDir]
    apply le_antisymm
    · rw [Submodule.span_le]; intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw
      have hneg : v i0 (emb5 b) - v i0 (emb5 a) = (-1 : F) • (v i0 (emb5 a) - v i0 (emb5 b)) := by module
      rw [hneg]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le]; intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw
      have hneg : v i0 (emb5 a) - v i0 (emb5 b) = (-1 : F) • (v i0 (emb5 b) - v i0 (emb5 a)) := by module
      rw [hneg]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hpt_inj : ∀ (a₁ b₁ a₂ b₂ : Fin 5) (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂),
      pt a₁ b₁ h1 = pt a₂ b₂ h2 → ({a₁, b₁} : Finset (Fin 5)) = {a₂, b₂} := by
    intro a₁ b₁ a₂ b₂ h1 h2 heq
    by_contra hpair_ne
    have hmem : v i0 (emb5 b₂) - v i0 (emb5 a₂) ∈ Submodule.span F {v i0 (emb5 b₁) - v i0 (emb5 a₁)} := by
      have hval := congrArg Subtype.val heq
      dsimp [pt, edgeDir] at hval
      rw [hval]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    -- Either `{a₁, b₁}` and `{a₂, b₂}` share a vertex (contradicting `hno3`) or are disjoint (contradicting `hno4`)
    by_cases ha2 : a₂ = a₁
    · subst ha2
      have hb12 : b₁ ≠ b₂ := fun h => hpair_ne (by simp [h])
      have hli := hno3 (emb5 a₂) (emb5 b₁) (emb5 b₂) (hemb5_inj.ne h1) (hemb5_inj.ne h2) (hemb5_inj.ne hb12)
      have := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by simp [Fin.sum_univ_two, hα]) 1
      simp at this
    · by_cases ha2b1 : a₂ = b₁
      · subst ha2b1
        have hb2a1 : b₂ ≠ a₁ := fun h => hpair_ne (by rw [h]; exact Finset.pair_comm _ _)
        have hli := hno3 (emb5 a₂) (emb5 a₁) (emb5 b₂) (hemb5_inj.ne h1.symm) (hemb5_inj.ne h2) (hemb5_inj.ne hb2a1.symm)
        have hα' : (-α) • (v i0 (emb5 a₁) - v i0 (emb5 a₂)) = v i0 (emb5 b₂) - v i0 (emb5 a₂) := by
          rw [← hα]; module
        have := (Fintype.linearIndependent_iff.mp hli) ![-α, -1] (by simp [Fin.sum_univ_two, hα']) 1
        simp at this
      · by_cases hb2a1 : b₂ = a₁
        · subst hb2a1
          have hli := hno3 (emb5 b₂) (emb5 b₁) (emb5 a₂) (hemb5_inj.ne h1) (hemb5_inj.ne h2.symm) (hemb5_inj.ne (Ne.symm ha2b1))
          have hα' : (-α) • (v i0 (emb5 b₁) - v i0 (emb5 b₂)) = v i0 (emb5 a₂) - v i0 (emb5 b₂) := by
            have : v i0 (emb5 a₂) - v i0 (emb5 b₂) = -(v i0 (emb5 b₂) - v i0 (emb5 a₂)) := by abel
            rw [this, ← hα]; module
          have := (Fintype.linearIndependent_iff.mp hli) ![-α, -1] (by simp [Fin.sum_univ_two, hα']) 1
          simp at this
        · by_cases hb2b1 : b₂ = b₁
          · subst hb2b1
            have hli := hno3 (emb5 b₂) (emb5 a₁) (emb5 a₂) (hemb5_inj.ne h1.symm) (hemb5_inj.ne h2.symm) (hemb5_inj.ne (Ne.symm ha2))
            have hα' : α • (v i0 (emb5 a₁) - v i0 (emb5 b₂)) = v i0 (emb5 a₂) - v i0 (emb5 b₂) := by
              have h1' : v i0 (emb5 a₁) - v i0 (emb5 b₂) = -(v i0 (emb5 b₂) - v i0 (emb5 a₁)) := by abel
              have h2' : v i0 (emb5 a₂) - v i0 (emb5 b₂) = -(v i0 (emb5 b₂) - v i0 (emb5 a₂)) := by abel
              rw [h1', h2', ← hα]; module
            have := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by simp [Fin.sum_univ_two, hα']) 1
            simp at this
          · -- All four vertices `a₁, b₁, a₂, b₂` are pairwise distinct!
            have hli := hno4 (emb5 a₁) (emb5 b₁) (emb5 a₂) (emb5 b₂)
              (hemb5_inj.ne h1) (hemb5_inj.ne (Ne.symm ha2)) (hemb5_inj.ne (Ne.symm hb2a1))
              (hemb5_inj.ne (Ne.symm ha2b1)) (hemb5_inj.ne (Ne.symm hb2b1)) (hemb5_inj.ne h2)
            have hdep : α • (v i0 (emb5 b₁) - v i0 (emb5 a₁)) +
                (1 : F) • (v i0 (emb5 a₂) - v i0 (emb5 a₁)) +
                (-1 : F) • (v i0 (emb5 b₂) - v i0 (emb5 a₁)) = 0 := by
              have : (v i0 (emb5 b₂) - v i0 (emb5 a₁)) - (v i0 (emb5 a₂) - v i0 (emb5 a₁)) =
                  v i0 (emb5 b₂) - v i0 (emb5 a₂) := by abel
              rw [hα]; module
            have := (Fintype.linearIndependent_iff.mp hli) ![α, 1, -1] (by
              simpa [Fin.sum_univ_three] using hdep) 1
            simp at this
  -- Step 4: Build `lab : Fin 5 → Fin 5 → D` and apply `thm6a_ii_two_torsion_barrier`
  let lab : Fin 5 → Fin 5 → D := fun a b => if hab : a ≠ b then φ (pt a b hab) else 0
  apply thm6a_ii_two_torsion_barrier h2tor lab
  · intro a b
    by_cases hab : a = b
    · subst hab; simp [lab]
    · simp only [lab, dif_pos hab, dif_pos (Ne.symm hab)]
      exact congrArg φ (hpt_sym a b hab)
  · intro a₁ b₁ a₂ b₂ h1 h2 heq
    simp only [lab, dif_pos h1, dif_pos h2] at heq
    have hpt_eq := hlab.1 (pt a₁ b₁ h1) (pt a₂ b₂ h2)
      ⟨i0, emb5 a₁, emb5 b₁, hemb5_inj.ne h1, rfl⟩
      ⟨i0, emb5 a₂, emb5 b₂, hemb5_inj.ne h2, rfl⟩ heq
    exact hpt_inj a₁ b₁ a₂ b₂ h1 h2 hpt_eq
  · intro a b c hab hac hbc
    simp only [lab, dif_pos hab, dif_pos hbc, dif_pos hac]
    have hp12 : pt a b hab ≠ pt b c hbc := fun h => by
      have := hpt_inj a b b c hab hbc h
      have hmem : a ∈ ({b, c} : Finset (Fin 5)) := this ▸ Finset.mem_insert_self a {b}
      simp [hab, hac] at hmem
    have hp13 : pt a b hab ≠ pt a c hac := fun h => by
      have := hpt_inj a b a c hab hac h
      have hmem : b ∈ ({a, c} : Finset (Fin 5)) := this ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp [hab.symm, hbc] at hmem
    have hp23 : pt b c hbc ≠ pt a c hac := fun h => by
      have := hpt_inj b c a c hbc hac h
      have hmem : b ∈ ({a, c} : Finset (Fin 5)) := this ▸ Finset.mem_insert_self b {c}
      simp [hab.symm, hbc] at hmem
    rw [← hlab.2 (pt a b hab) (pt b c hbc) (pt a c hac)
      ⟨i0, emb5 a, emb5 b, hemb5_inj.ne hab, rfl⟩
      ⟨i0, emb5 b, emb5 c, hemb5_inj.ne hbc, rfl⟩
      ⟨i0, emb5 a, emb5 c, hemb5_inj.ne hac, rfl⟩ hp12 hp13 hp23]
    refine ⟨⟨faceLine v i0 (emb5 a) (emb5 b) (emb5 c), ?_⟩, ?_, ?_, ?_⟩
    · have hli := hno3 (emb5 a) (emb5 b) (emb5 c) (hemb5_inj.ne hab) (hemb5_inj.ne hac) (hemb5_inj.ne hbc)
      have hrange : ({v i0 (emb5 b) - v i0 (emb5 a), v i0 (emb5 c) - v i0 (emb5 a)} : Set (Fin 3 → F)) =
          Set.range ![v i0 (emb5 b) - v i0 (emb5 a), v i0 (emb5 c) - v i0 (emb5 a)] := by
        ext w; simp [Fin.exists_fin_two]; tauto
      rw [faceLine, hrange, finrank_span_eq_card hli, Fintype.card_fin]
    · exact Submodule.span_mono (by intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw; exact Set.mem_insert _ _)
    · dsimp only [pt, edgeDir]
      rw [Submodule.span_le]; intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw
      have : v i0 (emb5 c) - v i0 (emb5 b) = (v i0 (emb5 c) - v i0 (emb5 a)) - (v i0 (emb5 b) - v i0 (emb5 a)) := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.span_mono (by intro w hw; simp only [Set.mem_singleton_iff] at hw; subst hw; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))

end Obstructions

section AppendixAMoments

/-- **Appendix A** (All 9 exact secant-moment identities for `g` matching collinear triples in `PG(2, q)`):
Let `A ⊂ PG(2, q)` have `N = 3g` points partitioned into `g` matching collinear triples (`q + 3 ≥ N`).
Set `t₂ = N(N - 3)/2`, `d = q + 3 - N`, `T = Nd`, `E = PG(2, q) \ A`, and for `Q ∈ E` let
`x_Q, y_Q, τ_Q` be the numbers of 3-, 2-, and 1-secants through `Q`. Then all 9 first and second
moment formulas of Appendix A hold identically. -/
theorem appA_nine_secant_moments {F : Type*} [Field F] [Fintype F] {g : ℕ}
    {A : Finset (PGPoint 2 F)} (hM : MatchingCollinearTriples F g A)
    (hN_le : 3 * g ≤ Fintype.card F + 3) :
    letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
    letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
    let q := Fintype.card F
    let N := 3 * g
    let t2 := N * (N - 3) / 2
    let d := q + 3 - N
    let T := N * d
    let E : Finset (PGPoint 2 F) := Finset.univ \ A
    let sec3 := Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (A.filter (fun p => p.1 ≤ ℓ.1)).card = 3)
    let sec2 := Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (A.filter (fun p => p.1 ≤ ℓ.1)).card = 2)
    let sec1 := Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (A.filter (fun p => p.1 ≤ ℓ.1)).card = 1)
    let xQ : PGPoint 2 F → ℕ := fun Q => (sec3.filter (fun ℓ => Q.1 ≤ ℓ.1)).card
    let yQ : PGPoint 2 F → ℕ := fun Q => (sec2.filter (fun ℓ => Q.1 ≤ ℓ.1)).card
    let τQ : PGPoint 2 F → ℕ := fun Q => (sec1.filter (fun ℓ => Q.1 ≤ ℓ.1)).card
    (sec3.card = g ∧ sec2.card = t2 ∧ sec1.card = T) ∧
    (∑ Q ∈ E, xQ Q = g * (q - 2)) ∧
    (∑ Q ∈ E, xQ Q * (xQ Q - 1) = g * (g - 1)) ∧
    (∑ Q ∈ E, yQ Q = t2 * (q - 1)) ∧
    (∑ Q ∈ E, yQ Q * (yQ Q - 1) = t2 * (t2 - 1) - N * (N - 3) * (N - 4)) ∧
    (∑ Q ∈ E, τQ Q = T * q) ∧
    (∑ Q ∈ E, τQ Q * (τQ Q - 1) = T * (T - 1) - N * d * (d - 1)) ∧
    (∑ Q ∈ E, xQ Q * yQ Q = g * t2 - N * (N - 3)) ∧
    (∑ Q ∈ E, xQ Q * τQ Q = g * T - N * d) ∧
    (∑ Q ∈ E, yQ Q * τQ Q = t2 * T - N * (N - 3) * d) := by
  intro q N t2 d T E sec3 sec2 sec1 xQ yQ τQ
  letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
  letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
  rcases hM.triples with ⟨L, hLinj, hL3, hLdisj, hLother⟩
  -- Step 1: Characterize `sec3 = univ.image L`, so `sec3.card = g`
  have hsec3_eq : sec3 = Finset.univ.image L := by
    ext ℓ
    simp only [sec3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h3
      by_contra hnot
      push Not at hnot
      have hle2 := hLother ℓ fun i hi => hnot i hi.symm
      omega
    · rintro ⟨i, rfl⟩; exact hL3 i
  have hsec3_card : sec3.card = g := by
    rw [hsec3_eq, Finset.card_image_of_injective _ hLinj, Finset.card_univ, Fintype.card_fin]
  -- Partition `A` into the `g` disjoint 3-subsets
  have hA_part : Finset.univ.biUnion (fun i : Fin g => A.filter (fun p => p.1 ≤ (L i).1)) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpA⟩; exact (Finset.mem_filter.mp hpA).1
    · rw [Finset.card_biUnion (fun i _ j _ hij => hLdisj i j hij)]
      simp [hL3, hM.card_eq, mul_comm]
  -- Through EVERY `p ∈ A`:
  --   exactly `1` line in `sec3`, `N - 3` lines in `sec2`, and `d = q + 3 - N` lines in `sec1`!
  have hp_sec3 : ∀ p ∈ A, (sec3.filter (fun ℓ => p.1 ≤ ℓ.1)).card = 1 := by
    intro p hp
    have hp_bi : p ∈ Finset.univ.biUnion (fun i : Fin g => A.filter (fun p => p.1 ≤ (L i).1)) := by
      rw [hA_part]; exact hp
    rcases Finset.mem_biUnion.mp hp_bi with ⟨i, _, hpi⟩
    have heq : sec3.filter (fun ℓ => p.1 ≤ ℓ.1) = {L i} := by
      ext ℓ
      simp only [Finset.mem_filter, hsec3_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hle⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hLdisj i j (fun h => hne (by rw [h]))) hpi
          (Finset.mem_filter.mpr ⟨hp, hle⟩)
      · rintro rfl; exact ⟨⟨i, rfl⟩, (Finset.mem_filter.mp hpi).2⟩
    rw [heq, Finset.card_singleton]
  have hp_sec2 : ∀ p ∈ A, (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card = N - 3 := by
    intro p hp
    have hp_bi : p ∈ Finset.univ.biUnion (fun i : Fin g => A.filter (fun p => p.1 ≤ (L i).1)) := by
      rw [hA_part]; exact hp
    rcases Finset.mem_biUnion.mp hp_bi with ⟨i, _, hpi⟩
    let remA := A \ (A.filter (fun x => x.1 ≤ (L i).1))
    have hremA_card : remA.card = N - 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hM.card_eq, hL3 i]
    have hp_not_rem : ∀ p' ∈ remA, p ≠ p' := fun p' hp' h => (Finset.mem_sdiff.mp hp').2 (h ▸ hpi)
    -- Bijection `p' ∈ remA ↦ joinLine (p ≠ p') ∈ sec2.filter (p ≤ ·)`!
    let fSec : {p' // p' ∈ remA} → PGHyperplane 2 F := fun p' => joinLine (hp_not_rem p'.1 p'.2)
    have hfSec_mem : ∀ p' : {p' // p' ∈ remA}, fSec p' ∈ sec2.filter (fun ℓ => p.1 ≤ ℓ.1) := by
      intro p'
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, le_sup_left⟩
      have hnotL : ∀ j : Fin g, fSec p' ≠ L j := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          have : p'.1.1 ≤ (L j).1 := by rw [← hj]; exact le_sup_right
          exact (Finset.mem_sdiff.mp p'.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p'.2).1, this⟩)
        · exact Finset.disjoint_left.mp (hLdisj i j (Ne.symm hji)) hpi
            (Finset.mem_filter.mpr ⟨hp, by rw [← hj]; exact le_sup_left⟩)
      have hle2 := hLother (fSec p') hnotL
      have hge2 : 2 ≤ (A.filter (fun x => x.1 ≤ (fSec p').1)).card := by
        have hsub : ({p, p'.1} : Finset (PGPoint 2 F)) ⊆ A.filter (fun x => x.1 ≤ (fSec p').1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hp, le_sup_left⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p'.2).1, le_sup_right⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair (hp_not_rem p'.1 p'.2)] at this
      omega
    have hfSec_inj : Function.Injective fSec := by
      intro p1 p2 heq
      by_contra hne
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hfSec_mem p1)).1).2
      have hsub : ({p, p1.1, p2.1} : Finset (PGPoint 2 F)) ⊆ A.filter (fun x => x.1 ≤ (fSec p1).1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hp, le_sup_left⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p1.2).1, le_sup_right⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp p2.2).1, by rw [heq]; exact le_sup_right⟩
      have hcard3 : ({p, p1.1, p2.1} : Finset (PGPoint 2 F)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp_not_rem p1.1 p1.2, hp_not_rem p2.1 p2.2]),
          Finset.card_pair (fun h => hne (Subtype.ext h))]
      have := Finset.card_le_card hsub; omega
    have himg_eq : remA.attach.image fSec = sec2.filter (fun ℓ => p.1 ≤ ℓ.1) := by
      ext ℓ
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨p', _, rfl⟩; exact hfSec_mem p'
      · intro hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓ2, hple⟩
        have hcard2 := (Finset.mem_filter.mp hℓ2).2
        have hp_in : p ∈ A.filter (fun x => x.1 ≤ ℓ.1) := Finset.mem_filter.mpr ⟨hp, hple⟩
        rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hp_in, hcard2] :
            ((A.filter (fun x => x.1 ≤ ℓ.1)).erase p).card = 1) with ⟨p', hp'⟩
        have hp'mem := hp' ▸ Finset.mem_singleton_self p'
        have hp'ne : p' ≠ p := Finset.ne_of_mem_erase hp'mem
        have hp'f := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp'mem)
        have hp'rem : p' ∈ remA := by
          rw [Finset.mem_sdiff]; refine ⟨hp'f.1, fun hLi => ?_⟩
          have hℓ_eq_Li : ℓ = L i := (joinLine_eq_of_le hp'ne.symm hple hp'f.2).symm.trans
            (joinLine_eq_of_le hp'ne.symm (Finset.mem_filter.mp hpi).2 (Finset.mem_filter.mp hLi).2)
          rw [hℓ_eq_Li, hL3 i] at hcard2; omega
        exact Finset.mem_image.mpr ⟨⟨p', hp'rem⟩, Finset.mem_attach _ _, joinLine_eq_of_le hp'ne.symm hple hp'f.2⟩
    rw [← himg_eq, Finset.card_image_of_injective _ hfSec_inj, Finset.card_attach, hremA_card]
  have hp_sec1 : ∀ p ∈ A, (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card = d := by
    intro p hp
    -- Every line through `p ∈ A` meets `A` in `1, 2, or 3` points, so `sec1 + sec2 + sec3 = q + 1`!
    let allP := Finset.univ.filter (fun ℓ : PGHyperplane 2 F => p.1 ≤ ℓ.1)
    have hallP_card : allP.card = q + 1 := by
      rw [card_hyperplanes_through_point]; simp [pgD, Finset.sum_range_succ, add_comm, q]
    have hpartP : allP = sec1.filter (fun ℓ => p.1 ≤ ℓ.1) ∪ sec2.filter (fun ℓ => p.1 ≤ ℓ.1) ∪
        sec3.filter (fun ℓ => p.1 ≤ ℓ.1) := by
      ext ℓ
      simp only [allP, sec1, sec2, sec3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hple
        have hpos : 1 ≤ (A.filter (fun x => x.1 ≤ ℓ.1)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hple⟩⟩
        by_cases hL : ∃ i : Fin g, ℓ = L i
        · rcases hL with ⟨i, rfl⟩; exact Or.inr ⟨hL3 i, hple⟩
        · push Not at hL
          have hle2 := hLother ℓ hL
          have : (A.filter (fun x => x.1 ≤ ℓ.1)).card = 1 ∨ (A.filter (fun x => x.1 ≤ ℓ.1)).card = 2 := by omega
          rcases this with h1 | h2
          · exact Or.inl (Or.inl ⟨h1, hple⟩)
          · exact Or.inl (Or.inr ⟨h2, hple⟩)
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    have hd12 : Disjoint (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)) (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      have c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      omega
    have hd123 : Disjoint (sec1.filter (fun ℓ => p.1 ≤ ℓ.1) ∪ sec2.filter (fun ℓ => p.1 ≤ ℓ.1))
        (sec3.filter (fun ℓ => p.1 ≤ ℓ.1)) := by
      rw [Finset.disjoint_left]; intro ℓ h12 h3
      have c3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2; omega
      · have c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
    have hsum := congrArg Finset.card hpartP
    rw [hallP_card, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
        hp_sec2 p hp, hp_sec3 p hp] at hsum
    -- Note `N = 0` or `N ≥ 3`:
    cases g with
    | zero =>
      have : A = ∅ := Finset.card_eq_zero.mp hM.card_eq
      exact absurd (this ▸ hp) (Finset.notMem_empty p)
    | succ g' =>
      have hN3 : 3 ≤ N := by dsimp [N]; omega
      omega
  -- Step 2: Global counts `sec2.card = t2` and `sec1.card = T` by double counting `(p, ℓ)` with `p ∈ A`!
  have hsec2_card : sec2.card = t2 := by
    have hdc : 2 * sec2.card = N * (N - 3) := by
      have h1 : ∑ ℓ ∈ sec2, (A.filter (fun p => p.1 ≤ ℓ.1)).card = 2 * sec2.card := by
        rw [Finset.sum_congr rfl fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2, Finset.sum_const,
          smul_eq_mul, mul_comm]
      have h2 : ∑ ℓ ∈ sec2, (A.filter (fun p => p.1 ≤ ℓ.1)).card = N * (N - 3) := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hterm : ∀ p ∈ A, ∑ ℓ ∈ sec2, (if p.1 ≤ ℓ.1 then 1 else 0) = N - 3 := fun p hp => by
          rw [← Finset.card_filter]; exact hp_sec2 p hp
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM.card_eq, smul_eq_mul]
      exact h1.symm.trans h2
    dsimp [t2]; omega
  have hsec1_card : sec1.card = T := by
    have h1 : ∑ ℓ ∈ sec1, (A.filter (fun p => p.1 ≤ ℓ.1)).card = sec1.card := by
      rw [Finset.sum_congr rfl fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ ℓ ∈ sec1, (A.filter (fun p => p.1 ≤ ℓ.1)).card = N * d := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hterm : ∀ p ∈ A, ∑ ℓ ∈ sec1, (if p.1 ≤ ℓ.1 then 1 else 0) = d := fun p hp => by
        rw [← Finset.card_filter]; exact hp_sec1 p hp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM.card_eq, smul_eq_mul]
    exact h1.symm.trans h2
  -- Step 3: Generic first-moment, diagonal second-moment, and cross-moment double-counting lemmas!
  -- (a) First moment: for any `S ⊆ univ` of `k`-secants (`∀ ℓ ∈ S, |A ∩ ℓ| = k`),
  --     `∑_{Q ∈ E} |S ∩ {ℓ ∋ Q}| = S.card * (q + 1 - k)`!
  have hfirst_moment : ∀ (S : Finset (PGHyperplane 2 F)) (k : ℕ),
      (∀ ℓ ∈ S, (A.filter (fun p => p.1 ≤ ℓ.1)).card = k) →
      ∑ Q ∈ E, (S.filter (fun ℓ => Q.1 ≤ ℓ.1)).card = S.card * (q + 1 - k) := by
    intro S k hk
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ ℓ ∈ S, ∑ Q ∈ E, (if Q.1 ≤ ℓ.1 then 1 else 0) = q + 1 - k := by
      intro ℓ hℓ
      rw [← Finset.card_filter]
      have hsplit : (Finset.univ.filter (fun p : PGPoint 2 F => p.1 ≤ ℓ.1)).card =
          (A.filter (fun p => p.1 ≤ ℓ.1)).card + (E.filter (fun p => p.1 ≤ ℓ.1)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E,
            Finset.mem_sdiff]; tauto
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [card_points_on_line, hk ℓ hℓ] at hsplit
      change q + 1 = k + (E.filter (fun p => p.1 ≤ ℓ.1)).card at hsplit
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  -- (b) Ordered-pair moment: for ANY two line sets `S₁, S₂` (either `S₁ = S₂` for `offDiag`, or `Disjoint S₁ S₂` for `S₁ ×ˢ S₂`):
  --     Every pair of distinct lines `(ℓ₁, ℓ₂)` intersects in a unique point `P ∈ A ⊔ E`!
  have hdiag_moment : ∀ (S : Finset (PGHyperplane 2 F)),
      ∑ Q ∈ E, (S.filter (fun ℓ => Q.1 ≤ ℓ.1)).card * ((S.filter (fun ℓ => Q.1 ≤ ℓ.1)).card - 1) +
      ∑ p ∈ A, (S.filter (fun ℓ => p.1 ≤ ℓ.1)).card * ((S.filter (fun ℓ => p.1 ≤ ℓ.1)).card - 1) =
      S.card * (S.card - 1) := by
    intro S
    have hoff : ∀ p : PGPoint 2 F,
        (S.filter (fun ℓ => p.1 ≤ ℓ.1)).card * ((S.filter (fun ℓ => p.1 ≤ ℓ.1)).card - 1) =
        (S.filter (fun ℓ => p.1 ≤ ℓ.1)).offDiag.card := fun p => by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    simp_rw [hoff]
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h1).2 h2),
        show E ∪ A = Finset.univ by ext p; simp only [E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto]
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion (fun p : PGPoint 2 F => (S.filter (fun ℓ => p.1 ≤ ℓ.1)).offDiag) = S.offDiag := by
        ext ⟨ℓ1, ℓ2⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_filter]
        constructor
        · rintro ⟨_, ⟨h1, _⟩, ⟨h2, _⟩, hne⟩; exact ⟨h1, h2, hne⟩
        · rintro ⟨h1, h2, hne⟩
          exact ⟨meetPoint hne, ⟨h1, inf_le_left⟩, ⟨h2, inf_le_right⟩, hne⟩
      rw [hunion, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    · intro p1 _ p2 _ hpne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨ℓ1, ℓ2⟩ h1 h2
      rcases Finset.mem_offDiag.mp h1 with ⟨h1a, h1b, hne⟩
      rcases Finset.mem_offDiag.mp h2 with ⟨h2a, h2b, _⟩
      exact hpne ((meetPoint_eq_of_le hne (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2).symm.trans
        (meetPoint_eq_of_le hne (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2))
  have hcross_moment : ∀ (S₁ S₂ : Finset (PGHyperplane 2 F)), Disjoint S₁ S₂ →
      ∑ Q ∈ E, (S₁.filter (fun ℓ => Q.1 ≤ ℓ.1)).card * (S₂.filter (fun ℓ => Q.1 ≤ ℓ.1)).card +
      ∑ p ∈ A, (S₁.filter (fun ℓ => p.1 ≤ ℓ.1)).card * (S₂.filter (fun ℓ => p.1 ≤ ℓ.1)).card =
      S₁.card * S₂.card := by
    intro S₁ S₂ hdisj
    have hprod : ∀ p : PGPoint 2 F,
        (S₁.filter (fun ℓ => p.1 ≤ ℓ.1)).card * (S₂.filter (fun ℓ => p.1 ≤ ℓ.1)).card =
        ((S₁.filter (fun ℓ => p.1 ≤ ℓ.1)) ×ˢ (S₂.filter (fun ℓ => p.1 ≤ ℓ.1))).card := fun p =>
      (Finset.card_product _ _).symm
    simp_rw [hprod]
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h1).2 h2),
        show E ∪ A = Finset.univ by ext p; simp only [E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto]
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion (fun p : PGPoint 2 F =>
          (S₁.filter (fun ℓ => p.1 ≤ ℓ.1)) ×ˢ (S₂.filter (fun ℓ => p.1 ≤ ℓ.1))) = S₁ ×ˢ S₂ := by
        ext ⟨ℓ1, ℓ2⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
        constructor
        · rintro ⟨_, ⟨h1, _⟩, ⟨h2, _⟩⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have hne : ℓ1 ≠ ℓ2 := fun h => Finset.disjoint_left.mp hdisj h1 (h ▸ h2)
          exact ⟨meetPoint hne, ⟨h1, inf_le_left⟩, ⟨h2, inf_le_right⟩⟩
      rw [hunion, Finset.card_product]
    · intro p1 _ p2 _ hpne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨ℓ1, ℓ2⟩ h1 h2
      rcases Finset.mem_product.mp h1 with ⟨h1a, h1b⟩
      rcases Finset.mem_product.mp h2 with ⟨h2a, h2b⟩
      have hne : ℓ1 ≠ ℓ2 := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1a).1 (h ▸ (Finset.mem_filter.mp h1b).1)
      exact hpne ((meetPoint_eq_of_le hne (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2).symm.trans
        (meetPoint_eq_of_le hne (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2))
  -- Disjointness of `sec3, sec2, sec1`
  have hd32 : Disjoint sec3 sec2 := Finset.disjoint_left.mpr fun ℓ h1 h2 => by
    have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
  have hd31 : Disjoint sec3 sec1 := Finset.disjoint_left.mpr fun ℓ h1 h2 => by
    have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
  have hd21 : Disjoint sec2 sec1 := Finset.disjoint_left.mpr fun ℓ h1 h2 => by
    have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
  -- Evaluate all 9 moments!
  refine ⟨⟨hsec3_card, hsec2_card, hsec1_card⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `∑ xQ = g * (q - 2)`
    have h := hfirst_moment sec3 3 (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    rw [hsec3_card] at h; exact h
  · -- 2. `∑ xQ(xQ - 1) = g * (g - 1)`
    have h := hdiag_moment sec3
    have hA0 : ∑ p ∈ A, (sec3.filter (fun ℓ => p.1 ≤ ℓ.1)).card * ((sec3.filter (fun ℓ => p.1 ≤ ℓ.1)).card - 1) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hp_sec3 p hp]; simp
    rw [hA0, add_zero, hsec3_card] at h; exact h
  · -- 3. `∑ yQ = t2 * (q - 1)`
    have h := hfirst_moment sec2 2 (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    rw [hsec2_card] at h; exact h
  · -- 4. `∑ yQ(yQ - 1) = t2(t2 - 1) - N(N - 3)(N - 4)`
    have h := hdiag_moment sec2
    have hA2 : ∑ p ∈ A, (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card * ((sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card - 1) =
        N * (N - 3) * (N - 4) := by
      have hterm : ∀ p ∈ A, (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card *
          ((sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card - 1) = (N - 3) * (N - 4) := fun p hp => by
        rw [hp_sec2 p hp]; congr 1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM.card_eq, smul_eq_mul, ← mul_assoc]
    rw [hA2, hsec2_card] at h; exact Nat.eq_sub_of_add_eq h
  · -- 5. `∑ τQ = T * q`
    have h := hfirst_moment sec1 1 (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    rw [hsec1_card, Nat.add_sub_cancel] at h; exact h
  · -- 6. `∑ τQ(τQ - 1) = T(T - 1) - N * d * (d - 1)`
    have h := hdiag_moment sec1
    have hA1 : ∑ p ∈ A, (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card * ((sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card - 1) =
        N * d * (d - 1) := by
      have hterm : ∀ p ∈ A, (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card *
          ((sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card - 1) = d * (d - 1) := fun p hp => by
        rw [hp_sec1 p hp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM.card_eq, smul_eq_mul, ← mul_assoc]
    rw [hA1, hsec1_card] at h; exact Nat.eq_sub_of_add_eq h
  · -- 7. `∑ xQ * yQ = g * t2 - N * (N - 3)`
    have h := hcross_moment sec3 sec2 hd32
    have hA32 : ∑ p ∈ A, (sec3.filter (fun ℓ => p.1 ≤ ℓ.1)).card * (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card =
        N * (N - 3) := by
      have hterm : ∀ p ∈ A, (sec3.filter (fun ℓ => p.1 ≤ ℓ.1)).card *
          (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card = N - 3 := fun p hp => by
        rw [hp_sec3 p hp, hp_sec2 p hp, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM.card_eq, smul_eq_mul]
    rw [hA32, hsec3_card, hsec2_card] at h; exact Nat.eq_sub_of_add_eq h
  · -- 8. `∑ xQ * τQ = g * T - N * d`
    have h := hcross_moment sec3 sec1 hd31
    have hA31 : ∑ p ∈ A, (sec3.filter (fun ℓ => p.1 ≤ ℓ.1)).card * (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card =
        N * d := by
      have hterm : ∀ p ∈ A, (sec3.filter (fun ℓ => p.1 ≤ ℓ.1)).card *
          (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card = d := fun p hp => by
        rw [hp_sec3 p hp, hp_sec1 p hp, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM.card_eq, smul_eq_mul]
    rw [hA31, hsec3_card, hsec1_card] at h; exact Nat.eq_sub_of_add_eq h
  · -- 9. `∑ yQ * τQ = t2 * T - N * (N - 3) * d`
    have h := hcross_moment sec2 sec1 hd21
    have hA21 : ∑ p ∈ A, (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card * (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card =
        N * (N - 3) * d := by
      have hterm : ∀ p ∈ A, (sec2.filter (fun ℓ => p.1 ≤ ℓ.1)).card *
          (sec1.filter (fun ℓ => p.1 ≤ ℓ.1)).card = (N - 3) * d := fun p hp => by
        rw [hp_sec2 p hp, hp_sec1 p hp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM.card_eq, smul_eq_mul, ← mul_assoc]
    rw [hA21, hsec2_card, hsec1_card] at h; exact Nat.eq_sub_of_add_eq h

set_option maxHeartbeats 800000 in
/-- **Theorem 6(b)** (Exact Cauchy--Schwarz variance deficit identity & `q^5` leading term, Eq. (22)):
1. Exact polynomial identity for `A ⊂ PG(2, q)` with `g ≥ 1` matching collinear triples (`N = 3g ≤ q + 3`):
   `|E| * ∑ y_Q^2 - (∑ y_Q)^2 = (3q - N) * t_2^2 + |E| * (t_2 * (q - 2) - N * (N - 3) * (N - 4))`.
2. Leading `q^5` coefficient at `N = c * q`: `(c^2 / 4)(1 - c)(c^2 - 2c + 2)`, where
   `c^2 - 2c + 2 = (c - 1)^2 + 1 > 0` for all `c ∈ ℝ`. -/
theorem thm6b_cs_moment_exact {F : Type*} [Field F] [Fintype F] {g : ℕ} (hg : 1 ≤ g)
    {A : Finset (PGPoint 2 F)} (hM : MatchingCollinearTriples F g A)
    (hN_le : 3 * g ≤ Fintype.card F + 3) :
    letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
    letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
    let q : ℤ := Fintype.card F
    let N : ℤ := 3 * g
    let t2 : ℤ := (3 * g * (3 * g - 3) / 2 : ℕ)
    let E : Finset (PGPoint 2 F) := Finset.univ \ A
    let sec2 := Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (A.filter (fun p => p.1 ≤ ℓ.1)).card = 2)
    let yQ : PGPoint 2 F → ℕ := fun Q => (sec2.filter (fun ℓ => Q.1 ≤ ℓ.1)).card
    (E.card : ℤ) * (∑ Q ∈ E, (yQ Q : ℤ) ^ 2) - (∑ Q ∈ E, (yQ Q : ℤ)) ^ 2 =
      (3 * q - N) * t2 ^ 2 + (E.card : ℤ) * (t2 * (q - 2) - N * (N - 3) * (N - 4)) := by
  intro q N t2 E sec2 yQ
  letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
  letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
  have hmom := appA_nine_secant_moments hM hN_le
  dsimp only at hmom
  by_cases hsmall : g = 1
  · have hcard : sec2.card = 3 * g * (3 * g - 3) / 2 := hmom.1.2.1
    have hempty : sec2 = ∅ := Finset.card_eq_zero.mp (by rw [hcard, hsmall])
    simp [yQ, hempty, t2, N, hsmall]
  have hg2 : 2 ≤ g := by omega
  rcases hmom with ⟨_, _, _, hsum1, hsum2, _, _, _, _, _⟩
  have hE_card : (E.card : ℤ) = q ^ 2 + q + 1 - N := by
    have hN : (Finset.univ : Finset (PGPoint 2 F)).card = Fintype.card F ^ 2 + Fintype.card F + 1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_PGPoint]
      simp [pgN, Finset.sum_range_succ]; ring
    have hAle : A.card ≤ (Finset.univ : Finset (PGPoint 2 F)).card := Finset.card_le_univ A
    have hE' : E.card = (Finset.univ : Finset (PGPoint 2 F)).card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    rw [hE', Nat.cast_sub hAle, hN, hM.card_eq]
    push_cast [q, N]; ring
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hy1 : ∑ Q ∈ E, (yQ Q : ℤ) = t2 * (q - 1) := by
    have h1 : (∑ Q ∈ E, yQ Q : ℕ) = (3 * g * (3 * g - 3) / 2) * (Fintype.card F - 1) := hsum1
    have h2 : ∑ Q ∈ E, (yQ Q : ℤ) = ((3 * g * (3 * g - 3) / 2 : ℕ) : ℤ) * ((Fintype.card F - 1 : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [h2, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
  -- `∑ yQ^2 = ∑ yQ(yQ - 1) + ∑ yQ`
  have hy_sq : ∑ Q ∈ E, (yQ Q : ℤ) ^ 2 =
      t2 * (t2 - 1) - N * (N - 3) * (N - 4) + t2 * (q - 1) := by
    have hpt : ∀ Q ∈ E, (yQ Q : ℤ) ^ 2 = ((yQ Q * (yQ Q - 1) : ℕ) : ℤ) + (yQ Q : ℤ) := by
      intro Q _
      cases h : yQ Q with
      | zero => simp
      | succ k => push_cast; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, hy1]
    congr 1
    -- Show `∑ (yQ(yQ - 1) : ℤ) = t2(t2 - 1) - N(N - 3)(N - 4)`
    have h3g_sub : 3 * g - 3 + 3 = 3 * g := by omega
    have h18 : 18 ≤ 3 * g * (3 * g - 3) := by nlinarith
    have ht2_ge : 1 ≤ (3 * g * (3 * g - 3) / 2 : ℕ) := by omega
    have hsub_ge : 3 * g * (3 * g - 3) * (3 * g - 4) ≤
        (3 * g * (3 * g - 3) / 2) * (3 * g * (3 * g - 3) / 2 - 1) := by
      have heven : 2 ∣ 3 * g * (3 * g - 3) := by
        rcases Nat.even_or_odd (3 * g) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (3 * g - 3), by rw [hk]; ring⟩
        · have hsub : 3 * g - 3 = 2 * (k - 1) := by omega
          exact ⟨3 * g * (k - 1), by rw [hsub]; ring⟩
      rcases heven with ⟨m, hm⟩
      have hm_eq : 3 * g * (3 * g - 3) / 2 = m := by rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hm_eq]
      have hm_ge : 9 ≤ m := by omega
      have h4 : 4 * (3 * g) - 14 ≤ 3 * g * (3 * g - 3) := by
        have : 4 * (3 * g) ≤ 3 * g * (3 * g - 3) + 14 := by nlinarith
        omega
      have hm2 : 2 * (3 * g - 4) ≤ m - 1 := by omega
      calc 3 * g * (3 * g - 3) * (3 * g - 4)
          = m * (2 * (3 * g - 4)) := by rw [hm]; ring
        _ ≤ m * (m - 1) := Nat.mul_le_mul_left m hm2
    have hsum2Z : ∑ Q ∈ E, ((yQ Q * (yQ Q - 1) : ℕ) : ℤ) =
        ((3 * g * (3 * g - 3) / 2 * (3 * g * (3 * g - 3) / 2 - 1) - 3 * g * (3 * g - 3) * (3 * g - 4) : ℕ) : ℤ) := by
      exact_mod_cast hsum2
    rw [hsum2Z, Nat.cast_sub hsub_ge, Nat.cast_mul, Nat.cast_sub ht2_ge, Nat.cast_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 3 ≤ 3 * g by omega),
      Nat.cast_sub (show 4 ≤ 3 * g by omega)]
    change t2 * (t2 - 1) - N * (N - 3) * (N - 4) = t2 * (t2 - 1) - N * (N - 3) * (N - 4)
    rfl
  rw [hy_sq, hy1, hE_card]
  ring

/-- **Theorem 6(b)** leading `q^5` coefficient identity and strict positivity on `(0, 1)`:
`(3 - c) * (c^4 / 4) + (c^2 / 2 - c^3) = (c^2 / 4) * (1 - c) * (c^2 - 2c + 2)`,
and `c^2 - 2c + 2 > 0` for all `c ∈ ℝ`. -/
theorem thm6b_leading_q5_coeff (c : ℝ) :
    (3 - c) * (c ^ 4 / 4) + (c ^ 2 / 2 - c ^ 3) =
      (c ^ 2 / 4) * (1 - c) * (c ^ 2 - 2 * c + 2) ∧
    0 < c ^ 2 - 2 * c + 2 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (c - 1)]

/-- Uniform bound on the polynomial obtained by substituting N = cq into
the two-secant variance test. No configuration or integrality is assumed. -/
theorem thm6b_polynomial_error {c q : ℝ} (hc_nn : 0 ≤ c) (hc_le1 : c ≤ 1)
    (hq_ge1 : 1 ≤ q) :
    |((3 * q - c * q) * (c * q * (c * q - 3) / 2) ^ 2 +
        (q ^ 2 + (1 - c) * q + 1) * (c * q * (c * q - 3) / 2 * (q - 2) -
          c * q * (c * q - 3) * (c * q - 4))) -
        (c ^ 2 / 4) * (1 - c) * (c ^ 2 - 2 * c + 2) * q ^ 5| ≤ 100 * q ^ 4 := by
  have hq_pos : 0 < q := by linarith
  have hpoly :
      ((3 * q - c * q) * (c * q * (c * q - 3) / 2) ^ 2 +
        (q ^ 2 + (1 - c) * q + 1) * (c * q * (c * q - 3) / 2 * (q - 2) -
          c * q * (c * q - 3) * (c * q - 4))) -
        (c ^ 2 / 4) * (1 - c) * (c ^ 2 - 2 * c + 2) * q ^ 5 =
      ((5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c) * q ^ 4 +
       (-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c) * q ^ 3 +
       (15 * c ^ 2 - 21 / 2 * c) * q ^ 2 +
       (-9 * c) * q) := by
    ring
  rw [hpoly]
  -- Bound each coefficient on `0 ≤ c ≤ 1` and use `1 ≤ q ≤ q^2 ≤ q^3 ≤ q^4`
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hc3 : c ^ 3 ≤ 1 := by nlinarith
  have hc4 : c ^ 4 ≤ 1 := by nlinarith
  have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
  have hc3_nn : 0 ≤ c ^ 3 := pow_nonneg hc_nn 3
  have hc4_nn : 0 ≤ c ^ 4 := pow_nonneg hc_nn 4
  have hq_le4 : q ≤ q ^ 4 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 4 := pow_le_pow_right₀ hq_ge1 (by norm_num)
  have hq2_le4 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq_ge1 (by norm_num)
  have hq3_le4 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq_ge1 (by norm_num)
  have hq4_nn : 0 ≤ q ^ 4 := pow_nonneg hq_pos.le 4
  have hq3_nn : 0 ≤ q ^ 3 := pow_nonneg hq_pos.le 3
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have ha4 : |5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c| ≤ 20 := by
    rw [abs_le]; constructor <;> linarith
  have ha3 : |-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c| ≤ 35 := by
    rw [abs_le]; constructor <;> linarith
  have ha2 : |15 * c ^ 2 - 21 / 2 * c| ≤ 30 := by
    rw [abs_le]; constructor <;> linarith
  have ha1 : |-9 * c| ≤ 15 := by
    rw [abs_le]; constructor <;> linarith
  calc |(5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c) * q ^ 4 +
        (-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c) * q ^ 3 +
        (15 * c ^ 2 - 21 / 2 * c) * q ^ 2 + (-9 * c) * q|
      ≤ |(5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c) * q ^ 4| +
        |(-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c) * q ^ 3| +
        |(15 * c ^ 2 - 21 / 2 * c) * q ^ 2| + |(-9 * c) * q| := by
        have t1 := abs_add_le
          ((5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c) * q ^ 4 +
           (-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c) * q ^ 3 +
           (15 * c ^ 2 - 21 / 2 * c) * q ^ 2) ((-9 * c) * q)
        have t2 := abs_add_le
          ((5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c) * q ^ 4 +
           (-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c) * q ^ 3)
          ((15 * c ^ 2 - 21 / 2 * c) * q ^ 2)
        have t3 := abs_add_le
          ((5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c) * q ^ 4)
          ((-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c) * q ^ 3)
        linarith
    _ = |5 / 2 * c ^ 4 - 6 * c ^ 3 + 13 / 2 * c ^ 2 - 3 / 2 * c| * q ^ 4 +
        |-37 / 4 * c ^ 3 + 59 / 4 * c ^ 2 - 21 / 2 * c| * q ^ 3 +
        |15 * c ^ 2 - 21 / 2 * c| * q ^ 2 + |-9 * c| * q := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq4_nn, abs_of_nonneg hq3_nn,
          abs_of_nonneg hq2_nn, abs_of_nonneg hq_pos.le]
    _ ≤ 20 * q ^ 4 + 35 * q ^ 4 + 30 * q ^ 4 + 15 * q ^ 4 := by
        have b4 := mul_le_mul_of_nonneg_right ha4 hq4_nn
        have b3 := le_trans (mul_le_mul_of_nonneg_right ha3 hq3_nn) (mul_le_mul_of_nonneg_left hq3_le4 (by norm_num))
        have b2 := le_trans (mul_le_mul_of_nonneg_right ha2 hq2_nn) (mul_le_mul_of_nonneg_left hq2_le4 (by norm_num))
        have b1 := le_trans (mul_le_mul_of_nonneg_right ha1 hq_pos.le) (mul_le_mul_of_nonneg_left hq_le4 (by norm_num))
        linarith
    _ = 100 * q ^ 4 := by ring

/-- At every fixed density strictly between zero and one, the prescribed
moments satisfy the strict Cauchy--Schwarz test for all large field sizes.
This is a statement about the test, independent of realizability. -/
theorem thm6b_variance_test {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    0 < (c ^ 2 / 4) * (1 - c) * (c ^ 2 - 2 * c + 2) ∧
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q →
      0 < (3 * q - c * q) * (c * q * (c * q - 3) / 2) ^ 2 +
        (q ^ 2 + (1 - c) * q + 1) * (c * q * (c * q - 3) / 2 * (q - 2) -
          c * q * (c * q - 3) * (c * q - 4)) := by
  let K := (c ^ 2 / 4) * (1 - c) * (c ^ 2 - 2 * c + 2)
  have hK : 0 < K := mul_pos (mul_pos (by positivity) (sub_pos.mpr hc1))
    (thm6b_leading_q5_coeff c).2
  refine ⟨hK, max 1 (100 / K + 1), fun q hq => ?_⟩
  obtain ⟨hq1,hqK⟩ := max_le_iff.mp hq
  have hlarge : 100 < q * K := (div_lt_iff₀ hK).mp (by linarith)
  have hqpos : 0 < q := by linarith
  have hlead := mul_lt_mul_of_pos_right hlarge (pow_pos hqpos 4)
  have herr := (abs_le.mp (thm6b_polynomial_error hc.le hc1.le hq1)).1
  dsimp only [K] at hlead
  linarith only [hlead, herr]

/-- **Theorem 6(b) `O(q^4)` asymptotic form (Eq. (22))**:
There exists a universal constant `C > 0` (`C = 100`) such that for every finite field `F` of
size `q`, every `g ≥ 1` and `A ⊂ PG(2, q)` with `g` matching collinear triples and
`N = 3g = c * q` (`0 < c ≤ 1`), the Cauchy--Schwarz variance deficit satisfies
`|(|E| ∑ y_Q^2 - (∑ y_Q)^2) - (c^2 / 4)(1 - c)(c^2 - 2c + 2) q^5| ≤ C * q^4`. -/
theorem thm6b_cs_moment_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] {g : ℕ} (_ : 1 ≤ g)
      {A : Finset (PGPoint 2 F)} (_ : MatchingCollinearTriples F g A)
      (_ : 3 * g ≤ Fintype.card F),
      letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
      letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
      let q : ℝ := Fintype.card F
      let c : ℝ := (3 * g : ℝ) / q
      let E : Finset (PGPoint 2 F) := Finset.univ \ A
      let sec2 := Finset.univ.filter (fun ℓ : PGHyperplane 2 F => (A.filter (fun p => p.1 ≤ ℓ.1)).card = 2)
      let yQ : PGPoint 2 F → ℕ := fun Q => (sec2.filter (fun ℓ => Q.1 ≤ ℓ.1)).card
      |((E.card : ℝ) * (∑ Q ∈ E, (yQ Q : ℝ) ^ 2) - (∑ Q ∈ E, (yQ Q : ℝ)) ^ 2) -
        (c ^ 2 / 4) * (1 - c) * (c ^ 2 - 2 * c + 2) * q ^ 5| ≤ C * q ^ 4 := by
  refine ⟨100, by norm_num, fun F _ _ g hg A hM h3g_le => ?_⟩
  letI : Fintype (PGPoint 2 F) := Fintype.ofFinite _
  letI : Fintype (PGHyperplane 2 F) := Fintype.ofFinite _
  intro q c E sec2 yQ
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (by omega : 1 ≤ Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one hq_pos]
    dsimp only [q]
    have : (3 * g : ℝ) = ((3 * g : ℕ) : ℝ) := by push_cast; rfl
    rw [this]; exact_mod_cast h3g_le
  have hcq : c * q = (3 * g : ℝ) := div_mul_cancel₀ _ hq_pos.ne'
  -- Exact identity from `thm6b_cs_moment_exact`, cast to `ℝ`
  have hexact := thm6b_cs_moment_exact hg hM (by omega : 3 * g ≤ Fintype.card F + 3)
  dsimp only at hexact
  have hexactR : (E.card : ℝ) * (∑ Q ∈ E, (yQ Q : ℝ) ^ 2) - (∑ Q ∈ E, (yQ Q : ℝ)) ^ 2 =
      (3 * q - c * q) * (((3 * g * (3 * g - 3) / 2 : ℕ) : ℝ)) ^ 2 +
      (E.card : ℝ) * ((((3 * g * (3 * g - 3) / 2 : ℕ) : ℝ)) * (q - 2) -
        (c * q) * (c * q - 3) * (c * q - 4)) := by
    have hcast : (((E.card : ℤ) * (∑ Q ∈ E, (yQ Q : ℤ) ^ 2) - (∑ Q ∈ E, (yQ Q : ℤ)) ^ 2 : ℤ) : ℝ) =
        (((3 * (Fintype.card F : ℤ) - 3 * (g : ℤ)) *
          ((3 * g * (3 * g - 3) / 2 : ℕ) : ℤ) ^ 2 +
          (E.card : ℤ) * (((3 * g * (3 * g - 3) / 2 : ℕ) : ℤ) * ((Fintype.card F : ℤ) - 2) -
            3 * (g : ℤ) * (3 * (g : ℤ) - 3) * (3 * (g : ℤ) - 4)) : ℤ) : ℝ) := by
      exact_mod_cast hexact
    push_cast at hcast
    rw [hcq]
    exact hcast
  -- Cast `t2 = (3g(3g - 3)/2 : ℕ)` as `(c*q)*(c*q - 3)/2`
  have ht2R : ((3 * g * (3 * g - 3) / 2 : ℕ) : ℝ) = c * q * (c * q - 3) / 2 := by
    have heven : 2 ∣ 3 * g * (3 * g - 3) := by
      rcases Nat.even_or_odd (3 * g) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (3 * g - 3), by rw [hk]; ring⟩
      · have hsub : 3 * g - 3 = 2 * (k - 1) := by omega
        exact ⟨3 * g * (k - 1), by rw [hsub]; ring⟩
    have hmul2 : 2 * (3 * g * (3 * g - 3) / 2) = 3 * g * (3 * g - 3) := Nat.mul_div_cancel' heven
    have hmul2R : (2 : ℝ) * ((3 * g * (3 * g - 3) / 2 : ℕ) : ℝ) = (3 * g : ℝ) * ((3 * g : ℝ) - 3) := by
      have : (2 : ℝ) * ((3 * g * (3 * g - 3) / 2 : ℕ) : ℝ) = ((3 * g * (3 * g - 3) : ℕ) : ℝ) := by
        exact_mod_cast hmul2
      rw [this, Nat.cast_mul, Nat.cast_sub (show 3 ≤ 3 * g by omega)]
      push_cast; ring
    rw [hcq]; linarith
  -- Express `(E.card : ℝ) = q^2 + (1 - c) * q + 1`
  have hER : (E.card : ℝ) = q ^ 2 + (1 - c) * q + 1 := by
    have hN : (Finset.univ : Finset (PGPoint 2 F)).card = Fintype.card F ^ 2 + Fintype.card F + 1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_PGPoint]
      simp [pgN, Finset.sum_range_succ]; ring
    have hAle : A.card ≤ (Finset.univ : Finset (PGPoint 2 F)).card := Finset.card_le_univ A
    have hE' : E.card = (Finset.univ : Finset (PGPoint 2 F)).card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    rw [hE', Nat.cast_sub hAle, hN, hM.card_eq]
    push_cast
    rw [← hcq]; ring
  rw [hexactR, ht2R, hER]
  exact thm6b_polynomial_error hc_nn hc_le1 hq_ge1

end AppendixAMoments

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
