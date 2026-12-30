import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Combinatorics.Pigeonhole

/-!
# Basic tools: orthogonal Bessel inequality, linear independence of equiangular sets,
# and transversals of fixed-point-free involutions.
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Bessel's inequality** for a finite set of pairwise orthogonal nonzero vectors
(not necessarily normalized). -/
theorem bessel_orth (s : Finset E) (hs0 : ∀ y ∈ s, y ≠ 0)
    (hso : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → ⟪y, y'⟫ = 0) (x : E) :
    ∑ y ∈ s, ⟪x, y⟫ ^ 2 / ⟪y, y⟫ ≤ ⟪x, x⟫ := by
  set c : E → ℝ := fun y => ⟪x, y⟫ / ⟪y, y⟫ with hc
  set P : E := ∑ y ∈ s, c y • y with hP
  have hpos : ∀ y ∈ s, 0 < ⟪y, y⟫ := fun y hy => real_inner_self_pos.2 (hs0 y hy)
  have hxP : ⟪x, P⟫ = ∑ y ∈ s, ⟪x, y⟫ ^ 2 / ⟪y, y⟫ := by
    rw [hP, inner_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [real_inner_smul_right, hc]
    have := (hpos y hy).ne'
    field_simp
  have hyP : ∀ y ∈ s, ⟪y, P⟫ = ⟪x, y⟫ := by
    intro y hy
    rw [hP, inner_sum, Finset.sum_eq_single y]
    · rw [real_inner_smul_right, hc]
      have := (hpos y hy).ne'
      rw [real_inner_comm y y]; field_simp
    · intro b hb hby
      rw [real_inner_smul_right, hso y hy b hb (Ne.symm hby), mul_zero]
    · intro h; exact absurd hy h
  have hPP : ⟪P, P⟫ = ∑ y ∈ s, ⟪x, y⟫ ^ 2 / ⟪y, y⟫ := by
    conv_lhs => rw [hP]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [real_inner_smul_left, hyP y hy, hc]
    have := (hpos y hy).ne'
    field_simp
  have h0 : 0 ≤ ⟪x - P, x - P⟫ := real_inner_self_nonneg
  have hexp : ⟪x - P, x - P⟫ = ⟪x, x⟫ - 2 * ⟪x, P⟫ + ⟪P, P⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm x P]; ring
  rw [hexp, hxP, hPP] at h0
  linarith

/-- A finite set of vectors with common squared norm `A` and common pairwise inner product
`c` with `0 ≤ c < A` is linearly independent. -/
theorem linIndep_equi (s : Finset E) (A c : ℝ) (hc0 : 0 ≤ c) (hcA : c < A)
    (hn : ∀ v ∈ s, ⟪v, v⟫ = A) (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ⟪v, w⟫ = c) :
    LinearIndependent ℝ (fun x => x : s → E) := by
  classical
  rw [linearIndependent_iff']
  intro t g hg i hi
  -- inner product of the vanishing combination with each member
  have key : ∀ j ∈ t, g j * (A - c) + c * ∑ k ∈ t, g k = 0 := by
    intro j hj
    have h1 : ⟪(j : E), ∑ k ∈ t, g k • (k : E)⟫ = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum] at h1
    have h2 : ∀ k ∈ t, ⟪(j : E), g k • (k : E)⟫ =
        g k * c + (if k = j then g k * (A - c) else 0) := by
      intro k hk
      rw [real_inner_smul_right]
      by_cases hkj : k = j
      · subst hkj; rw [hn _ k.2]; simp; ring
      · rw [hp _ j.2 _ k.2 (fun h => hkj (Subtype.ext h.symm))]; simp [hkj]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' t j] at h1
    simp only [hj, if_true] at h1
    rw [← Finset.sum_mul] at h1
    linarith
  have hsum : ∑ k ∈ t, g k = 0 := by
    have hs := Finset.sum_congr rfl key
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero] at hs
    have hpos : 0 < (A - c) + t.card * c := by
      have : (0 : ℝ) ≤ t.card * c := by positivity
      linarith
    have : (∑ k ∈ t, g k) * ((A - c) + t.card * c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have := key i hi
  rw [hsum, mul_zero, add_zero] at this
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

/-- Equiangular sets as above have at most `finrank` elements. -/
theorem card_le_finrank_equi [FiniteDimensional ℝ E] (s : Finset E) (A c : ℝ) (hc0 : 0 ≤ c)
    (hcA : c < A) (hn : ∀ v ∈ s, ⟪v, v⟫ = A) (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ⟪v, w⟫ = c) :
    s.card ≤ Module.finrank ℝ E :=
  (linIndep_equi s A c hc0 hcA hn hp).finset_card_le_finrank

/-- A finite set of pairwise orthogonal nonzero vectors has at most `finrank` elements. -/
theorem card_le_finrank_orth [FiniteDimensional ℝ E] (s : Finset E) (hs0 : ∀ y ∈ s, y ≠ 0)
    (hso : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → ⟪y, y'⟫ = 0) :
    s.card ≤ Module.finrank ℝ E := by
  apply LinearIndependent.finset_card_le_finrank
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i; exact hs0 i i.2
  · intro i j hij
    exact hso i i.2 j j.2 (fun h => hij (Subtype.ext h))

/-- Transversal of a fixed-point-free involution restricted to a finite set: there is
`K ⊆ S` such that `S` is the disjoint union of `K` and the `f`-images of those `k ∈ K`
with `f k ∈ S`, and no element of `K` has its `f`-partner in `K`. -/
theorem exists_transversal {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hf : ∀ v, f (f v) = v) (hfix : ∀ v ∈ S, f v ≠ v) :
    ∃ K ⊆ S, (∀ k ∈ K, f k ∉ K) ∧ S = K ∪ (K.filter (fun k => f k ∈ S)).image f := by
  classical
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨S.filter (fun v => f v ∉ S ∨ v < f v), Finset.filter_subset _ _, ?_, ?_⟩
  · intro k hk hk'
    simp only [Finset.mem_filter] at hk hk'
    rcases hk.2 with h | h
    · exact h hk'.1
    · rcases hk'.2 with h' | h'
      · rw [hf] at h'; exact h' hk.1
      · rw [hf] at h'; exact absurd (lt_trans h h') (lt_irrefl _)
  · ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hv
      by_cases h1 : f v ∉ S ∨ v < f v
      · exact Or.inl ⟨hv, h1⟩
      · push_neg at h1
        right
        refine ⟨f v, ⟨⟨h1.1, ?_⟩, by rw [hf]; exact hv⟩, hf v⟩
        right
        rw [hf]
        exact lt_of_le_of_ne h1.2 (hfix v hv)
    · rintro (⟨hv, _⟩ | ⟨k, ⟨⟨_, _⟩, hk⟩, rfl⟩)
      · exact hv
      · exact hk

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
