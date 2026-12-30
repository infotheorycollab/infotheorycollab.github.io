import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ExactSizeCoupling
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SecantAvoidance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Named External Hypotheses (Definition 1) and Restricted-Sumset Utilities

Defines the general `j`-fold restricted sumset `Σ_j(A)`, index-two coset containment,
two-torsion subgroup bounds, and the named external hypotheses `(HR3)` (published: Han–Ren,
IEEE Trans. Inf. Theory 69(2), 2023; Chen–Hu–Huang–Zhao v3 Lemma 9), `(HR-Odd)` and `(Fan)`
(2026 preprints) from Definition 1 of the manuscript. `(LY)` enters the manuscript only in
unverified remarks and is not encoded here.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

section RestrictedSumsetBasics

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The `j`-fold restricted sumset `Σ_j(A)` of sums of `j` pairwise distinct elements of `A`. -/
def restrictedSumset (A : Finset G) (j : ℕ) : Set G :=
  {t | ∃ S : Finset G, S ⊆ A ∧ S.card = j ∧ ∑ x ∈ S, x = t}

/-- For `j = 3`, `restrictedSumset A 3` coincides definitionally with `restrictedTripleSums A`. -/
theorem restrictedSumset_three_eq (A : Finset G) :
    restrictedSumset A 3 = restrictedTripleSums A := rfl

theorem restrictedSumset_mono {A B : Finset G} (h : A ⊆ B) (j : ℕ) :
    restrictedSumset A j ⊆ restrictedSumset B j := by
  rintro t ⟨S, hS, hcard, hsum⟩
  exact ⟨S, hS.trans h, hcard, hsum⟩

/-- The 2-torsion subset `G[2] = {x ∈ G : 2x = 0}`. -/
def twoTorsion (G : Type*) [AddCommGroup G] : Set G := {x | x + x = 0}

/-- A subset `A ⊆ G` is contained in a coset of an index-two subgroup of `G`. -/
def InIndexTwoCoset (A : Finset G) : Prop :=
  ∃ (H : AddSubgroup G) (a : G), H.index = 2 ∧ ∀ x ∈ A, x - a ∈ H

/-- Coset-avoidance condition `A ⊆ a + H` and `t ∉ j • a + H` for an index-two subgroup `H ≤ G`. -/
def IsIndexTwoCosetAvoiding (A : Finset G) (j : ℕ) (t : G) : Prop :=
  ∃ (H : AddSubgroup G) (a : G), H.index = 2 ∧ (∀ x ∈ A, x - a ∈ H) ∧ t - j • a ∉ H

/-- Sufficiency of the index-two coset condition: `A ⊆ a + H` and `t ∉ j • a + H` implies `t ∉ Σ_j(A)`. -/
theorem not_mem_restrictedSumset_of_coset {A : Finset G} {j : ℕ} {t : G}
    (h : IsIndexTwoCosetAvoiding A j t) : t ∉ restrictedSumset A j := by
  obtain ⟨H, a, _, hA, ht⟩ := h
  rintro ⟨S, hSA, hScard, hSsum⟩
  have hmem : ∑ x ∈ S, (x - a) ∈ H := H.sum_mem fun x hx => hA x (hSA hx)
  have hrewrite : ∑ x ∈ S, (x - a) = t - j • a := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, hSsum]
  exact ht (hrewrite ▸ hmem)

/-- Translation invariance of `restrictedSumset`. -/
theorem mem_restrictedSumset_translate (A : Finset G) (j : ℕ) (t a : G) :
    t ∈ restrictedSumset A j ↔ t - j • a ∈ restrictedSumset (A.image (· - a)) j := by
  have hinj : Function.Injective (fun x : G => x - a) := fun x y h => by
    have := congrArg (· + a) h; simpa using this
  constructor
  · rintro ⟨S, hSA, hScard, hSsum⟩
    refine ⟨S.image (· - a), Finset.image_subset_image hSA, ?_, ?_⟩
    · rw [Finset.card_image_of_injective S hinj, hScard]
    · rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_sub_distrib,
        Finset.sum_const, hScard, hSsum]
  · rintro ⟨S', hS'A, hS'card, hS'sum⟩
    let S := S'.image (· + a)
    have hinj' : Function.Injective (fun x : G => x + a) := fun x y h => by
      have := congrArg (· - a) h; simpa using this
    refine ⟨S, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hS'A hy)
      simpa using hz
    · rw [Finset.card_image_of_injective S' hinj', hS'card]
    · rw [Finset.sum_image (fun x _ y _ h => hinj' h), Finset.sum_add_distrib,
        Finset.sum_const, hS'card, hS'sum, sub_add_cancel]

/-- Translation invariance of `InIndexTwoCoset`. -/
theorem inIndexTwoCoset_translate (A : Finset G) (a : G) :
    InIndexTwoCoset (A.image (· - a)) ↔ InIndexTwoCoset A := by
  constructor
  · rintro ⟨H, b, hidx, hA⟩
    refine ⟨H, b + a, hidx, fun x hx => ?_⟩
    have hmem := hA (x - a) (Finset.mem_image_of_mem _ hx)
    have heq : x - (b + a) = (x - a) - b := by abel
    rwa [heq]
  · rintro ⟨H, b, hidx, hA⟩
    refine ⟨H, b - a, hidx, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hmem := hA x hx
    have heq : (x - a) - (b - a) = x - b := by abel
    rwa [heq]

/-- Translation invariance of `IsIndexTwoCosetAvoiding`. -/
theorem isIndexTwoCosetAvoiding_translate (A : Finset G) (j : ℕ) (t a : G) :
    IsIndexTwoCosetAvoiding (A.image (· - a)) j (t - j • a) ↔ IsIndexTwoCosetAvoiding A j t := by
  constructor
  · rintro ⟨H, b, hidx, hA, ht⟩
    refine ⟨H, b + a, hidx, fun x hx => ?_, ?_⟩
    · have hmem := hA (x - a) (Finset.mem_image_of_mem _ hx)
      have heq : x - (b + a) = (x - a) - b := by abel
      rwa [heq]
    · have heq : t - j • (b + a) = (t - j • a) - j • b := by
        rw [smul_add]; abel
      rwa [heq]
  · rintro ⟨H, b, hidx, hA, ht⟩
    refine ⟨H, b - a, hidx, fun y hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hmem := hA x hx
      have heq : (x - a) - (b - a) = x - b := by abel
      rwa [heq]
    · have heq : (t - j • a) - j • (b - a) = t - j • b := by
        rw [smul_sub]; abel
      rwa [heq]

/-- If `G` has odd order, no subset lies in an index-two coset. -/
theorem not_inIndexTwoCoset_of_odd_card [Fintype G] (hodd : Odd (Fintype.card G)) (A : Finset G) :
    ¬ InIndexTwoCoset A := by
  rintro ⟨H, _, hidx, _⟩
  have hmul := H.index_mul_card
  rw [hidx, Nat.card_eq_fintype_card (α := G)] at hmul
  obtain ⟨k, hk⟩ := hodd
  omega

/-- If `|A| > |G| / 2`, then `A` cannot lie in any index-two coset of `G`. -/
theorem not_inIndexTwoCoset_of_card_gt_half [Fintype G] {A : Finset G}
    (hcard : Fintype.card G < 2 * A.card) : ¬ InIndexTwoCoset A := by
  rintro ⟨H, a, hidx, hA⟩
  classical
  have hmul := H.index_mul_card
  rw [hidx, Nat.card_eq_fintype_card (α := G)] at hmul
  have hinj : Function.Injective (fun x : A => (⟨x.1 - a, hA x.1 x.2⟩ : H)) := by
    intro x y hxy
    have hval : x.1 - a = y.1 - a := congrArg Subtype.val hxy
    exact Subtype.ext (by have := congrArg (· + a) hval; simpa using this)
  have hle : Fintype.card A ≤ Fintype.card H := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := H)] at hle
  omega

/-- Passing to an additive subgroup cannot increase the size of the 2-torsion subgroup. -/
theorem twoTorsion_subgroup_card_le [Fintype G] (H : AddSubgroup G) :
    Nat.card (twoTorsion H) ≤ Nat.card (twoTorsion G) := by
  let f : twoTorsion H → twoTorsion G := fun x =>
    ⟨x.1.1, by
      have hx : x.1 + x.1 = 0 := x.2
      exact congrArg Subtype.val hx⟩
  have hinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z : twoTorsion G => z.1) hxy))
  exact Nat.card_le_card_of_injective f hinj

/-- For an index-two subgroup `H ≤ G`, if `x ∉ H` and `y ∉ H`, then `y - x ∈ H` and `x + y ∈ H`. -/
theorem sub_mem_of_notMem_index_two {H : AddSubgroup G} (hidx : H.index = 2)
    {x y : G} (hx : x ∉ H) (hy : y ∉ H) : y - x ∈ H := by
  classical
  have hcard : Nat.card (G ⧸ H) = 2 := hidx
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hfcard : Fintype.card (G ⧸ H) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have hx0 : (x : G ⧸ H) ≠ 0 := by
    intro h; exact hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  have hy0 : (y : G ⧸ H) ≠ 0 := by
    intro h; exact hy ((QuotientAddGroup.eq_zero_iff y).mp h)
  have hxy : (y : G ⧸ H) = (x : G ⧸ H) := by
    by_contra hne
    have h3 : ({0, (x : G ⧸ H), (y : G ⧸ H)} : Finset (G ⧸ H)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hne]
      · simp [Ne.symm hx0, Ne.symm hy0]
    have hle := Finset.card_le_univ ({0, (x : G ⧸ H), (y : G ⧸ H)} : Finset (G ⧸ H))
    omega
  have hsub : ((y - x : G) : G ⧸ H) = 0 := by
    rw [QuotientAddGroup.mk_sub, hxy, sub_self]
  exact (QuotientAddGroup.eq_zero_iff (y - x)).mp hsub

end RestrictedSumsetBasics

/-! ### Definition 1: Named External Hypotheses (2026 Preprints) -/

/-- **Hypothesis (HR3)** (3-Sumset Covering Lemma; Han–Ren 2023 / Chen–Hu–Huang–Zhao v3 Lemma 9):
For any finite abelian group `U` with `|U[2]| ≤ 4`, if `S ⊆ U` satisfies `|S| > max(0.4|U|, 102)`,
then either `Σ_3(S) = U` or `S` is contained in a coset of an index-two subgroup of `U`. -/
def HypothesisHR3 : Prop :=
  ∀ (U : Type*) [AddCommGroup U] [Fintype U] [DecidableEq U],
    Nat.card (twoTorsion U) ≤ 4 →
    ∀ (S : Finset U),
      (2 : ℝ) / 5 * (Fintype.card U : ℝ) < (S.card : ℝ) →
      102 < S.card →
      restrictedTripleSums S = Set.univ ∨ InIndexTwoCoset S

/-- **Hypothesis (HR-Odd)** (Odd-Order Restricted Sumset Covering; Han–Ren 2026 Thm. 1.1):
For any finite abelian group `G` of odd order `|G| > 605`, if `A ⊆ G` satisfies `|A| > |G|/3 + 1`,
then `Σ_j(A) = G` for every `4 ≤ j ≤ |A| - 4`. -/
def HypothesisHROdd : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G],
    Odd (Fintype.card G) →
    605 < Fintype.card G →
    ∀ (A : Finset G),
      (Fintype.card G : ℝ) / 3 + 1 < (A.card : ℝ) →
      ∀ j : ℕ, 4 ≤ j → j + 4 ≤ A.card →
        restrictedSumset A j = Set.univ

/-- **Hypothesis (Fan)** (Deep-Hole Extension Bound for Reed–Solomon Codes; Fan 2026,
arXiv:2610.31460v4, Theorem 1.1.1 under condition (v) for odd `q ≥ 2048`, translated to arcs by
Lemma 1.2.1 of the same paper): for an odd field size `q ≥ 2048`, a split rational normal curve
`R_d ⊂ PG(d, F_q)` (`r = d + 1 ≥ 4`) and `T ⊆ R_d(F_q)` of size `(q + 3)/2 ≤ b' ≤ q` with
`b' - (d + 1) ≥ max((208 q ln q)^(1/3), 608 ln q)`, no off-curve point `Q ∉ R_d` extends `T` to a
`(b' + 1)`-arc. The length condition `n ≥ (q + 3)/2` and the restriction `q ≥ 2048` are part of
condition (v) of the source. -/
def HypothesisFan : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ),
    3 ≤ d →
    Odd (Fintype.card F) → 2048 ≤ Fintype.card F →
    ∀ (T : Finset (Option F)) (Q : Fin (d + 1) → F),
      (Fintype.card F + 3) / 2 ≤ T.card →
      T.card ≤ Fintype.card F →
      ((208 * (Fintype.card F : ℝ) * Real.log (Fintype.card F)) ^ ((1 : ℝ) / 3) ≤
        (T.card : ℝ) - ((d + 1 : ℕ) : ℝ)) →
      (608 * Real.log (Fintype.card F) ≤ (T.card : ℝ) - ((d + 1 : ℕ) : ℝ)) →
      Q ∉ rationalNormalCone d →
      ¬ IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q})

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
