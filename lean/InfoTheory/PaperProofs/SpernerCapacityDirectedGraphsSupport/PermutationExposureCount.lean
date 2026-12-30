import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationFreshImage
import Mathlib.Tactic

/-! Successive exposure of permutation images with prescribed admissible sets. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Permutations agreeing with a given exposure history on the exposed domain. -/
def agreementPerms {V : Type*} [Fintype V] (base : Equiv.Perm V) (D : Finset V) :
    Finset (Equiv.Perm V) :=
  Finset.univ.filter (fun π : Equiv.Perm V => ∀ u ∈ D, π u = base u)

private theorem agreementPerms_extend_eq {V : Type*} [Fintype V]
    (base σ : Equiv.Perm V) (D : Finset V) (v y : V)
    (hσ : σ ∈ (agreementPerms base D).filter (fun π => π v = y)) :
    agreementPerms σ (insert v D) = (agreementPerms base D).filter (fun π => π v = y) := by
  have hm := Finset.mem_filter.mp hσ
  have hσD : ∀ u ∈ D, σ u = base u := (Finset.mem_filter.mp hm.1).2
  ext π
  constructor
  · intro hπ
    have h := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu =>
      (h u (Finset.mem_insert_of_mem hu)).trans (hσD u hu)⟩,
      (h v (Finset.mem_insert_self _ _)).trans hm.2⟩
  · intro hπ
    have h := Finset.mem_filter.mp hπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      exact h.2.trans hm.2.symm
    · exact ((Finset.mem_filter.mp h.1).2 u hu).trans (hσD u hu).symm

theorem agreementPerms_filter_le {V : Type*} [Fintype V]
    (base : Equiv.Perm V) (D : Finset V) (x : V) (hx : x ∉ D) (A : Finset V)
    {q : ℝ} (hq : 0 ≤ q) (hA : (A.card : ℝ) ≤ q * ((Fintype.card V - D.card : ℕ) : ℝ)) :
    (((agreementPerms base D).filter (fun π => π x ∈ A)).card : ℝ) ≤
      q * ((agreementPerms base D).card : ℝ) := by
  let R := Finset.univ \ D.image base
  have hR : R.card = Fintype.card V - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ base.injective]
  have hpos : 0 < (R.card : ℝ) := by
    have hmem : base x ∈ R := by
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro h
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
      exact hx (base.injective he ▸ hu)
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hcount := perm_fresh_image_after_restriction base D x hx A
  change ((agreementPerms base D).filter (fun π => π x ∈ A)).card * R.card =
    (A ∩ R).card * (agreementPerms base D).card at hcount
  have hcountR : (((agreementPerms base D).filter (fun π => π x ∈ A)).card : ℝ) * (R.card : ℝ) =
      ((A ∩ R).card : ℝ) * ((agreementPerms base D).card : ℝ) := by exact_mod_cast hcount
  have hsub : ((A ∩ R).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [hcountR, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hsub.trans (by simpa only [hR] using hA)) (Nat.cast_nonneg _)

/-- Exposing fresh coordinates one at a time bounds the fraction of
permutations satisfying all the admissibility tests. -/
theorem perm_exposure_count_le {V : Type*} [Fintype V] (base : Equiv.Perm V)
    (D L : Finset V) (hDL : Disjoint D L) (A : V → Finset V) {q : ℝ} (hq : 0 ≤ q)
    (hA : ∀ x ∈ L,
      ((A x).card : ℝ) ≤ q * ((Fintype.card V - (D.card + L.card - 1) : ℕ) : ℝ)) :
    let S := agreementPerms base D
    ((S.filter (fun π => ∀ x ∈ L, π x ∈ A x)).card : ℝ) ≤ q ^ L.card * (S.card : ℝ) := by
  induction L using Finset.induction_on generalizing D base with
  | empty => simp
  | @insert x L hx ih =>
    intro S
    let P (π : Equiv.Perm V) := ∀ u ∈ insert x L, π u ∈ A u
    let G := S.filter P
    have hxD : x ∉ D := fun h => Finset.disjoint_left.mp hDL h (Finset.mem_insert_self _ _)
    have hDxL : Disjoint (insert x D) L := by
      apply Finset.disjoint_left.mpr
      intro u hu hL
      rcases Finset.mem_insert.mp hu with rfl | hD
      · exact hx hL
      · exact Finset.disjoint_left.mp hDL hD (Finset.mem_insert_of_mem hL)
    have hsmall : ∀ u ∈ L, ((A u).card : ℝ) ≤
        q * ((Fintype.card V - ((insert x D).card + L.card - 1) : ℕ) : ℝ) := by
      intro u hu
      have h := hA u (Finset.mem_insert_of_mem hu)
      simpa only [Finset.card_insert_of_notMem hxD, Finset.card_insert_of_notMem hx,
        Nat.add_assoc, Nat.add_comm 1 L.card] using h
    have hxAllowed : ((A x).card : ℝ) ≤ q * ((Fintype.card V - D.card : ℕ) : ℝ) := by
      refine (hA x (Finset.mem_insert_self _ _)).trans ?_
      rw [Finset.card_insert_of_notMem hx]
      apply mul_le_mul_of_nonneg_left _ hq
      exact_mod_cast Nat.sub_le_sub_left (by omega : D.card ≤ D.card + (L.card + 1) - 1)
        (Fintype.card V)
    have hG (π : Equiv.Perm V) (hπ : π ∈ G) : π x ∈ A x :=
      (Finset.mem_filter.mp hπ).2 x (Finset.mem_insert_self _ _)
    have hcardG : G.card = ∑ y ∈ A x, (G.filter (fun π => π x = y)).card :=
      Finset.card_eq_sum_card_fiberwise hG
    have hfiber (y : V) (hy : y ∈ A x) :
        ((G.filter (fun π => π x = y)).card : ℝ) ≤
          q ^ L.card * ((S.filter (fun π => π x = y)).card : ℝ) := by
      let Y := S.filter (fun π => π x = y)
      by_cases hY : Y.Nonempty
      · obtain ⟨σ, hσ⟩ := hY
        have hEq : agreementPerms σ (insert x D) = Y :=
          agreementPerms_extend_eq base σ D x y hσ
        have hGF : G.filter (fun π => π x = y) = Y.filter (fun π => ∀ u ∈ L, π u ∈ A u) := by
          ext π
          simp only [G, P, Y, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hπ, hP⟩, he⟩
            exact ⟨⟨hπ, he⟩, fun u hu => hP u (Finset.mem_insert_of_mem hu)⟩
          · rintro ⟨⟨hπ, he⟩, hP⟩
            refine ⟨⟨hπ, ?_⟩, he⟩
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu
            · rwa [he]
            · exact hP u hu
        change ((G.filter (fun π => π x = y)).card : ℝ) ≤ q ^ L.card * (Y.card : ℝ)
        rw [hGF, ← hEq]
        exact ih σ (insert x D) hDxL hsmall
      · have hy0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
        have hsubset : G.filter (fun π => π x = y) ⊆ Y := by
          intro π hπ
          have h := Finset.mem_filter.mp hπ
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1, h.2⟩
        have hg0 : G.filter (fun π => π x = y) = ∅ :=
          Finset.subset_empty.mp (hy0 ▸ hsubset)
        change ((G.filter (fun π => π x = y)).card : ℝ) ≤ q ^ L.card * (Y.card : ℝ)
        simp [hg0, hy0]
    change (G.card : ℝ) ≤ q ^ (insert x L).card * (S.card : ℝ)
    rw [hcardG, Nat.cast_sum, Finset.card_insert_of_notMem hx]
    calc
      _ ≤ ∑ y ∈ A x, q ^ L.card * ((S.filter (fun π => π x = y)).card : ℝ) :=
        Finset.sum_le_sum (fun y hy => hfiber y hy)
      _ = q ^ L.card * ((S.filter (fun π => π x ∈ A x)).card : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum,
          Finset.sum_card_fiberwise_eq_card_filter S (A x) (fun π => π x)]
      _ ≤ q ^ L.card * (q * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (agreementPerms_filter_le base D x hxD (A x) hq hxAllowed)
          (pow_nonneg hq _)
      _ = _ := by rw [pow_succ, mul_assoc]

/-- Exposing the center first allows the admissible leaf labels to depend on
its image. The leaves remain fresh under the extended history. -/
theorem perm_exposure_with_center {V : Type*} [Fintype V] (base : Equiv.Perm V)
    (D L : Finset V) (v : V) (hDL : Disjoint (insert v D) L)
    (B : Finset V) (A : V → V → Finset V) {q : ℝ} (hq : 0 ≤ q)
    (hA : ∀ y ∈ B, ∀ x ∈ L,
      ((A y x).card : ℝ) ≤ q * ((Fintype.card V - ((insert v D).card + L.card - 1) : ℕ) : ℝ)) :
    let S := agreementPerms base D
    (((S.filter (fun π => π v ∈ B ∧ ∀ x ∈ L, π x ∈ A (π v) x)).card : ℝ)) ≤
      q ^ L.card * ((S.filter (fun π => π v ∈ B)).card : ℝ) := by
  intro S
  let G := S.filter (fun π => π v ∈ B ∧ ∀ x ∈ L, π x ∈ A (π v) x)
  have hG (π : Equiv.Perm V) (hπ : π ∈ G) : π v ∈ B := (Finset.mem_filter.mp hπ).2.1
  have hcardG : G.card = ∑ y ∈ B, (G.filter (fun π => π v = y)).card :=
    Finset.card_eq_sum_card_fiberwise hG
  have hfiber (y : V) (hy : y ∈ B) :
      ((G.filter (fun π => π v = y)).card : ℝ) ≤
        q ^ L.card * ((S.filter (fun π => π v = y)).card : ℝ) := by
    let Y := S.filter (fun π => π v = y)
    by_cases hY : Y.Nonempty
    · obtain ⟨σ, hσ⟩ := hY
      have hEq : agreementPerms σ (insert v D) = Y :=
        agreementPerms_extend_eq base σ D v y hσ
      have hGF : G.filter (fun π => π v = y) = Y.filter (fun π => ∀ x ∈ L, π x ∈ A y x) := by
        ext π
        simp only [G, Y, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hπ, _, hP⟩, he⟩
          exact ⟨⟨hπ, he⟩, by simpa only [he] using hP⟩
        · rintro ⟨⟨hπ, he⟩, hP⟩
          exact ⟨⟨hπ, by rwa [he], by simpa only [he] using hP⟩, he⟩
      change ((G.filter (fun π => π v = y)).card : ℝ) ≤ q ^ L.card * (Y.card : ℝ)
      rw [hGF, ← hEq]
      exact perm_exposure_count_le σ (insert v D) L hDL (A y) hq (hA y hy)
    · have hy0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
      have hsubset : G.filter (fun π => π v = y) ⊆ Y := by
        intro π hπ
        have h := Finset.mem_filter.mp hπ
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1, h.2⟩
      have hg0 : G.filter (fun π => π v = y) = ∅ :=
        Finset.subset_empty.mp (hy0 ▸ hsubset)
      change ((G.filter (fun π => π v = y)).card : ℝ) ≤ q ^ L.card * (Y.card : ℝ)
      simp [hg0, hy0]
  change (G.card : ℝ) ≤ _
  rw [hcardG, Nat.cast_sum]
  calc
    _ ≤ ∑ y ∈ B, q ^ L.card * ((S.filter (fun π => π v = y)).card : ℝ) :=
      Finset.sum_le_sum (fun y hy => hfiber y hy)
    _ = _ := by
      rw [← Finset.mul_sum, ← Nat.cast_sum,
        Finset.sum_card_fiberwise_eq_card_filter S B (fun π => π v)]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
