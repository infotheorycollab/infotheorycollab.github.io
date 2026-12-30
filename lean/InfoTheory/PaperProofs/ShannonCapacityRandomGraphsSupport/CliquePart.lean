import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Rect
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Combinatorial tools for clique partitions
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

section cp
variable {V : Type*} [DecidableEq V]

/-- `S` is partitioned into at most `Q` cliques of size at most `B`; the classes are the level sets
of the labelling `f`. -/
def CliquePartition (G : SimpleGraph V) (S : Finset V) (Q B : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ S, f v < Q) ∧
    ∀ i, G.IsClique ((S.filter fun v => f v = i : Finset V) : Set V) ∧
      (S.filter fun v => f v = i).card ≤ B

lemma CliquePartition.mono {G : SimpleGraph V} {S : Finset V} {Q Q' B B' : ℕ}
    (h : CliquePartition G S Q B) (hQ : Q ≤ Q') (hB : B ≤ B') : CliquePartition G S Q' B' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, fun v hv => (h1 v hv).trans_le hQ, fun i => ⟨(h2 i).1, (h2 i).2.trans hB⟩⟩

lemma cp_empty (G : SimpleGraph V) (Q B : ℕ) : CliquePartition G ∅ Q B :=
  ⟨fun _ => 0, by simp, fun i => by simp⟩

lemma cp_union {G : SimpleGraph V} {S1 S2 : Finset V} {Q1 Q2 B : ℕ}
    (h1 : CliquePartition G S1 Q1 B) (h2 : CliquePartition G S2 Q2 B) :
    CliquePartition G (S1 ∪ S2) (Q1 + Q2) B := by
  obtain ⟨f1, hf1, hg1⟩ := h1
  obtain ⟨f2, hf2, hg2⟩ := h2
  refine ⟨fun v => if v ∈ S1 then f1 v else Q1 + f2 v, ?_, fun i => ?_⟩
  · intro v hv
    dsimp only
    by_cases h : v ∈ S1
    · rw [ite_eq_left h]; have := hf1 v h; omega
    · rw [ite_eq_right h]
      have := hf2 v ((Finset.mem_union.1 hv).resolve_left h); omega
  · rcases Nat.lt_or_ge i Q1 with hi | hi
    · have hsub : ((S1 ∪ S2).filter fun v => (if v ∈ S1 then f1 v else Q1 + f2 v) = i) ⊆
          S1.filter fun v => f1 v = i := by
        intro v hv
        obtain ⟨-, hv⟩ := Finset.mem_filter.1 hv
        by_cases h : v ∈ S1
        · rw [ite_eq_left h] at hv; exact Finset.mem_filter.2 ⟨h, hv⟩
        · rw [ite_eq_right h] at hv; omega
      exact ⟨(hg1 i).1.subset (by exact_mod_cast hsub), (Finset.card_le_card hsub).trans (hg1 i).2⟩
    · have hsub : ((S1 ∪ S2).filter fun v => (if v ∈ S1 then f1 v else Q1 + f2 v) = i) ⊆
          S2.filter fun v => f2 v = i - Q1 := by
        intro v hv
        obtain ⟨hv1, hv⟩ := Finset.mem_filter.1 hv
        by_cases h : v ∈ S1
        · rw [ite_eq_left h] at hv; have := hf1 v h; omega
        · rw [ite_eq_right h] at hv
          exact Finset.mem_filter.2 ⟨(Finset.mem_union.1 hv1).resolve_left h, by omega⟩
      exact ⟨(hg2 _).1.subset (by exact_mod_cast hsub), (Finset.card_le_card hsub).trans (hg2 _).2⟩

lemma cp_biUnion {G : SimpleGraph V} {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (Z : ι → Finset V) (Q : ι → ℕ) {B : ℕ} (h : ∀ i ∈ I, CliquePartition G (Z i) (Q i) B) :
    CliquePartition G (I.biUnion Z) (∑ i ∈ I, Q i) B := by
  induction I using Finset.induction_on with
  | empty => simpa using cp_empty G 0 B
  | insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact cp_union (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma cp_singletons (G : SimpleGraph V) (S : Finset V) : CliquePartition G S S.card 1 := by
  refine ⟨fun v => if h : v ∈ S then (S.equivFin ⟨v, h⟩).1 else 0, fun v hv => ?_, fun i => ?_⟩
  · simp only [dite_eq_left hv]; exact (S.equivFin ⟨v, hv⟩).2
  · have hone : ∀ u ∈ S.filter fun v => (if h : v ∈ S then (S.equivFin ⟨v, h⟩).1 else 0) = i,
        ∀ v ∈ S.filter fun v => (if h : v ∈ S then (S.equivFin ⟨v, h⟩).1 else 0) = i, u = v := by
      intro u hu v hv
      obtain ⟨hu, hu'⟩ := Finset.mem_filter.1 hu
      obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
      rw [dite_eq_left hu] at hu'
      rw [dite_eq_left hv] at hv'
      have := S.equivFin.injective (Fin.ext (hu'.trans hv'.symm))
      exact congrArg Subtype.val this
    exact ⟨fun u hu v hv huv => absurd (hone u hu v hv) huv, Finset.card_le_one.2 hone⟩

lemma cp_clique {G : SimpleGraph V} {K : Finset V} (hK : G.IsClique (K : Set V)) {B : ℕ}
    (hB : K.card ≤ B) : CliquePartition G K 1 B :=
  ⟨fun _ => 0, fun _ _ => by simp, fun i =>
    ⟨hK.subset (by exact_mod_cast Finset.filter_subset _ _),
      (Finset.card_filter_le _ _).trans hB⟩⟩

end cp

section transversal
variable {V : Type*} [DecidableEq V] {ι : Type*} [DecidableEq ι]

/-- Few vertices of `A` have less than a `δ` fraction of any large subset of `B` as neighbours. -/
def GoodPair (G : SimpleGraph V) [DecidableRel G.Adj] (θ δ : ℝ) (A B : Finset V) : Prop :=
  ∀ Y ⊆ B, θ ≤ Y.card → ∀ X ⊆ A,
    (∀ v ∈ X, ((Y.filter fun y => G.Adj v y).card : ℝ) < δ * Y.card) → (X.card : ℝ) < θ

lemma GoodPair.mono {G : SimpleGraph V} [DecidableRel G.Adj] {θ δ : ℝ} {A B A' B' : Finset V}
    (h : GoodPair G θ δ A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : GoodPair G θ δ A' B' :=
  fun Y hY hYc X hX hv => h Y (hY.trans hB) hYc X (hX.trans hA) hv

/-- Greedy extraction of a transversal clique from pairwise good sets. -/
lemma exists_transversal [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {b : ℕ} (J : Finset ι) :
    ∀ (Z : ι → Finset V) (z : ℝ), J.card ≤ b →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → GoodPair G θ δ (Z i) (Z j)) →
    b * θ < z * δ ^ J.card → (∀ j ∈ J, z ≤ (Z j).card) →
    ∃ f : ι → V, (∀ j ∈ J, f j ∈ Z j) ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → G.Adj (f i) (f j) := by
  induction J using Finset.induction_on with
  | empty => exact fun _ _ _ _ _ _ => ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  | insert a J ha ih =>
    intro Z z hJb hgood hz hZ
    rw [Finset.card_insert_of_notMem ha] at hJb hz
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    have hbθ : 0 ≤ b * θ := by positivity
    have hz0 : 0 < z := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hδ (J.card + 1))
      linarith
    have hzz : z * δ ^ (J.card + 1) ≤ z := mul_le_of_le_one_right hz0.le (pow_le_one₀ hδ hδ1)
    have hθz : θ ≤ z := by nlinarith
    let bad : ι → Finset V := fun j =>
      (Z a).filter fun v => (((Z j).filter fun y => G.Adj v y).card : ℝ) < δ * (Z j).card
    have hbad : ∀ j ∈ J, ((bad j).card : ℝ) ≤ θ := fun j hj =>
      (hgood a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj)) (Z j) (le_refl _)
        (hθz.trans (hZ j (Finset.mem_insert_of_mem hj))) (bad j) (Finset.filter_subset _ _)
        fun v hv => (Finset.mem_filter.1 hv).2).le
    have hunion : ((J.biUnion bad).card : ℝ) < (Z a).card := by
      have h1 : ((J.biUnion bad).card : ℝ) ≤ J.card * θ := by
        have h2 : (J.biUnion bad).card ≤ ∑ j ∈ J, (bad j).card := Finset.card_biUnion_le
        calc ((J.biUnion bad).card : ℝ) ≤ ∑ j ∈ J, ((bad j).card : ℝ) := by exact_mod_cast h2
          _ ≤ _ := by rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hbad
      have h2 : (J.card : ℝ) ≤ b := by exact_mod_cast (by omega : J.card ≤ b)
      have h3 := hZ a (Finset.mem_insert_self _ _)
      nlinarith [mul_le_mul_of_nonneg_right h2 hθ]
    obtain ⟨v, hvZ, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by exact_mod_cast hunion : (J.biUnion bad).card < (Z a).card)
    have hvj : ∀ j ∈ J, δ * z ≤ (((Z j).filter fun y => G.Adj v y).card : ℝ) := by
      intro j hj
      by_contra! h
      refine hv (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨hvZ, h.trans_le ?_⟩⟩)
      exact mul_le_mul_of_nonneg_left (hZ j (Finset.mem_insert_of_mem hj)) hδ
    obtain ⟨f, hf1, hf2⟩ := ih (fun j => (Z j).filter fun y => G.Adj v y) (δ * z) (by omega)
      (fun i hi j hj hij => (hgood i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
        hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (by rw [pow_succ] at hz; linarith) hvj
    have hna : ∀ j ∈ J, j ≠ a := fun j hj h => ha (h ▸ hj)
    refine ⟨Function.update f a v, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (hna j hj)]
        exact (Finset.mem_filter.1 (hf1 j hj)).1
    · intro i hi0 j hj0 hij
      rcases Finset.mem_insert.1 hi0 with rfl | hi <;> rcases Finset.mem_insert.1 hj0 with rfl | hj
      · exact absurd rfl hij
      · rw [Function.update_self, Function.update_of_ne (hna j hj)]
        exact (Finset.mem_filter.1 (hf1 j hj)).2
      · rw [Function.update_self, Function.update_of_ne (hna i hi)]
        exact (Finset.mem_filter.1 (hf1 i hi)).2.symm
      · rw [Function.update_of_ne (hna i hi),
          Function.update_of_ne (hna j hj)]
        exact hf2 i hi j hj hij

/-- Packing transversal cliques into at most `b` pairwise good sets of nearly equal size. -/
lemma pack_group [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {b zn : ℕ} (hb : 1 ≤ b)
    (hz : b * θ < zn * δ ^ b) (J : Finset ι) (hJ : J.card ≤ b) (c : ℕ) :
    ∀ Z : ι → Finset V, (∀ i ∈ J, ∀ j ∈ J, i ≠ j → GoodPair G θ δ (Z i) (Z j)) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Z i) (Z j)) →
    (∀ j ∈ J, c ≤ (Z j).card ∧ (Z j).card ≤ c + 1) →
    CliquePartition G (J.biUnion Z) (c + J.card * (zn + 1)) b := by
  have hsmall : ∀ c' ≤ zn, ∀ Z : ι → Finset V, (∀ j ∈ J, (Z j).card ≤ c' + 1) → ∀ q : ℕ,
      CliquePartition G (J.biUnion Z) (q + J.card * (zn + 1)) b := by
    intro c' hc' Z hZ q
    refine (cp_singletons G _).mono ?_ hb
    refine (Finset.card_biUnion_le_card_mul _ _ (zn + 1) fun j hj => ?_).trans (by omega)
    have := hZ j hj; omega
  induction c with
  | zero => exact fun Z _ _ hZ => hsmall 0 (Nat.zero_le _) Z (fun j hj => (hZ j hj).2) 0
  | succ c ih =>
    intro Z hgood hdisj hZ
    rcases Nat.lt_or_ge (c + 1) zn with h | h
    · exact hsmall (c + 1) h.le Z (fun j hj => (hZ j hj).2) _
    · have hz' : b * θ < zn * δ ^ J.card := hz.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hδ hδ1 hJ) (Nat.cast_nonneg _))
      obtain ⟨f, hf1, hf2⟩ := exists_transversal hθ hδ hδ1 J Z zn hJ hgood hz'
        (fun j hj => by exact_mod_cast h.trans (hZ j hj).1)
      have hK : G.IsClique ((J.image f : Finset V) : Set V) := by
        intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
        exact hf2 i hi j hj fun h => huv (by rw [h])
      have h1 := ih (fun j => (Z j).erase (f j))
        (fun i hi j hj hij => (hgood i hi j hj hij).mono (Finset.erase_subset _ _)
          (Finset.erase_subset _ _))
        (fun i hi j hj hij => (hdisj i hi j hj hij).mono (Finset.erase_subset _ _)
          (Finset.erase_subset _ _))
        (fun j hj => by
          rw [Finset.card_erase_of_mem (hf1 j hj)]; have := hZ j hj; omega)
      have h2 := cp_union (cp_clique hK (Finset.card_image_le.trans hJ)) h1
      have hU : J.biUnion Z = J.image f ∪ J.biUnion fun j => (Z j).erase (f j) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨j, hj, hv⟩
          by_cases hvf : v = f j
          · exact Or.inl ⟨j, hj, hvf.symm⟩
          · exact Or.inr ⟨j, hj, hvf, hv⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, -, hv⟩)
          · exact ⟨j, hj, hf1 j hj⟩
          · exact ⟨j, hj, hv⟩
      rw [hU]
      exact h2.mono (by omega) le_rfl

/-- Splitting a pairwise good family into groups of size `b`. -/
lemma pack_family [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {b zn : ℕ} (hb : 1 ≤ b)
    (hz : b * θ < zn * δ ^ b) (s : ℕ) (Z : ι → Finset V) (N : ℕ) :
    ∀ J : Finset ι, J.card ≤ N → (∀ i ∈ J, ∀ j ∈ J, i ≠ j → GoodPair G θ δ (Z i) (Z j)) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Z i) (Z j)) →
    (∀ j ∈ J, s ≤ (Z j).card ∧ (Z j).card ≤ s + 1) →
    CliquePartition G (J.biUnion Z) ((J.card / b + 1) * s + J.card * (zn + 1)) b := by
  induction N with
  | zero =>
    intro J hJ _ _ _
    have : J = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this; simpa using cp_empty G _ b
  | succ N ih =>
    intro J hJ hgood hdisj hZ
    rcases le_or_gt J.card b with h | h
    · exact (pack_group hθ hδ hδ1 hb hz J h s Z hgood hdisj hZ).mono
        (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _) le_rfl
    · obtain ⟨J1, hJ1, hJ1c⟩ := Finset.exists_subset_card_eq h.le
      have hJ2c : (J \ J1).card = J.card - b := by rw [Finset.card_sdiff_of_subset hJ1, hJ1c]
      have h1 := pack_group hθ hδ hδ1 hb hz J1 hJ1c.le s Z
        (fun i hi j hj => hgood i (hJ1 hi) j (hJ1 hj)) (fun i hi j hj => hdisj i (hJ1 hi) j (hJ1 hj))
        (fun j hj => hZ j (hJ1 hj))
      have hs : ∀ {i}, i ∈ J \ J1 → i ∈ J := fun hi => (Finset.mem_sdiff.1 hi).1
      have h2 := ih (J \ J1) (by omega) (fun i hi j hj => hgood i (hs hi) j (hs hj))
        (fun i hi j hj => hdisj i (hs hi) j (hs hj)) (fun j hj => hZ j (hs hj))
      have h3 := cp_union h1 h2
      rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hJ1, hJ1c, hJ2c] at h3
      refine h3.mono (le_of_eq ?_) le_rfl
      obtain ⟨r, hr⟩ : ∃ r, J.card = r + b := ⟨J.card - b, by omega⟩
      rw [hr, Nat.add_sub_cancel, Nat.add_div_right _ (by omega)]
      ring

/-- Degenerate graphs have small proper colourings. -/
lemma exists_coloring (H : ι → ι → Prop) [DecidableRel H] (hsymm : ∀ i j, H i j → H j i) (D : ℕ)
    (P : Finset ι) :
    (∀ U ⊆ P, U.Nonempty → ∃ u ∈ U, (U.filter fun w => H u w).card ≤ D) →
    ∃ c : ι → ℕ, (∀ u ∈ P, c u < D + 1) ∧ ∀ u ∈ P, ∀ w ∈ P, u ≠ w → H u w → c u ≠ c w := by
  induction P using Finset.strongInduction with
  | H P ih =>
    intro hdeg
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨u, hu, hud⟩ := hdeg P (le_refl _) hP
    obtain ⟨c, hc1, hc2⟩ := ih (P.erase u) (Finset.erase_ssubset hu)
      (fun U hU hUn => hdeg U (hU.trans (Finset.erase_subset _ _)) hUn)
    have hlt : ((P.filter fun w => H u w).image c).card < (Finset.range (D + 1)).card := by
      rw [Finset.card_range]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans hud)
    obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hne : ∀ w ∈ P, H u w → a ≠ c w := fun w hw hH h =>
      ha' (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hH⟩, h.symm⟩)
    refine ⟨Function.update c u a, ?_, ?_⟩
    · intro v hv
      by_cases h : v = u
      · subst h; rw [Function.update_self]; exact Finset.mem_range.1 ha
      · rw [Function.update_of_ne h]; exact hc1 v (Finset.mem_erase.2 ⟨h, hv⟩)
    · intro v hv w hw hvw hH
      by_cases h : v = u
      · subst h
        rw [Function.update_self, Function.update_of_ne hvw.symm]
        exact hne w hw hH
      · rw [Function.update_of_ne h]
        by_cases h' : w = u
        · subst h'
          rw [Function.update_self]
          exact (hne v hv (hsymm _ _ hH)).symm
        · rw [Function.update_of_ne h']
          exact hc2 v (Finset.mem_erase.2 ⟨h, hv⟩) w (Finset.mem_erase.2 ⟨h', hw⟩) hvw hH

end transversal

section uniform
variable {V : Type*} [DecidableEq V]

/-- Regular pairs of density at least `d` are good. -/
lemma goodPair_of_uniform {G : SimpleGraph V} [DecidableRel G.Adj] {η d θ : ℝ} (hη : 0 < η)
    (hηd : η ≤ d / 2) {A B : Finset V} (hU : G.IsUniform η A B)
    (hd : d ≤ (G.edgeDensity A B : ℝ)) (hθ : 0 < θ) (hA : (A.card : ℝ) * η ≤ θ)
    (hB : (B.card : ℝ) * η ≤ θ) : GoodPair G θ (d / 2) A B := by
  intro Y hY hYc X hX hv
  by_contra! hXc
  have h1 := hU hX hY (hA.trans hXc) (hB.trans hYc)
  have hX0 : (0 : ℝ) < X.card := hθ.trans_le hXc
  have hY0 : (0 : ℝ) < Y.card := hθ.trans_le hYc
  have h2 : d / 2 < (G.edgeDensity X Y : ℝ) := by
    have := (abs_lt.1 h1).1; linarith
  have h3 : ((G.edgeDensity X Y : ℚ) : ℝ) = (G.interedges X Y).card / (X.card * Y.card) := by
    unfold SimpleGraph.edgeDensity Rel.edgeDensity SimpleGraph.interedges
    push_cast; rfl
  rw [h3, lt_div_iff₀ (by positivity)] at h2
  have h4 : ((G.interedges X Y).card : ℝ) =
      ∑ v ∈ X, ((Y.filter fun y => G.Adj v y).card : ℝ) := by
    rw [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]
    push_cast
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]; push_cast; rfl
  have h5 : ∑ v ∈ X, ((Y.filter fun y => G.Adj v y).card : ℝ) ≤ X.card * (d / 2 * Y.card) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hvX => (hv v hvX).le
  rw [h4] at h2
  linarith

end uniform

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
