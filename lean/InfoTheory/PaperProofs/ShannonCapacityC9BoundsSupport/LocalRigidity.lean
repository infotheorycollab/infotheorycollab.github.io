import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidityPart1
import Mathlib.Tactic

/-!
# Local Rigidity Part 2: `K_4`-Free Overlap Graph (Lemma 5) and All-Dimension Rigidity (Theorem 3)

Formalizes:
* Lemma 5 (`lem:k4free`):
  - `overlap_inter_le_mi`: pairwise neighborhood overlap `|D(K_a) ∩ D(K_b)| ≤ mi(s_a, s_b)`.
  - `overlap_graph_k4_free`: the overlap graph on two-block groups is `K_4`-free.
  - `component_card_le_four` & `component_deficit_bound`: every connected component `H` has
    `|V(H)| ≤ 4` (via a direct algebraic proof for `K_{1,1,3}` and `K_{1,2,2}`) and
    `8 * |X₂(H)| + 11 ≤ 3 * |D(H)|`.
  - `total_x2_deficit`: `8 * |X₂| + 11 ≤ 3 * |D₂|` whenever `X₂` is nonempty.
* Theorem 3 (`thm:local-rigidity`):
  - `local_optimality_and_rigidity`: for every `k ≥ 1`, any product `Q = B₁ × ⋯ × B_k` of
    maximum planes `B_r ∈ ℬ`, and any independent set `S` with `|Q \ S| ≤ 26`:
    `S ≠ Q → |S| < 81^k` and `¬(S ⊆ Q) → |S| ≤ 81^k - 2`.
  - `sharpness_witness_54`: for every `k ≥ 1`, an explicit independent set `S ≠ Q` with
    `|S| = 81^k` and `|Q \ S| = 54`.
  - `exact_radius_k1`: at `k = 1`, `|B \ S| ≤ 53` and `S ≠ B` imply `|S| < 81`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidity

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.NearMaxClassification
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidityPart1

/-! ## Pairwise Overlap Bound `mi(s_a, s_b)` and Combinatorial Arithmetic for `m = 1, 2, 3, 4, 5` -/

/-- Pairwise maximum intersection bound `mi(s_a, s_b)`. -/
def mi (sa sb : ℕ) : ℕ :=
  if sa = 9 ∧ sb = 9 then 2 else min (sa / 3) (sb / 3)

/-- Valid sizes `s ∈ {9} ∪ [12, 26]` for a single two-block group. -/
def isValidS (s : ℕ) : Prop := s = 9 ∨ (12 ≤ s ∧ s ≤ 26)

/-- Valid sizes `s ∈ S₂₀ = {9, 12, 13, ..., 20}` for a group in a multi-group component. -/
def isValidS20 (s : ℕ) : Prop := s = 9 ∨ (12 ≤ s ∧ s ≤ 20)

/-- `m = 1`: `8 * b(s) + 11 ≤ 3 * s` for all `s ∈ {9} ∪ [12, 26]`. -/
lemma deficit_m1 {s : ℕ} (hs : isValidS s) : 8 * bBound s + 11 ≤ 3 * s := by
  rcases hs with rfl | ⟨h1, h2⟩
  · decide
  · interval_cases s <;> decide

/-- For any `s ∈ S₂₀`, `8 * b(s) + 16 ≤ 3 * s`. -/
lemma deficit_s20_16 {s : ℕ} (hs : isValidS20 s) : 8 * bBound s + 16 ≤ 3 * s := by
  rcases hs with rfl | ⟨h1, h2⟩
  · decide
  · interval_cases s <;> decide

/-- `m = 2`: for any `s₁, s₂ ∈ S₂₀`, `8 * (b(s₁) + b(s₂)) + 11 ≤ 3 * (s₁ + s₂ - mi s₁ s₂)`. -/
lemma deficit_m2 {s₁ s₂ : ℕ} (h1 : isValidS20 s₁) (h2 : isValidS20 s₂) :
    8 * (bBound s₁ + bBound s₂) + 11 ≤ 3 * (s₁ + s₂ - mi s₁ s₂) := by
  have hd1 := deficit_s20_16 h1
  have hd2 := deficit_s20_16 h2
  have hmi : mi s₁ s₂ ≤ 6 := by
    unfold mi; split_ifs <;> rcases h1 with rfl | ⟨_, _⟩ <;> rcases h2 with rfl | ⟨_, _⟩ <;> omega
  omega

/-- `m = 3`: for sorted `s₀ ≥ s₁ ≥ s₂` in `S₂₀`, if `lb ≤ 26` then `8 * ∑ b + 11 ≤ 3 * lb`. -/
private lemma deficit_m3_aux :
    ∀ s0 ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ),
    ∀ s1 ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ), s1 ≤ s0 →
    ∀ s2 ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ), s2 ≤ s1 →
      let lb := s0 + (s1 - mi s0 s1) + (s2 - mi s0 s2 - mi s1 s2)
      lb ≤ 26 → 8 * (bBound s0 + bBound s1 + bBound s2) + 11 ≤ 3 * lb := by
  decide +kernel

private lemma mem_S20_list {s : ℕ} (hs : isValidS20 s) :
    s ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ) := by
  rcases hs with rfl | ⟨h1, h2⟩
  · decide
  · interval_cases s <;> decide

lemma deficit_m3 {s0 s1 s2 : ℕ} (h0 : isValidS20 s0) (h1 : isValidS20 s1) (h2 : isValidS20 s2)
    (hle01 : s1 ≤ s0) (hle12 : s2 ≤ s1)
    (hlb26 : s0 + (s1 - mi s0 s1) + (s2 - mi s0 s2 - mi s1 s2) ≤ 26) :
    8 * (bBound s0 + bBound s1 + bBound s2) + 11 ≤
      3 * (s0 + (s1 - mi s0 s1) + (s2 - mi s0 s2 - mi s1 s2)) :=
  deficit_m3_aux s0 (mem_S20_list h0) s1 (mem_S20_list h1) hle01 s2 (mem_S20_list h2) hle12 hlb26

/-- `m = 4` (`K_4 - e`, non-edge between `2` and `3`, with `s1 ≤ s0` and `s3 ≤ s2`):
    using the maximum of the two orderings `[2, 3, 0, 1]` and `[0, 2, 3, 1]`. -/
private lemma deficit_m4_aux :
    ∀ s0 ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ),
    ∀ s1 ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ), s1 ≤ s0 →
    ∀ s2 ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ),
    ∀ s3 ∈ ([9, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ), s3 ≤ s2 →
      let lb1 := s2 + s3 + (s0 - mi s2 s0 - mi s3 s0) + (s1 - mi s2 s1 - mi s3 s1 - mi s0 s1)
      let lb2 := s0 + (s2 - mi s0 s2) + (s3 - mi s0 s3) + (s1 - mi s0 s1 - mi s2 s1 - mi s3 s1)
      let lb := max lb1 lb2
      lb ≤ 26 → 8 * (bBound s0 + bBound s1 + bBound s2 + bBound s3) + 11 ≤ 3 * lb := by
  decide +kernel

lemma deficit_m4 {s0 s1 s2 s3 : ℕ}
    (h0 : isValidS20 s0) (h1 : isValidS20 s1) (h2 : isValidS20 s2) (h3 : isValidS20 s3)
    (hle01 : s1 ≤ s0) (hle23 : s3 ≤ s2)
    (hlb26 : max (s2 + s3 + (s0 - mi s2 s0 - mi s3 s0) + (s1 - mi s2 s1 - mi s3 s1 - mi s0 s1))
                 (s0 + (s2 - mi s0 s2) + (s3 - mi s0 s3) + (s1 - mi s0 s1 - mi s2 s1 - mi s3 s1)) ≤ 26) :
    8 * (bBound s0 + bBound s1 + bBound s2 + bBound s3) + 11 ≤
      3 * max (s2 + s3 + (s0 - mi s2 s0 - mi s3 s0) + (s1 - mi s2 s1 - mi s3 s1 - mi s0 s1))
              (s0 + (s2 - mi s0 s2) + (s3 - mi s0 s3) + (s1 - mi s0 s1 - mi s2 s1 - mi s3 s1)) :=
  deficit_m4_aux s0 (mem_S20_list h0) s1 (mem_S20_list h1) hle01
    s2 (mem_S20_list h2) s3 (mem_S20_list h3) hle23 hlb26

/-- Purely algebraic `m = 5` impossibility, Case 1 (independent set of size 3: `{a, b, c}`):
    putting `a, b, c, d` in order gives `≥ 28 > 26`. -/
lemma m5_indep3_ge_28 {sa sb sc sd : ℕ}
    (ha : isValidS20 sa) (hb : isValidS20 sb) (hc : isValidS20 sc) (hd : isValidS20 sd) :
    28 ≤ sa + sb + sc + (sd - mi sa sd - mi sb sd - mi sc sd) := by
  unfold mi
  rcases ha with rfl | ⟨_, _⟩ <;> rcases hb with rfl | ⟨_, _⟩ <;>
    rcases hc with rfl | ⟨_, _⟩ <;> rcases hd with rfl | ⟨_, _⟩ <;>
    (try split_ifs) <;> omega

/-- Purely algebraic `m = 5` impossibility, Case 2 (two disjoint non-edges `{a, b}` and `{c, d}`):
    with `sa + sb ≥ sc + sd`, putting `a, b, c, d` in order gives `≥ 28 > 26`. -/
lemma m5_two_nonedges_ge_28 {sa sb sc sd : ℕ}
    (ha : isValidS20 sa) (hb : isValidS20 sb) (hc : isValidS20 sc) (hd : isValidS20 sd)
    (hge : sc + sd ≤ sa + sb) :
    28 ≤ sa + sb + (sc - mi sa sc - mi sb sc) + (sd - mi sa sd - mi sb sd) := by
  unfold mi
  rcases ha with rfl | ⟨_, _⟩ <;> rcases hb with rfl | ⟨_, _⟩ <;>
    rcases hc with rfl | ⟨_, _⟩ <;> rcases hd with rfl | ⟨_, _⟩ <;>
    (try split_ifs) <;> omega

/-- Elementary 5-vertex `K_4`-free structure lemma:
    every `K_4`-free graph on `Fin 5` has either an independent set of size 3
    or two disjoint non-edges `{a, b}` and `{c, d}`. -/
lemma k4free_fin5_structure (E : Fin 5 → Fin 5 → Prop)
    (hsym : ∀ u v, E u v → E v u)
    (hk4 : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (E a b ∧ E a c ∧ E a d ∧ E b c ∧ E b d ∧ E c d)) :
    (∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ E a b ∧ ¬ E a c ∧ ¬ E b c) ∨
    (∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ¬ E a b ∧ ¬ E c d) := by
  classical
  -- First, there must be at least one non-edge `{a, b}` (else `{0,1,2,3}` is a `K_4`)
  have hex_ne : ∃ a b : Fin 5, a ≠ b ∧ ¬ E a b := by
    by_contra hall; push_neg at hall
    exact hk4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨hall 0 1 (by decide), hall 0 2 (by decide), hall 0 3 (by decide),
       hall 1 2 (by decide), hall 1 3 (by decide), hall 2 3 (by decide)⟩
  obtain ⟨a, b, hab, hnab⟩ := hex_ne
  -- Collect the 3 remaining vertices `{c, d, e} = Finset.univ \ {a, b}`
  have hrem_card : ((Finset.univ : Finset (Fin 5)) \ {a, b}).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  obtain ⟨c, d, e, hcd, hce, hde, hrem_eq⟩ := Finset.card_eq_three.mp hrem_card
  have hc_ab : c ≠ a ∧ c ≠ b := by
    have : c ∈ (Finset.univ : Finset (Fin 5)) \ {a, b} := hrem_eq ▸ by simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have hd_ab : d ≠ a ∧ d ≠ b := by
    have : d ∈ (Finset.univ : Finset (Fin 5)) \ {a, b} := hrem_eq ▸ by simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have he_ab : e ≠ a ∧ e ≠ b := by
    have : e ∈ (Finset.univ : Finset (Fin 5)) \ {a, b} := hrem_eq ▸ by simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this; tauto
  -- If `{c, d, e}` has a non-edge, we immediately get two disjoint non-edges!
  by_cases hEcd : E c d
  · by_cases hEce : E c e
    · by_cases hEde : E d e
      · -- `{c, d, e}` is a triangle: `a` must miss one of `{c, d, e}`, and `b` must miss one of `{c, d, e}`
        have ha_miss : ¬ E a c ∨ ¬ E a d ∨ ¬ E a e := by
          by_contra h; push_neg at h
          exact hk4 a c d e hc_ab.1.symm hd_ab.1.symm he_ab.1.symm hcd hce hde
            ⟨h.1, h.2.1, h.2.2, hEcd, hEce, hEde⟩
        have hb_miss : ¬ E b c ∨ ¬ E b d ∨ ¬ E b e := by
          by_contra h; push_neg at h
          exact hk4 b c d e hc_ab.2.symm hd_ab.2.symm he_ab.2.symm hcd hce hde
            ⟨h.1, h.2.1, h.2.2, hEcd, hEce, hEde⟩
        rcases ha_miss with hac | had | hae <;> rcases hb_miss with hbc | hbd | hbe
        · exact Or.inl ⟨a, b, c, hab, hc_ab.1.symm, hc_ab.2.symm, hnab, hac, hbc⟩
        · exact Or.inr ⟨a, c, b, d, hc_ab.1.symm, hab, hd_ab.1.symm, hc_ab.2, hcd, hd_ab.2.symm, hac, hbd⟩
        · exact Or.inr ⟨a, c, b, e, hc_ab.1.symm, hab, he_ab.1.symm, hc_ab.2, hce, he_ab.2.symm, hac, hbe⟩
        · exact Or.inr ⟨a, d, b, c, hd_ab.1.symm, hab, hc_ab.1.symm, hd_ab.2, hcd.symm, hc_ab.2.symm, had, hbc⟩
        · exact Or.inl ⟨a, b, d, hab, hd_ab.1.symm, hd_ab.2.symm, hnab, had, hbd⟩
        · exact Or.inr ⟨a, d, b, e, hd_ab.1.symm, hab, he_ab.1.symm, hd_ab.2, hde, he_ab.2.symm, had, hbe⟩
        · exact Or.inr ⟨a, e, b, c, he_ab.1.symm, hab, hc_ab.1.symm, he_ab.2, hce.symm, hc_ab.2.symm, hae, hbc⟩
        · exact Or.inr ⟨a, e, b, d, he_ab.1.symm, hab, hd_ab.1.symm, he_ab.2, hde.symm, hd_ab.2.symm, hae, hbd⟩
        · exact Or.inl ⟨a, b, e, hab, he_ab.1.symm, he_ab.2.symm, hnab, hae, hbe⟩
      · exact Or.inr ⟨a, b, d, e, hab, hd_ab.1.symm, he_ab.1.symm, hd_ab.2.symm, he_ab.2.symm, hde, hnab, hEde⟩
    · exact Or.inr ⟨a, b, c, e, hab, hc_ab.1.symm, he_ab.1.symm, hc_ab.2.symm, he_ab.2.symm, hce, hnab, hEce⟩
  · exact Or.inr ⟨a, b, c, d, hab, hc_ab.1.symm, hd_ab.1.symm, hc_ab.2.symm, hd_ab.2.symm, hcd, hnab, hEcd⟩

/-- Four distinct pairwise-intersecting 2-element sets must share a common element (form a star). -/
lemma four_intersecting_pairs_star {α : Type*} [DecidableEq α]
    {I₁ I₂ I₃ I₄ : Finset α}
    (hc1 : I₁.card = 2) (hc2 : I₂.card = 2) (hc3 : I₃.card = 2) (hc4 : I₄.card = 2)
    (h12 : I₁ ≠ I₂) (h13 : I₁ ≠ I₃) (h14 : I₁ ≠ I₄)
    (h23 : I₂ ≠ I₃) (h24 : I₂ ≠ I₄) (h34 : I₃ ≠ I₄)
    (i12 : (I₁ ∩ I₂).Nonempty) (i13 : (I₁ ∩ I₃).Nonempty) (i14 : (I₁ ∩ I₄).Nonempty)
    (i23 : (I₂ ∩ I₃).Nonempty) (i24 : (I₂ ∩ I₄).Nonempty) (i34 : (I₃ ∩ I₄).Nonempty) :
    ∃ c : α, c ∈ I₁ ∧ c ∈ I₂ ∧ c ∈ I₃ ∧ c ∈ I₄ := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc1
  by_cases hx : x ∈ I₂ ∧ x ∈ I₃ ∧ x ∈ I₄
  · exact ⟨x, by simp, hx.1, hx.2.1, hx.2.2⟩
  · by_cases hy : y ∈ I₂ ∧ y ∈ I₃ ∧ y ∈ I₄
    · exact ⟨y, by simp, hy.1, hy.2.1, hy.2.2⟩
    · -- Neither `x` nor `y` lies in all three of `I₂, I₃, I₄`.
      -- Helper: if `x ∉ I` and `({x, y} ∩ I).Nonempty` and `I.card = 2`, then `y ∈ I`.
      have hxy_mem : ∀ I : Finset α, ({x, y} ∩ I).Nonempty → x ∈ I ∨ y ∈ I := by
        intro I ⟨z, hz⟩
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · exact Or.inl hz.2
        · exact Or.inr hz.2
      have hnot_both : ∀ I : Finset α, I.card = 2 → {x, y} ≠ I → ¬ (x ∈ I ∧ y ∈ I) := by
        intro I hIc hne ⟨hxI, hyI⟩
        apply hne
        exact Finset.eq_of_subset_of_card_le (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hxy, hIc])
      -- So each of `I₂, I₃, I₄` contains EXACTLY ONE of `x, y`, and both `x` and `y` occur!
      -- Thus by pigeonhole, one of `x, y` occurs in 2 of `{I₂, I₃, I₄}` and the other in 1!
      -- Say `I_a = {x, z}` and `I_b = {y, w₁}`, `I_c = {y, w₂}` with `w₁ ≠ w₂`:
      -- then `I_a` meets `I_b` only in `z = w₁` and `I_c` only in `z = w₂`, forcing `w₁ = w₂`, contradiction!
      have hcontra : ∀ (u v : α) (A B C : Finset α),
          A.card = 2 → B.card = 2 → C.card = 2 →
          B ≠ C →
          u ∈ A → v ∉ A →
          v ∈ B → u ∉ B →
          v ∈ C → u ∉ C →
          (A ∩ B).Nonempty → (A ∩ C).Nonempty → False := by
        intro u v A B C hA hB hC hBC huA hvA hvB huB hvC huC ⟨z1, hz1⟩ ⟨z2, hz2⟩
        rw [Finset.mem_inter] at hz1 hz2
        have hzu1 : z1 ≠ u := fun h => huB (h ▸ hz1.2)
        have hzu2 : z2 ≠ u := fun h => huC (h ▸ hz2.2)
        have hA_eq1 : A = {u, z1} := by
          symm
          exact Finset.eq_of_subset_of_card_le
            (by intro w hw; simp at hw; rcases hw with rfl | rfl; exact huA; exact hz1.1)
            (by rw [Finset.card_pair hzu1.symm, hA])
        have hz12 : z2 = z1 := by
          have : z2 ∈ ({u, z1} : Finset α) := hA_eq1 ▸ hz2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left hzu2
        subst hz12
        have hzv : z2 ≠ v := fun h => hvA (h ▸ hz1.1)
        have hB_eq : B = {v, z2} := by
          symm
          exact Finset.eq_of_subset_of_card_le
            (by intro w hw; simp at hw; rcases hw with rfl | rfl; exact hvB; exact hz1.2)
            (by rw [Finset.card_pair hzv.symm, hB])
        have hC_eq : C = {v, z2} := by
          symm
          exact Finset.eq_of_subset_of_card_le
            (by intro w hw; simp at hw; rcases hw with rfl | rfl; exact hvC; exact hz2.2)
            (by rw [Finset.card_pair hzv.symm, hC])
        exact hBC (hB_eq.trans hC_eq.symm)
      have h2 := hxy_mem I₂ i12; have nb2 := hnot_both I₂ hc2 h12
      have h3 := hxy_mem I₃ i13; have nb3 := hnot_both I₃ hc3 h13
      have h4 := hxy_mem I₄ i14; have nb4 := hnot_both I₄ hc4 h14
      exfalso
      rcases h2 with hx2 | hy2 <;> rcases h3 with hx3 | hy3 <;> rcases h4 with hx4 | hy4
      · exact hx ⟨hx2, hx3, hx4⟩
      · exact hcontra y x I₄ I₂ I₃ hc4 hc2 hc3 h23
          hy4 (fun h => nb4 ⟨h, hy4⟩) hx2 (fun h => nb2 ⟨hx2, h⟩) hx3 (fun h => nb3 ⟨hx3, h⟩)
          (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm])
      · exact hcontra y x I₃ I₂ I₄ hc3 hc2 hc4 h24
          hy3 (fun h => nb3 ⟨h, hy3⟩) hx2 (fun h => nb2 ⟨hx2, h⟩) hx4 (fun h => nb4 ⟨hx4, h⟩)
          (by rwa [Finset.inter_comm]) i34
      · exact hcontra x y I₂ I₃ I₄ hc2 hc3 hc4 h34
          hx2 (fun h => nb2 ⟨hx2, h⟩) hy3 (fun h => nb3 ⟨h, hy3⟩) hy4 (fun h => nb4 ⟨h, hy4⟩)
          i23 i24
      · exact hcontra y x I₂ I₃ I₄ hc2 hc3 hc4 h34
          hy2 (fun h => nb2 ⟨h, hy2⟩) hx3 (fun h => nb3 ⟨hx3, h⟩) hx4 (fun h => nb4 ⟨hx4, h⟩)
          i23 i24
      · exact hcontra x y I₃ I₂ I₄ hc3 hc2 hc4 h24
          hx3 (fun h => nb3 ⟨hx3, h⟩) hy2 (fun h => nb2 ⟨h, hy2⟩) hy4 (fun h => nb4 ⟨h, hy4⟩)
          (by rwa [Finset.inter_comm]) i34
      · exact hcontra x y I₄ I₂ I₃ hc4 hc2 hc3 h23
          hx4 (fun h => nb4 ⟨hx4, h⟩) hy2 (fun h => nb2 ⟨h, hy2⟩) hy3 (fun h => nb3 ⟨h, hy3⟩)
          (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm])
      · exact hy ⟨hy2, hy3, hy4⟩

/-! ## Two-Block Groups and Lemma 5 (`lem:k4free`) -/

/-- Two-block group `K(I, c)` with active block pair `I` (`|I| = 2`) and fixed coordinates `c` outside `I`. -/
def twoBlockGroup {k : ℕ} (S : Finset (Vk k)) (I : Finset (Fin k)) (c : Vk k) : Finset (Vk k) :=
  (X2Set S).filter fun w => outBlocks w = I ∧ ∀ r : Fin k, r ∉ I → w r = c r

/-- Canonical key for `w ∈ X₂(S)`: `(outBlocks w, fun r => if r ∈ outBlocks w then 0 else w r)`. -/
def key2 {k : ℕ} (w : Vk k) : Finset (Fin k) × Vk k :=
  (outBlocks w, fun r => if r ∈ outBlocks w then 0 else w r)

/-- Single two-block group bound lifted from `V3 × V3` to `Vk k`. -/
lemma twoBlockGroup_bound (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    {k : ℕ} {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26)
    {I : Finset (Fin k)} {c : Vk k} (hne : (twoBlockGroup S I c).Nonempty) :
    let K := twoBlockGroup S I c
    isValidS (nbrQSet K).card ∧ K.card ≤ bBound (nbrQSet K).card := by
  intro K
  obtain ⟨w0, hw0⟩ := hne
  have hI2 : I.card = 2 := by
    have h1 := (Finset.mem_filter.mp hw0).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw0).1).2
    rw [← h1, h2]
  obtain ⟨i, j, hij, hIeq⟩ := Finset.card_eq_two.mp hI2
  let proj2 : Vk k → V3 × V3 := fun w => (w i, w j)
  have hproj_inj : Set.InjOn proj2 ((K : Finset (Vk k)) : Set (Vk k)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp only [K] at hw₁ hw₂
    rw [Finset.mem_coe, twoBlockGroup, Finset.mem_filter] at hw₁ hw₂
    funext r
    by_cases hri : r = i
    · subst hri; exact congrArg Prod.fst heq
    · by_cases hrj : r = j
      · subst hrj; exact congrArg Prod.snd heq
      · have hrI : r ∉ I := by rw [hIeq, Finset.mem_insert, Finset.mem_singleton]; tauto
        exact (hw₁.2.2 r hrI).trans (hw₂.2.2 r hrI).symm
  let K2 : Finset (V3 × V3) := K.image proj2
  have hK2_card : K2.card = K.card := Finset.card_image_of_injOn hproj_inj
  have hK2_ne : K2.Nonempty := ⟨proj2 w0, Finset.mem_image_of_mem proj2 hw0⟩
  have hK2_O : ∀ p ∈ K2, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    dsimp only [K] at hw; rw [twoBlockGroup, Finset.mem_filter] at hw
    have hi_mem : i ∈ outBlocks w := by rw [hw.2.1, hIeq]; exact Finset.mem_insert_self i {j}
    have hj_mem : j ∈ outBlocks w := by rw [hw.2.1, hIeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hi_out : w i ∉ P3 := (Finset.mem_filter.mp hi_mem).2
    have hj_out : w j ∉ P3 := (Finset.mem_filter.mp hj_mem).2
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_out⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_out⟩⟩
  have hK2_Ind : IsIndepSet (strongProd G3 G3) K2 := by
    intro p₁ hp₁ p₂ hp₂ ⟨hne12, hc1, hc2⟩
    rcases Finset.mem_image.mp hp₁ with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨w₂, hw₂, rfl⟩
    dsimp only [K] at hw₁ hw₂; rw [twoBlockGroup, Finset.mem_filter] at hw₁ hw₂
    have hw₁S : w₁ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₁.1).1).1
    have hw₂S : w₂ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂.1).1).1
    apply hS w₁ hw₁S w₂ hw₂S
    refine ⟨fun h => hne12 (by rw [h]), fun r => ?_⟩
    by_cases hri : r = i
    · subst hri; exact hc1
    · by_cases hrj : r = j
      · subst hrj; exact hc2
      · have hrI : r ∉ I := by rw [hIeq, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hw₁.2.2 r hrI, hw₂.2.2 r hrI]; exact conf3_refl _
  -- `nbrQSet K` is in bijection with `K2.biUnion (fun p => planeNbr3 p.1 ×ˢ planeNbr3 p.2)`!
  have hD_card_eq : (nbrQSet K).card = (K2.biUnion fun p => planeNbr3 p.1 ×ˢ planeNbr3 p.2).card := by
    refine Finset.card_bij (fun u _ => (u i, u j)) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨w, hw, huw⟩
      dsimp only [K] at hw; rw [twoBlockGroup, Finset.mem_filter] at hw
      rw [mem_nbrQ_iff] at huw
      have hi_mem : i ∈ outBlocks w := by rw [hw.2.1, hIeq]; exact Finset.mem_insert_self i {j}
      have hj_mem : j ∈ outBlocks w := by rw [hw.2.1, hIeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      have hi_out : w i ∉ P3 := (Finset.mem_filter.mp hi_mem).2
      have hj_out : w j ∉ P3 := (Finset.mem_filter.mp hj_mem).2
      have hui := huw i; rw [if_neg hi_out] at hui
      have huj := huw j; rw [if_neg hj_out] at huj
      exact Finset.mem_biUnion.mpr ⟨(w i, w j), Finset.mem_image_of_mem proj2 (Finset.mem_filter.mpr hw),
        Finset.mem_product.mpr ⟨hui, huj⟩⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rcases Finset.mem_biUnion.mp hu₁ with ⟨w₁, hw₁, huw₁⟩
      rcases Finset.mem_biUnion.mp hu₂ with ⟨w₂, hw₂, huw₂⟩
      dsimp only [K] at hw₁ hw₂; rw [twoBlockGroup, Finset.mem_filter] at hw₁ hw₂
      rw [mem_nbrQ_iff] at huw₁ huw₂
      funext r
      by_cases hri : r = i
      · subst hri; exact congrArg Prod.fst heq
      · by_cases hrj : r = j
        · subst hrj; exact congrArg Prod.snd heq
        · have hrI : r ∉ I := by rw [hIeq, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hr1_in : w₁ r ∈ P3 := by
            by_contra h; exact hrI (hw₁.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hr2_in : w₂ r ∈ P3 := by
            by_contra h; exact hrI (hw₂.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h1 := huw₁ r; rw [if_pos hr1_in] at h1
          have h2 := huw₂ r; rw [if_pos hr2_in] at h2
          exact h1.trans ((hw₁.2.2 r hrI).trans ((hw₂.2.2 r hrI).symm.trans h2.symm))
    · rintro ⟨ui, uj⟩ hp
      rcases Finset.mem_biUnion.mp hp with ⟨⟨xi, xj⟩, hmem, hprod⟩
      rcases Finset.mem_image.mp hmem with ⟨w, hw, hweq⟩
      have hwi : w i = xi := congrArg Prod.fst hweq
      have hwj : w j = xj := congrArg Prod.snd hweq
      rw [Finset.mem_product] at hprod
      let u : Vk k := Function.update (Function.update c i ui) j uj
      refine ⟨u, ?_, Prod.ext (by simp [u, hij]) (by simp [u])⟩
      refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
      dsimp only [K] at hw; rw [twoBlockGroup, Finset.mem_filter] at hw
      rw [mem_nbrQ_iff]
      intro r
      by_cases hrj : r = j
      · subst hrj
        have hj_mem : r ∈ outBlocks w := by rw [hw.2.1, hIeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
        have hj_out : w r ∉ P3 := (Finset.mem_filter.mp hj_mem).2
        rw [if_neg hj_out]; simpa [u, hwj] using hprod.2
      · by_cases hri : r = i
        · subst hri
          have hi_mem : r ∈ outBlocks w := by rw [hw.2.1, hIeq]; exact Finset.mem_insert_self r {j}
          have hi_out : w r ∉ P3 := (Finset.mem_filter.mp hi_mem).2
          rw [if_neg hi_out]; simpa [u, hij, hwi] using hprod.1
        · have hrI : r ∉ I := by rw [hIeq, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hr_in : w r ∈ P3 := by
            by_contra h; exact hrI (hw.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [if_pos hr_in]
          simp only [u, Function.update_of_ne hrj, Function.update_of_ne hri]
          exact (hw.2.2 r hrI).symm
  have hs26 : (K2.biUnion fun p => planeNbr3 p.1 ×ˢ planeNbr3 p.2).card ≤ 26 := by
    rw [← hD_card_eq]
    have hsub : nbrQSet K ⊆ Qstd k \ S :=
      (Finset.biUnion_subset_biUnion_of_subset_left nbrQ
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
        (nbrQSet_subset_deleted hS)
    exact (Finset.card_le_card hsub).trans hD
  have hres := single_two_block_group_bound hl hdacc K2 hK2_O hK2_Ind hK2_ne hs26
  rw [← hD_card_eq, hK2_card] at hres
  exact hres

/-- Pairwise overlap structure & bound (`overlap_inter_le_mi`):
    if two distinct two-block groups `K_a, K_b` overlap (`(D_a ∩ D_b).Nonempty`), then
    `I_a ≠ I_b`, `|I_a ∩ I_b| = 1`, and `|D_a ∩ D_b| ≤ mi(|D_a|, |D_b|)`. -/
lemma overlap_inter_le_mi (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    {k : ℕ} {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26)
    {a b : Finset (Fin k) × Vk k}
    (ha : a ∈ (X2Set S).image key2) (hb : b ∈ (X2Set S).image key2) (hab : a ≠ b)
    (hov : (nbrQSet (twoBlockGroup S a.1 a.2) ∩ nbrQSet (twoBlockGroup S b.1 b.2)).Nonempty) :
    a.1 ≠ b.1 ∧ (a.1 ∩ b.1).card = 1 ∧
    (nbrQSet (twoBlockGroup S a.1 a.2) ∩ nbrQSet (twoBlockGroup S b.1 b.2)).card ≤
      mi (nbrQSet (twoBlockGroup S a.1 a.2)).card (nbrQSet (twoBlockGroup S b.1 b.2)).card := by
  let Ka := twoBlockGroup S a.1 a.2
  let Kb := twoBlockGroup S b.1 b.2
  obtain ⟨u, hu⟩ := hov
  rw [Finset.mem_inter] at hu
  rcases Finset.mem_biUnion.mp hu.1 with ⟨wa, hwa, huwa⟩
  rcases Finset.mem_biUnion.mp hu.2 with ⟨wb, hwb, huwb⟩
  rw [twoBlockGroup, Finset.mem_filter] at hwa hwb
  rw [mem_nbrQ_iff] at huwa huwb
  have hwaS : wa ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwa.1).1).1
  have hwbS : wb ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwb.1).1).1
  have ha_ne_b : a.1 ≠ b.1 := by
    intro hIeq
    apply hab
    rcases Finset.mem_image.mp ha with ⟨ua, hua, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨ub, hub, rfl⟩
    have hIeq' : outBlocks ua = outBlocks ub := hIeq
    refine Prod.ext hIeq (funext fun r => ?_)
    by_cases hr : r ∈ outBlocks ua
    · have hr' : r ∈ outBlocks ub := hIeq' ▸ hr
      simp [key2, hr, hr']
    · have hr' : r ∉ outBlocks ub := fun h => hr (hIeq'.symm ▸ h)
      have ha_in : wa r ∈ P3 := by
        by_contra h
        have hm : r ∈ outBlocks wa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hwa.2.1] at hm; exact hr hm
      have hb_in : wb r ∈ P3 := by
        by_contra h
        have hm : r ∈ outBlocks wb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hwb.2.1] at hm; exact hr' hm
      have h1 := huwa r; rw [if_pos ha_in] at h1
      have h2 := huwb r; rw [if_pos hb_in] at h2
      have := (hwa.2.2 r hr).symm.trans (h1.symm.trans (h2.trans (hwb.2.2 r hr')))
      exact this
  have hinter_ne : (a.1 ∩ b.1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw_ne : wa ≠ wb := fun h => ha_ne_b (hwa.2.1.symm.trans ((congrArg outBlocks h).trans hwb.2.1))
    apply hS wa hwaS wb hwbS
    refine ⟨hw_ne, fun r => ?_⟩
    have h1 := huwa r; have h2 := huwb r
    by_cases hra : r ∈ a.1
    · have hrb : r ∉ b.1 := fun h => Finset.notMem_empty r (hemp ▸ Finset.mem_inter.mpr ⟨hra, h⟩)
      have ha_mem : r ∈ outBlocks wa := hwa.2.1.symm ▸ hra
      have ha_out : wa r ∉ P3 := (Finset.mem_filter.mp ha_mem).2
      have hb_in : wb r ∈ P3 := by by_contra h; exact hrb (hwb.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [if_neg ha_out] at h1; rw [if_pos hb_in] at h2
      have := (Finset.mem_filter.mp h1).2; rw [h2] at this; exact conf3_symm this
    · have ha_in : wa r ∈ P3 := by by_contra h; exact hra (hwa.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [if_pos ha_in] at h1
      by_cases hrb : r ∈ b.1
      · have hb_mem : r ∈ outBlocks wb := hwb.2.1.symm ▸ hrb
        have hb_out : wb r ∉ P3 := (Finset.mem_filter.mp hb_mem).2
        rw [if_neg hb_out] at h2
        have := (Finset.mem_filter.mp h2).2; rw [h1] at this; exact this
      · have hb_in : wb r ∈ P3 := by by_contra h; exact hrb (hwb.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_pos hb_in] at h2; rw [← h1, h2]; exact conf3_refl _
  have ha2 : a.1.card = 2 := by rw [← hwa.2.1]; exact (Finset.mem_filter.mp hwa.1).2
  have hb2 : b.1.card = 2 := by rw [← hwb.2.1]; exact (Finset.mem_filter.mp hwb.1).2
  have hinter_le1 : (a.1 ∩ b.1).card ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ (a.1 ∩ b.1).card := by omega
    have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [ha2]; omega)
    have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hb2]; omega)
    exact ha_ne_b (h1.symm.trans h2)
  have hinter_eq1 : (a.1 ∩ b.1).card = 1 := by
    have := Finset.card_pos.mpr hinter_ne; omega
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hinter_eq1
  -- Every point of `D_a ∩ D_b` lies in `combLine i u`!
  have hsub_line : nbrQSet Ka ∩ nbrQSet Kb ⊆ combLine i u := by
    intro v hv
    rw [Finset.mem_inter] at hv
    rcases Finset.mem_biUnion.mp hv.1 with ⟨va, hva, hvva⟩
    rcases Finset.mem_biUnion.mp hv.2 with ⟨vb, hvb, hvvb⟩
    dsimp only [Ka] at hva; rw [twoBlockGroup, Finset.mem_filter] at hva
    dsimp only [Kb] at hvb; rw [twoBlockGroup, Finset.mem_filter] at hvb
    rw [mem_nbrQ_iff] at hvva hvvb
    rw [combLine, Finset.mem_filter, mem_Qstd]
    refine ⟨fun r => ?_, fun r hri => ?_⟩
    · have hr := hvva r; split_ifs at hr with hvr; exact hr ▸ hvr; exact (Finset.mem_filter.mp hr).1
    · have hr_not_both : r ∉ a.1 ∨ r ∉ b.1 := by
        by_contra h; push_neg at h
        have : r ∈ a.1 ∩ b.1 := Finset.mem_inter.mpr h
        rw [hi_eq, Finset.mem_singleton] at this; exact hri this
      rcases hr_not_both with hra | hrb
      · have h1_in : va r ∈ P3 := by by_contra h; exact hra (hva.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h2_in : wa r ∈ P3 := by by_contra h; exact hra (hwa.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hv1 := hvva r; rw [if_pos h1_in] at hv1
        have hu1 := huwa r; rw [if_pos h2_in] at hu1
        exact hv1.trans ((hva.2.2 r hra).trans ((hwa.2.2 r hra).symm.trans hu1.symm))
      · have h1_in : vb r ∈ P3 := by by_contra h; exact hrb (hvb.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h2_in : wb r ∈ P3 := by by_contra h; exact hrb (hwb.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hv2 := hvvb r; rw [if_pos h1_in] at hv2
        have hu2 := huwb r; rw [if_pos h2_in] at hu2
        exact hv2.trans ((hvb.2.2 r hrb).trans ((hwb.2.2 r hrb).symm.trans hu2.symm))
  have hle_a : (nbrQSet Ka ∩ nbrQSet Kb).card ≤ (nbrQSet Ka).card / 3 := by
    have h3 := line_slice_le_third Ka (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2) i u
    have hsub : nbrQSet Ka ∩ nbrQSet Kb ⊆ combLine i u ∩ nbrQSet Ka :=
      Finset.subset_inter hsub_line Finset.inter_subset_left
    have := Finset.card_le_card hsub; omega
  have hle_b : (nbrQSet Ka ∩ nbrQSet Kb).card ≤ (nbrQSet Kb).card / 3 := by
    have h3 := line_slice_le_third Kb (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2) i u
    have hsub : nbrQSet Ka ∩ nbrQSet Kb ⊆ combLine i u ∩ nbrQSet Kb :=
      Finset.subset_inter hsub_line Finset.inter_subset_right
    have := Finset.card_le_card hsub; omega
  refine ⟨ha_ne_b, hinter_eq1, ?_⟩
  unfold mi
  split_ifs with h99
  · -- Both `|D_a| = 9` and `|D_b| = 9`: `|K_a| = |K_b| = 1`, so `K_a = {wa}`, `K_b = {wb}`!
    have hKa1 : Ka.card ≤ 1 := by
      have := (twoBlockGroup_bound hl hdacc hS hD ⟨wa, Finset.mem_filter.mpr hwa⟩).2
      rw [h99.1] at this; exact this
    have hKb1 : Kb.card ≤ 1 := by
      have := (twoBlockGroup_bound hl hdacc hS hD ⟨wb, Finset.mem_filter.mpr hwb⟩).2
      rw [h99.2] at this; exact this
    have hKa_eq : Ka = {wa} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr hwa))
      (by rw [Finset.card_singleton]; exact hKa1)).symm
    have hKb_eq : Kb = {wb} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr hwb))
      (by rw [Finset.card_singleton]; exact hKb1)).symm
    have hi_inter : i ∈ a.1 ∩ b.1 := hi_eq.symm ▸ Finset.mem_singleton_self i
    have hwa_i_mem : i ∈ outBlocks wa := hwa.2.1.symm ▸ (Finset.mem_inter.mp hi_inter).1
    have hwb_i_mem : i ∈ outBlocks wb := hwb.2.1.symm ▸ (Finset.mem_inter.mp hi_inter).2
    have hwa_i_out : wa i ∉ P3 := (Finset.mem_filter.mp hwa_i_mem).2
    have hwb_i_out : wb i ∉ P3 := (Finset.mem_filter.mp hwb_i_mem).2
    -- `wa` and `wb` are nonconfusable in block `i` (since they are confusable in every other block via `u`!)
    have hnc_i : ¬ conf3 (wa i) (wb i) := by
      intro hci
      have hw_ne : wa ≠ wb := fun h => ha_ne_b (hwa.2.1.symm.trans ((congrArg outBlocks h).trans hwb.2.1))
      apply hS wa hwaS wb hwbS
      refine ⟨hw_ne, fun r => ?_⟩
      by_cases hri : r = i
      · subst hri; exact hci
      · have h1 := huwa r; have h2 := huwb r
        have hr_not_both : r ∉ a.1 ∨ r ∉ b.1 := by
          by_contra h; push_neg at h
          have : r ∈ a.1 ∩ b.1 := Finset.mem_inter.mpr h
          rw [hi_eq, Finset.mem_singleton] at this; exact hri this
        rcases hr_not_both with hra | hrb
        · have ha_in : wa r ∈ P3 := by by_contra h; exact hra (hwa.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [if_pos ha_in] at h1
          by_cases hrb' : r ∈ b.1
          · have hb_mem : r ∈ outBlocks wb := hwb.2.1.symm ▸ hrb'
            have hb_out : wb r ∉ P3 := (Finset.mem_filter.mp hb_mem).2
            rw [if_neg hb_out] at h2; have := (Finset.mem_filter.mp h2).2; rw [h1] at this; exact this
          · have hb_in : wb r ∈ P3 := by by_contra h; exact hrb' (hwb.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [if_pos hb_in] at h2; rw [← h1, h2]; exact conf3_refl _
        · have hb_in : wb r ∈ P3 := by by_contra h; exact hrb (hwb.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [if_pos hb_in] at h2
          by_cases hra' : r ∈ a.1
          · have ha_mem : r ∈ outBlocks wa := hwa.2.1.symm ▸ hra'
            have ha_out : wa r ∉ P3 := (Finset.mem_filter.mp ha_mem).2
            rw [if_neg ha_out] at h1; have := (Finset.mem_filter.mp h1).2; rw [h2] at this; exact conf3_symm this
          · have ha_in : wa r ∈ P3 := by by_contra h; exact hra' (hwa.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [if_pos ha_in] at h1; rw [← h1, h2]; exact conf3_refl _
    -- Project `D_a ∩ D_b` injectively into `planeNbr3 (wa i) ∩ planeNbr3 (wb i)`
    have hinj_i : Set.InjOn (fun v : Vk k => v i) (↑(nbrQSet Ka ∩ nbrQSet Kb) : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hl1 := (Finset.mem_filter.mp (hsub_line hv₁)).2
      have hl2 := (Finset.mem_filter.mp (hsub_line hv₂)).2
      funext r
      by_cases hri : r = i
      · subst hri; exact heq
      · exact (hl1 r hri).trans (hl2 r hri).symm
    have hsub_i : (nbrQSet Ka ∩ nbrQSet Kb).image (fun v : Vk k => v i) ⊆
        planeNbr3 (wa i) ∩ planeNbr3 (wb i) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rw [Finset.mem_inter] at hv ⊢
      have hv1 : v ∈ nbrQ wa := by
        have h1 := hv.1; rw [hKa_eq, nbrQSet, Finset.singleton_biUnion] at h1; exact h1
      have hv2 : v ∈ nbrQ wb := by
        have h2 := hv.2; rw [hKb_eq, nbrQSet, Finset.singleton_biUnion] at h2; exact h2
      have hvi1 := (mem_nbrQ_iff.mp hv1) i; rw [if_neg hwa_i_out] at hvi1
      have hvi2 := (mem_nbrQ_iff.mp hv2) i; rw [if_neg hwb_i_out] at hvi2
      exact ⟨hvi1, hvi2⟩
    calc (nbrQSet Ka ∩ nbrQSet Kb).card
        = ((nbrQSet Ka ∩ nbrQSet Kb).image (fun v : Vk k => v i)).card :=
          (Finset.card_image_of_injOn hinj_i).symm
      _ ≤ (planeNbr3 (wa i) ∩ planeNbr3 (wb i)).card := Finset.card_le_card hsub_i
      _ ≤ 2 := nonconfusable_outsider_inter_le_two hwa_i_out hwb_i_out hnc_i
  · exact le_min hle_a hle_b

/-- Lemma 5(1): The overlap graph on two-block groups is `K_4`-free (27 > 26 star-line obstruction). -/
theorem overlap_graph_k4_free (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    {k : ℕ} {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26)
    (a : Fin 4 → Finset (Fin k) × Vk k)
    (hmem : ∀ t : Fin 4, a t ∈ (X2Set S).image key2)
    (hinj : Function.Injective a)
    (hov : ∀ s t : Fin 4, s ≠ t →
      (nbrQSet (twoBlockGroup S (a s).1 (a s).2) ∩ nbrQSet (twoBlockGroup S (a t).1 (a t).2)).Nonempty) :
    False := by
  -- Extract pairwise distinctness and intersection of the four 2-sets `(a t).1`
  have hneI : ∀ s t : Fin 4, s ≠ t → (a s).1 ≠ (a t).1 := fun s t hst =>
    (overlap_inter_le_mi hl hdacc hS hD (hmem s) (hmem t) (fun h => hst (hinj h)) (hov s t hst)).1
  have hintI : ∀ s t : Fin 4, s ≠ t → ((a s).1 ∩ (a t).1).Nonempty := fun s t hst =>
    Finset.card_pos.mp (by
      rw [(overlap_inter_le_mi hl hdacc hS hD (hmem s) (hmem t) (fun h => hst (hinj h)) (hov s t hst)).2.1]
      omega)
  have hcardI : ∀ t : Fin 4, (a t).1.card = 2 := fun t => by
    rcases Finset.mem_image.mp (hmem t) with ⟨w, hw, hweq⟩
    rw [← hweq]; exact (Finset.mem_filter.mp hw).2
  obtain ⟨c0, hc0_0, hc0_1, hc0_2, hc0_3⟩ := four_intersecting_pairs_star
    (hcardI 0) (hcardI 1) (hcardI 2) (hcardI 3)
    (hneI 0 1 (by decide)) (hneI 0 2 (by decide)) (hneI 0 3 (by decide))
    (hneI 1 2 (by decide)) (hneI 1 3 (by decide)) (hneI 2 3 (by decide))
    (hintI 0 1 (by decide)) (hintI 0 2 (by decide)) (hintI 0 3 (by decide))
    (hintI 1 2 (by decide)) (hintI 1 3 (by decide)) (hintI 2 3 (by decide))
  have hc0 : ∀ t : Fin 4, c0 ∈ (a t).1 := fun t => by fin_cases t <;> assumption
  -- Write `(a t).1 = {c0, d t}` where `d : Fin 4 → Fin k` is injective and `d t ≠ c0`
  have hex_d : ∀ t : Fin 4, ∃ dt : Fin k, dt ≠ c0 ∧ (a t).1 = {c0, dt} := by
    intro t
    have h1 : ((a t).1.erase c0).card = 1 := by
      rw [Finset.card_erase_of_mem (hc0 t), hcardI t]
    obtain ⟨dt, hdt⟩ := Finset.card_eq_one.mp h1
    have hne : dt ≠ c0 := fun h => (Finset.mem_erase.mp (hdt ▸ Finset.mem_singleton_self dt)).1 h
    refine ⟨dt, hne, ?_⟩
    rw [← Finset.insert_erase (hc0 t), hdt]
  let d : Fin 4 → Fin k := fun t => (hex_d t).choose
  have hd_ne : ∀ t : Fin 4, d t ≠ c0 := fun t => (hex_d t).choose_spec.1
  have ha_eq : ∀ t : Fin 4, (a t).1 = {c0, d t} := fun t => (hex_d t).choose_spec.2
  have hd_inj : Function.Injective d := fun s t h => by
    by_contra hst
    exact hneI s t hst ((ha_eq s).trans (h ▸ (ha_eq t).symm))
  -- For any `r ≠ c0`, all `t` with `r ≠ d t` have the same fixed coordinate `(a t).2 r`!
  have hagree : ∀ (s t : Fin 4) (r : Fin k), r ≠ c0 → r ≠ d s → r ≠ d t → (a s).2 r = (a t).2 r := by
    intro s t r hrc hrs hrt
    by_cases hst : s = t
    · subst hst; rfl
    · obtain ⟨u, hu⟩ := hov s t hst
      rw [Finset.mem_inter] at hu
      rcases Finset.mem_biUnion.mp hu.1 with ⟨ws, hws, huws⟩
      rcases Finset.mem_biUnion.mp hu.2 with ⟨wt, hwt, huwt⟩
      rw [twoBlockGroup, Finset.mem_filter] at hws hwt
      rw [mem_nbrQ_iff] at huws huwt
      have hrsI : r ∉ (a s).1 := by rw [ha_eq s, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hrtI : r ∉ (a t).1 := by rw [ha_eq t, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hs_in : ws r ∈ P3 := by by_contra h; exact hrsI (hws.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have ht_in : wt r ∈ P3 := by by_contra h; exact hrtI (hwt.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h1 := huws r; rw [if_pos hs_in] at h1
      have h2 := huwt r; rw [if_pos ht_in] at h2
      exact (hws.2.2 r hrsI).symm.trans (h1.symm.trans (h2.trans (hwt.2.2 r hrtI)))
  -- Define `zStar r` = common fixed coordinate of `(a t).2 r` for any `t` with `r ≠ d t`
  let pickT (r : Fin k) : Fin 4 := if r = d 0 then 1 else 0
  have hpick_ne : ∀ r : Fin k, r ≠ d (pickT r) := fun r => by
    dsimp [pickT]; split_ifs with h
    · exact fun h1 => (show (0 : Fin 4) ≠ 1 by decide) (hd_inj (h.symm.trans h1))
    · exact h
  let zStar : Vk k := fun r => (a (pickT r)).2 r
  have hzStar_eq : ∀ (t : Fin 4) (r : Fin k), r ≠ c0 → r ≠ d t → (a t).2 r = zStar r :=
    fun t r hrc hrt => hagree t (pickT r) r hrc hrt (hpick_ne r)
  -- Pick `w0 ∈ K_0` witnessing an overlap point `u01 ∈ D(K_0) ∩ D(K_1)` (so `zStar (d 0) ∈ planeNbr3 (w0 (d 0))`),
  -- and pick any `w t ∈ K_t` for `t ∈ {1, 2, 3}`!
  obtain ⟨u01, hu01⟩ := hov 0 1 (by decide)
  rw [Finset.mem_inter] at hu01
  rcases Finset.mem_biUnion.mp hu01.1 with ⟨w0, hw0, huw0⟩
  rcases Finset.mem_biUnion.mp hu01.2 with ⟨w1_ov, hw1_ov, huw1_ov⟩
  have hz0_nbr : zStar (d 0) ∈ planeNbr3 (w0 (d 0)) := by
    rw [twoBlockGroup, Finset.mem_filter] at hw0 hw1_ov
    rw [mem_nbrQ_iff] at huw0 huw1_ov
    have h0_mem : d 0 ∈ outBlocks w0 := by
      rw [hw0.2.1, ha_eq 0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (d 0))
    have h0_out : w0 (d 0) ∉ P3 := (Finset.mem_filter.mp h0_mem).2
    have h1_not : d 0 ∉ (a 1).1 := by
      rw [ha_eq 1, Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨hd_ne 0, fun h => (show (0 : Fin 4) ≠ 1 by decide) (hd_inj h)⟩
    have h1_in : w1_ov (d 0) ∈ P3 := by
      by_contra h; exact h1_not (hw1_ov.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := huw0 (d 0); rw [if_neg h0_out] at h1
    have h2 := huw1_ov (d 0); rw [if_pos h1_in] at h2
    have hz : zStar (d 0) = u01 (d 0) := by
      rw [← hzStar_eq 1 (d 0) (hd_ne 0) (fun h => (show (0 : Fin 4) ≠ 1 by decide) (hd_inj h))]
      exact (hw1_ov.2.2 (d 0) h1_not).symm.trans h2.symm
    exact hz ▸ h1
  -- Pick `w : Fin 4 → Vk k` with `w 0 = w0` and `w t ∈ K_t` for all `t`
  have hex_w : ∀ t : Fin 4, ∃ wt : Vk k, wt ∈ twoBlockGroup S (a t).1 (a t).2 := fun t => by
    rcases Finset.mem_image.mp (hmem t) with ⟨wt, hwt, hweq⟩
    refine ⟨wt, Finset.mem_filter.mpr ⟨hwt, ?_, ?_⟩⟩
    · rw [← hweq]; rfl
    · intro r hr; rw [← hweq] at hr ⊢; dsimp only [key2] at hr ⊢; rw [if_neg hr]
  let w : Fin 4 → Vk k := fun t => if t = 0 then w0 else (hex_w t).choose
  have hw_mem : ∀ t : Fin 4, w t ∈ twoBlockGroup S (a t).1 (a t).2 := fun t => by
    dsimp [w]; split_ifs with h
    · subst h; exact hw0
    · exact (hex_w t).choose_spec
  -- Define `L0_part = nbrQ w0 ∩ combLine c0 zStar` (size ≥ 3) and
  -- `E t = (nbrQ (w t)).filter (fun v => v (d t) ≠ zStar (d t))` (size ≥ 6 each)!
  let L0_part : Finset (Vk k) := (nbrQ w0).filter fun v => v (d 0) = zStar (d 0)
  let E (t : Fin 4) : Finset (Vk k) := (nbrQ (w t)).filter fun v => v (d t) ≠ zStar (d t)
  -- Helper: every `v ∈ nbrQ (w t)` agrees with `zStar` on all `r ∉ {c0, d t}`
  have hv_fixed : ∀ (t : Fin 4) (v : Vk k), v ∈ nbrQ (w t) →
      ∀ r : Fin k, r ≠ c0 → r ≠ d t → v r = zStar r := by
    intro t v hv r hrc hrt
    have hwt := Finset.mem_filter.mp (hw_mem t)
    have hrI : r ∉ (a t).1 := by rw [ha_eq t, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hr_in : w t r ∈ P3 := by by_contra h; exact hrI (hwt.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hv' := (mem_nbrQ_iff.mp hv) r; rw [if_pos hr_in] at hv'
    exact hv'.trans ((hwt.2.2 r hrI).trans (hzStar_eq t r hrc hrt))
  -- `L0_part` has card ≥ 3
  have hL0_ge3 : 3 ≤ L0_part.card := by
    have hwt := Finset.mem_filter.mp (hw_mem 0)
    have hc0_mem : c0 ∈ outBlocks w0 := by
      have h1 : outBlocks w0 = (a 0).1 := by simpa [w] using hwt.2.1
      rw [h1, ha_eq 0]; exact Finset.mem_insert_self c0 {d 0}
    have hc0_out : w0 c0 ∉ P3 := (Finset.mem_filter.mp hc0_mem).2
    have hdeg3 : 3 ≤ (planeNbr3 (w0 c0)).card := by rw [syndrome_degree_law hc0_out]; split_ifs <;> omega
    let lift : V3 → Vk k := fun x => Function.update zStar c0 x
    have hlift_inj : Function.Injective lift := fun x₁ x₂ h => by simpa [lift] using congrFun h c0
    have hsub : (planeNbr3 (w0 c0)).image lift ⊆ L0_part := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, mem_nbrQ_iff]
      refine ⟨fun r => ?_, by simp [lift, hd_ne 0]⟩
      by_cases hrc : r = c0
      · subst hrc; rw [if_neg hc0_out]; simpa [lift] using hx
      · by_cases hrd : r = d 0
        · subst hrd
          have hd0_mem : d 0 ∈ outBlocks w0 := by
            have h1 : outBlocks w0 = (a 0).1 := by simpa [w] using hwt.2.1
            rw [h1, ha_eq 0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (d 0))
          have hd0_out : w0 (d 0) ∉ P3 := (Finset.mem_filter.mp hd0_mem).2
          rw [if_neg hd0_out]; dsimp only [lift]; rw [Function.update_of_ne (hd_ne 0)]
          exact hz0_nbr
        · have hrI : r ∉ (a 0).1 := by rw [ha_eq 0, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hr_in : w0 r ∈ P3 := by by_contra h; exact hrI (hwt.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [if_pos hr_in]; dsimp only [lift]; rw [Function.update_of_ne hrc]
          exact ((hwt.2.2 r hrI).trans (hzStar_eq 0 r hrc hrd)).symm
    exact hdeg3.trans ((Finset.card_image_of_injective _ hlift_inj).symm.trans_le (Finset.card_le_card hsub))
  -- Each `E t` has card ≥ 6
  have hE_ge6 : ∀ t : Fin 4, 6 ≤ (E t).card := by
    intro t
    have hwt := Finset.mem_filter.mp (hw_mem t)
    have hc0_mem : c0 ∈ outBlocks (w t) := by
      rw [hwt.2.1, ha_eq t]; exact Finset.mem_insert_self c0 {d t}
    have hdt_mem : d t ∈ outBlocks (w t) := by
      rw [hwt.2.1, ha_eq t]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (d t))
    have hc0_out : w t c0 ∉ P3 := (Finset.mem_filter.mp hc0_mem).2
    have hdt_out : w t (d t) ∉ P3 := (Finset.mem_filter.mp hdt_mem).2
    have hc0_3 : 3 ≤ (planeNbr3 (w t c0)).card := by rw [syndrome_degree_law hc0_out]; split_ifs <;> omega
    have hdt_3 : 3 ≤ (planeNbr3 (w t (d t))).card := by rw [syndrome_degree_law hdt_out]; split_ifs <;> omega
    have hdt_2 : 2 ≤ ((planeNbr3 (w t (d t))).erase (zStar (d t))).card := by
      have := Finset.pred_card_le_card_erase (s := planeNbr3 (w t (d t))) (a := zStar (d t))
      omega
    let lift2 : V3 × V3 → Vk k := fun p => Function.update (Function.update zStar c0 p.1) (d t) p.2
    have hlift_inj : Function.Injective lift2 := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
      have h2 : y₁ = y₂ := by simpa [lift2] using congrFun heq (d t)
      have h1 : x₁ = x₂ := by simpa [lift2, (hd_ne t).symm] using congrFun heq c0
      exact Prod.ext h1 h2
    have hsub : (planeNbr3 (w t c0) ×ˢ (planeNbr3 (w t (d t))).erase (zStar (d t))).image lift2 ⊆ E t := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Finset.mem_product, Finset.mem_erase] at hxy
      rw [Finset.mem_filter, mem_nbrQ_iff]
      refine ⟨fun r => ?_, by simp [lift2, hxy.2.1]⟩
      by_cases hrd : r = d t
      · subst hrd; rw [if_neg hdt_out]; simpa [lift2] using hxy.2.2
      · by_cases hrc : r = c0
        · subst hrc; rw [if_neg hc0_out]; simpa [lift2, (hd_ne t).symm] using hxy.1
        · have hrI : r ∉ (a t).1 := by rw [ha_eq t, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hr_in : w t r ∈ P3 := by by_contra h; exact hrI (hwt.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [if_pos hr_in]; dsimp only [lift2]; rw [Function.update_of_ne hrd, Function.update_of_ne hrc]
          exact ((hwt.2.2 r hrI).trans (hzStar_eq t r hrc hrd)).symm
    have hprod6 : 6 ≤ (planeNbr3 (w t c0) ×ˢ (planeNbr3 (w t (d t))).erase (zStar (d t))).card := by
      rw [Finset.card_product]; nlinarith
    exact hprod6.trans ((Finset.card_image_of_injective _ hlift_inj).symm.trans_le (Finset.card_le_card hsub))
  -- `L0_part` and `E 0, E 1, E 2, E 3` are pairwise disjoint subsets of `Qstd k \ S`!
  have hdisj_LE : ∀ t : Fin 4, Disjoint L0_part (E t) := by
    intro t
    refine Finset.disjoint_left.mpr fun v hvL hvE => ?_
    rw [Finset.mem_filter] at hvL hvE
    by_cases ht0 : t = 0
    · subst ht0; exact hvE.2 hvL.2
    · have h1 := hv_fixed 0 v (by simpa [w] using hvL.1) (d t) (hd_ne t) (fun h => ht0 (hd_inj h))
      exact hvE.2 h1
  have hdisj_EE : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) E := by
    intro s _ t _ hst
    refine Finset.disjoint_left.mpr fun v hvs hvt => ?_
    rw [Finset.mem_filter] at hvs hvt
    have h1 := hv_fixed s v hvs.1 (d t) (hd_ne t) (fun h => hst (hd_inj h.symm))
    exact hvt.2 h1
  have hsub_D : L0_part ∪ Finset.univ.biUnion E ⊆ Qstd k \ S := by
    refine Finset.union_subset ?_ (Finset.biUnion_subset.mpr fun t _ => ?_)
    · have hw0_X : w0 ∈ S \ Qstd k := (Finset.mem_filter.mp (Finset.mem_filter.mp hw0).1).1
      exact (Finset.filter_subset _ _).trans ((Finset.subset_biUnion_of_mem nbrQ hw0_X).trans (nbrQSet_subset_deleted hS))
    · have hwt_X : w t ∈ S \ Qstd k := (Finset.mem_filter.mp (Finset.mem_filter.mp (hw_mem t)).1).1
      exact (Finset.filter_subset _ _).trans ((Finset.subset_biUnion_of_mem nbrQ hwt_X).trans (nbrQSet_subset_deleted hS))
  have hcard_union : (L0_part ∪ Finset.univ.biUnion E).card = L0_part.card + ∑ t : Fin 4, (E t).card := by
    have hdisj_all : Disjoint L0_part (Finset.univ.biUnion E) :=
      Finset.disjoint_left.mpr fun v hvL hvU => by
        rcases Finset.mem_biUnion.mp hvU with ⟨t, _, hvt⟩
        exact Finset.disjoint_left.mp (hdisj_LE t) hvL hvt
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_biUnion hdisj_EE]
  have hsum24 : 24 ≤ ∑ t : Fin 4, (E t).card := by
    calc 24 = ∑ _t : Fin 4, 6 := by simp
      _ ≤ ∑ t : Fin 4, (E t).card := Finset.sum_le_sum fun t _ => hE_ge6 t
  have hle26 := (Finset.card_le_card hsub_D).trans hD
  omega

/-- Helper: inclusion-exclusion lower bound on `|(A ∪ B)|` when `|A ∩ B| ≤ m`. -/
lemma card_union_ge_sub {α : Type*} [DecidableEq α] (A B : Finset α) {m : ℕ}
    (hm : (A ∩ B).card ≤ m) : A.card + (B.card - m) ≤ (A ∪ B).card := by
  have hiu := Finset.card_union_add_card_inter A B
  have hA := Finset.card_le_card (Finset.subset_union_left (s₁ := A) (s₂ := B))
  omega

/-- Helper: general sequential inclusion step `|(U ∪ A)| ≥ |U| + (|A| - ∑_{b ∈ B} |(D b ∩ A)|)`. -/
lemma card_union_biUnion_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset β) (D : β → Finset α) (A : Finset α) :
    (I.biUnion D).card + (A.card - ∑ b ∈ I, (D b ∩ A).card) ≤ (I.biUnion D ∪ A).card := by
  refine card_union_ge_sub (I.biUnion D) A ?_
  have hEq : I.biUnion D ∩ A = I.biUnion fun b => D b ∩ A := by
    ext x; simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨b, hb, hx⟩, hA⟩ => ⟨b, hb, hx, hA⟩, fun ⟨b, hb, hx, hA⟩ => ⟨⟨b, hb, hx⟩, hA⟩⟩
  rw [hEq]
  exact Finset.card_biUnion_le

/-- Lemma 5(2): For any independent set `S` with `|Q \ S| ≤ 26` and `X₂(S)` nonempty,
    `8 * |X₂(S)| + 11 ≤ 3 * |D₂(S)|`. -/
theorem total_x2_deficit (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    {k : ℕ} {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26)
    (hX2_ne : (X2Set S).Nonempty) :
    8 * (X2Set S).card + 11 ≤ 3 * (D2Set S).card := by
  classical
  let Keys : Finset (Finset (Fin k) × Vk k) := (X2Set S).image key2
  let K (a : Finset (Fin k) × Vk k) : Finset (Vk k) := twoBlockGroup S a.1 a.2
  let D (a : Finset (Fin k) × Vk k) : Finset (Vk k) := nbrQSet (K a)
  have hK_ne : ∀ a ∈ Keys, (K a).Nonempty := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, rfl, fun r hr => by dsimp only [key2] at hr ⊢; rw [if_neg hr]⟩⟩
  have hK_bound : ∀ a ∈ Keys, isValidS (D a).card ∧ (K a).card ≤ bBound (D a).card :=
    fun a ha => twoBlockGroup_bound hl hdacc hS hD (hK_ne a ha)
  have hX2_eq : X2Set S = Keys.biUnion K := by
    ext w
    simp only [Finset.mem_biUnion, K, twoBlockGroup, Finset.mem_filter]
    constructor
    · intro hw; exact ⟨key2 w, Finset.mem_image_of_mem key2 hw, hw, rfl,
        fun r hr => by dsimp only [key2] at hr ⊢; rw [if_neg hr]⟩
    · rintro ⟨_, _, hw, _, _⟩; exact hw
  have hK_disj : Set.PairwiseDisjoint (↑Keys : Set _) K := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr fun w hwa hwb => hne ?_
    dsimp only [K] at hwa hwb
    rw [twoBlockGroup, Finset.mem_filter] at hwa hwb
    rcases Finset.mem_image.mp ha with ⟨ua, hua, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨ub, hub, rfl⟩
    have hI : outBlocks ua = outBlocks ub := hwa.2.1.symm.trans hwb.2.1
    refine Prod.ext hI (funext fun r => ?_)
    by_cases hr : r ∈ outBlocks ua
    · have hr' : r ∈ outBlocks ub := hI ▸ hr
      simp [key2, hr, hr']
    · have hr' : r ∉ outBlocks ub := fun h => hr (hI.symm ▸ h)
      exact (hwa.2.2 r hr).symm.trans (hwb.2.2 r hr')
  have hD2_eq : D2Set S = Keys.biUnion D := by
    ext u; simp only [D2Set, D, nbrQSet, Finset.mem_biUnion, hX2_eq]
    constructor
    · rintro ⟨w, ⟨a, ha, hw⟩, huw⟩; exact ⟨a, ha, w, hw, huw⟩
    · rintro ⟨a, ha, w, hw, huw⟩; exact ⟨w, ⟨a, ha, hw⟩, huw⟩
  -- Overlap adjacency on `Keys`: `ov a b ↔ a ≠ b ∧ (D a ∩ D b).Nonempty`
  let ov (a b : Finset (Fin k) × Vk k) : Prop := a ≠ b ∧ (D a ∩ D b).Nonempty
  have hov_le : ∀ a ∈ Keys, ∀ b ∈ Keys, a ≠ b → (D a ∩ D b).card ≤ mi (D a).card (D b).card := by
    intro a ha b hb hab
    by_cases h : (D a ∩ D b).Nonempty
    · exact (overlap_inter_le_mi hl hdacc hS hD ha hb hab h).2.2
    · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h]
  -- Every vertex in a component of size ≥ 2 has `isValidS20 (D a).card`!
  have hs20_of_ov : ∀ a ∈ Keys, ∀ b ∈ Keys, ov a b → isValidS20 (D a).card := by
    intro a ha b hb ⟨hab, hov_ab⟩
    have hba := (hK_bound a ha).1
    have hbb := (hK_bound b hb).1
    have hle_mi := hov_le a ha b hb hab
    have hsub : D a ∪ D b ⊆ Qstd k \ S := by
      refine Finset.union_subset ?_ ?_
      · exact (Finset.biUnion_subset_biUnion_of_subset_left nbrQ
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans (nbrQSet_subset_deleted hS)
      · exact (Finset.biUnion_subset_biUnion_of_subset_left nbrQ
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans (nbrQSet_subset_deleted hS)
    have hu26 : (D a ∪ D b).card ≤ 26 := (Finset.card_le_card hsub).trans hD
    have hiu := Finset.card_union_add_card_inter (D a) (D b)
    have hdiff_ge6 : 6 ≤ (D b).card - mi (D a).card (D b).card := by
      unfold mi; split_ifs
      · omega
      · rcases hbb with hb9 | ⟨hb12, _⟩ <;> omega
    rcases hba with ha9 | ⟨ha12, ha26⟩
    · exact Or.inl ha9
    · exact Or.inr ⟨ha12, by omega⟩
  -- For any subset `H ⊆ Keys` where every `a ∈ H` has `isValidS20 (D a).card`, `H.card ≤ 4`!
  have hH_le4 : ∀ H : Finset (Finset (Fin k) × Vk k), H ⊆ Keys →
      (∀ a ∈ H, isValidS20 (D a).card) → H.card ≤ 4 := by
    intro H hH hs20
    by_contra hgt
    have h5 : 5 ≤ H.card := by omega
    obtain ⟨H5, hH5_sub, hH5_card⟩ := Finset.exists_subset_card_eq h5
    obtain ⟨e⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, hH5_card, Fintype.card_fin] :
      Fintype.card H5 = Fintype.card (Fin 5))
    let f : Fin 5 → Finset (Fin k) × Vk k := fun t => (e.symm t).1
    have hf_inj : Function.Injective f := fun s t h => e.symm.injective (Subtype.ext h)
    have hf_H : ∀ t : Fin 5, f t ∈ H := fun t => hH5_sub (e.symm t).2
    have hf_K : ∀ t : Fin 5, f t ∈ Keys := fun t => hH (hf_H t)
    have hf_20 : ∀ t : Fin 5, isValidS20 (D (f t)).card := fun t => hs20 (f t) (hf_H t)
    have hk4 : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ¬ (ov (f a) (f b) ∧ ov (f a) (f c) ∧ ov (f a) (f d) ∧
           ov (f b) (f c) ∧ ov (f b) (f d) ∧ ov (f c) (f d)) := by
      intro a b c d hab hac had hbc hbd hcd hclq
      let g : Fin 4 → Finset (Fin k) × Vk k := ![f a, f b, f c, f d]
      have hg_mem : ∀ t : Fin 4, g t ∈ Keys := fun t => by fin_cases t <;> exact hf_K _
      have hg_inj : Function.Injective g := by
        intro s t hst; fin_cases s <;> fin_cases t <;>
          first | rfl | exact absurd (hf_inj hst) (by assumption) | exact absurd (hf_inj hst).symm (by assumption)
      have hg_ov : ∀ s t : Fin 4, s ≠ t → (D (g s) ∩ D (g t)).Nonempty := by
        have hsym : ∀ x y, (D x ∩ D y).Nonempty → (D y ∩ D x).Nonempty := fun x y h => by
          rwa [Finset.inter_comm]
        intro s t hst
        fin_cases s <;> fin_cases t
        · exact absurd rfl hst
        · exact hclq.1.2
        · exact hclq.2.1.2
        · exact hclq.2.2.1.2
        · exact hsym _ _ hclq.1.2
        · exact absurd rfl hst
        · exact hclq.2.2.2.1.2
        · exact hclq.2.2.2.2.1.2
        · exact hsym _ _ hclq.2.1.2
        · exact hsym _ _ hclq.2.2.2.1.2
        · exact absurd rfl hst
        · exact hclq.2.2.2.2.2.2
        · exact hsym _ _ hclq.2.2.1.2
        · exact hsym _ _ hclq.2.2.2.2.1.2
        · exact hsym _ _ hclq.2.2.2.2.2.2
        · exact absurd rfl hst
      exact overlap_graph_k4_free hl hdacc hS hD g hg_mem hg_inj hg_ov
    have hsub_D : ∀ (T : Finset (Fin 5)), (T.biUnion fun t => D (f t)).card ≤ 26 := fun T => by
      have hsub : (T.biUnion fun t => D (f t)) ⊆ Qstd k \ S :=
        Finset.biUnion_subset.mpr fun t _ =>
          (Finset.biUnion_subset_biUnion_of_subset_left nbrQ
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans (nbrQSet_subset_deleted hS)
      exact (Finset.card_le_card hsub).trans hD
    have hov_sym : ∀ u v : Fin 5, ov (f u) (f v) → ov (f v) (f u) := fun u v ⟨hne, hne'⟩ =>
      ⟨hne.symm, Finset.inter_comm (D (f u)) (D (f v)) ▸ hne'⟩
    rcases k4free_fin5_structure (fun u v => ov (f u) (f v)) hov_sym hk4 with
      ⟨a, b, c, hab, hac, hbc, hnab, hnac, hnbc⟩ |
      ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hnab, hncd⟩
    · -- Case 1: `{a, b, c}` is an independent set of size 3; pick any 4th vertex `d ∈ Fin 5 \ {a, b, c}`
      have hex_d : ∃ d : Fin 5, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
        have hlt : ({a, b, c} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
          have : ({a, b, c} : Finset (Fin 5)).card ≤ 3 := by
            have h1 := Finset.card_insert_le a ({b, c} : Finset (Fin 5))
            have h2 := Finset.card_insert_le b ({c} : Finset (Fin 5))
            simp at h2; omega
          simp [Fintype.card_fin]; omega
        obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
      obtain ⟨d, hda, hdb, hdc⟩ := hex_d
      have hdisj_ab : Disjoint (D (f a)) (D (f b)) := Finset.not_nonempty_iff_eq_empty.mp
        (fun h => hnab ⟨fun heq => hab (hf_inj heq), h⟩) |> Finset.disjoint_iff_inter_eq_empty.mpr
      have hdisj_ac : Disjoint (D (f a)) (D (f c)) := Finset.not_nonempty_iff_eq_empty.mp
        (fun h => hnac ⟨fun heq => hac (hf_inj heq), h⟩) |> Finset.disjoint_iff_inter_eq_empty.mpr
      have hdisj_bc : Disjoint (D (f b)) (D (f c)) := Finset.not_nonempty_iff_eq_empty.mp
        (fun h => hnbc ⟨fun heq => hbc (hf_inj heq), h⟩) |> Finset.disjoint_iff_inter_eq_empty.mpr
      have hU3 : (({a, b, c} : Finset (Fin 5)).biUnion fun t => D (f t)).card =
          (D (f a)).card + (D (f b)).card + (D (f c)).card := by
        have hEq : ({a, b, c} : Finset (Fin 5)).biUnion (fun t => D (f t)) = D (f a) ∪ D (f b) ∪ D (f c) := by
          ext x; simp [or_assoc]
        rw [hEq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ac, hdisj_bc⟩),
          Finset.card_union_of_disjoint hdisj_ab]
      have hstep := card_union_biUnion_ge ({a, b, c} : Finset (Fin 5)) (fun t => D (f t)) (D (f d))
      have hsum_inter : ∑ t ∈ ({a, b, c} : Finset (Fin 5)), (D (f t) ∩ D (f d)).card ≤
          mi (D (f a)).card (D (f d)).card + mi (D (f b)).card (D (f d)).card + mi (D (f c)).card (D (f d)).card := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        have h1 := hov_le (f a) (hf_K a) (f d) (hf_K d) (fun h => hda (hf_inj h).symm)
        have h2 := hov_le (f b) (hf_K b) (f d) (hf_K d) (fun h => hdb (hf_inj h).symm)
        have h3 := hov_le (f c) (hf_K c) (f d) (hf_K d) (fun h => hdc (hf_inj h).symm)
        omega
      have hU4_le : (({a, b, c} : Finset (Fin 5)).biUnion (fun t => D (f t)) ∪ D (f d)).card ≤ 26 := by
        have hEq : ({a, b, c} : Finset (Fin 5)).biUnion (fun t => D (f t)) ∪ D (f d) =
            ({a, b, c, d} : Finset (Fin 5)).biUnion (fun t => D (f t)) := by ext x; simp [or_assoc]
        rw [hEq]; exact hsub_D {a, b, c, d}
      have h28 := m5_indep3_ge_28 (hf_20 a) (hf_20 b) (hf_20 c) (hf_20 d)
      omega
    · -- Case 2: two disjoint non-edges `{a, b}` and `{c, d}`
      have hcase_ordered : ∀ (u v x y : Fin 5),
          u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → x ≠ y →
          ¬ ov (f u) (f v) → ¬ ov (f x) (f y) →
          (D (f x)).card + (D (f y)).card ≤ (D (f u)).card + (D (f v)).card → False := by
        intro u v x y huv hux huy hvx hvy hxy hnuv hnxy hge
        have hdisj_uv : Disjoint (D (f u)) (D (f v)) := Finset.not_nonempty_iff_eq_empty.mp
          (fun h => hnuv ⟨fun heq => huv (hf_inj heq), h⟩) |> Finset.disjoint_iff_inter_eq_empty.mpr
        have hdisj_xy : Disjoint (D (f x)) (D (f y)) := Finset.not_nonempty_iff_eq_empty.mp
          (fun h => hnxy ⟨fun heq => hxy (hf_inj heq), h⟩) |> Finset.disjoint_iff_inter_eq_empty.mpr
        -- `|(D u ∪ D v) ∪ (D x ∪ D y)| ≥ |D u ∪ D v| + |D x ∪ D y| - |(D u ∪ D v) ∩ (D x ∪ D y)|`
        -- Even cleaner: sequential inclusion `[u, v, x, y]` where `D x ∩ D y = ∅`!
        have hUV : (({u, v} : Finset (Fin 5)).biUnion fun t => D (f t)).card = (D (f u)).card + (D (f v)).card := by
          have hEq : ({u, v} : Finset (Fin 5)).biUnion (fun t => D (f t)) = D (f u) ∪ D (f v) := by ext z; simp
          rw [hEq, Finset.card_union_of_disjoint hdisj_uv]
        have hstep1 := card_union_biUnion_ge ({u, v} : Finset (Fin 5)) (fun t => D (f t)) (D (f x))
        have hstep2 := card_union_biUnion_ge ({u, v, x} : Finset (Fin 5)) (fun t => D (f t)) (D (f y))
        have hEq1 : ({u, v} : Finset (Fin 5)).biUnion (fun t => D (f t)) ∪ D (f x) =
            ({u, v, x} : Finset (Fin 5)).biUnion (fun t => D (f t)) := by ext z; simp [or_assoc]
        have hEq2 : ({u, v, x} : Finset (Fin 5)).biUnion (fun t => D (f t)) ∪ D (f y) =
            ({u, v, x, y} : Finset (Fin 5)).biUnion (fun t => D (f t)) := by ext z; simp [or_assoc]
        rw [hEq1] at hstep1; rw [hEq2] at hstep2
        have hsum1 : ∑ t ∈ ({u, v} : Finset (Fin 5)), (D (f t) ∩ D (f x)).card ≤
            mi (D (f u)).card (D (f x)).card + mi (D (f v)).card (D (f x)).card := by
          rw [Finset.sum_pair huv]
          exact Nat.add_le_add
            (hov_le (f u) (hf_K u) (f x) (hf_K x) (fun h => hux (hf_inj h)))
            (hov_le (f v) (hf_K v) (f x) (hf_K x) (fun h => hvx (hf_inj h)))
        have hsum2 : ∑ t ∈ ({u, v, x} : Finset (Fin 5)), (D (f t) ∩ D (f y)).card ≤
            mi (D (f u)).card (D (f y)).card + mi (D (f v)).card (D (f y)).card := by
          rw [Finset.sum_insert (by simp [huv, hux]), Finset.sum_pair hvx]
          have hxy0 : (D (f x) ∩ D (f y)).card = 0 := by
            rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_xy, Finset.card_empty]
          have h1 := hov_le (f u) (hf_K u) (f y) (hf_K y) (fun h => huy (hf_inj h))
          have h2 := hov_le (f v) (hf_K v) (f y) (hf_K y) (fun h => hvy (hf_inj h))
          omega
        have hle26 := hsub_D {u, v, x, y}
        have h28 := m5_two_nonedges_ge_28 (hf_20 u) (hf_20 v) (hf_20 x) (hf_20 y) hge
        omega
      rcases le_total ((D (f c)).card + (D (f d)).card) ((D (f a)).card + (D (f b)).card) with hle | hle
      · exact hcase_ordered a b c d hab hac had hbc hbd hcd hnab hncd hle
      · exact hcase_ordered c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab hncd hnab hle
  -- Now prove that for ANY nonempty connected component `H ⊆ Keys` (closed under `ov`),
  -- `8 * ∑_{a ∈ H} |K a| + 11 ≤ 3 * |H.biUnion D|`!
  have hcomp_bound : ∀ H : Finset (Finset (Fin k) × Vk k),
      H ⊆ Keys → H.Nonempty →
      (∀ a ∈ H, 2 ≤ H.card → ∃ b ∈ H, ov a b) →
      8 * (∑ a ∈ H, (K a).card) + 11 ≤ 3 * (H.biUnion D).card := by
    intro H hH hHne hconn
    have hH26 : (H.biUnion D).card ≤ 26 := by
      have hsub : H.biUnion D ⊆ Qstd k \ S := Finset.biUnion_subset.mpr fun a _ =>
        (Finset.biUnion_subset_biUnion_of_subset_left nbrQ
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans (nbrQSet_subset_deleted hS)
      exact (Finset.card_le_card hsub).trans hD
    by_cases hH1 : H.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hH1
      have haK : a ∈ Keys := hH (Finset.mem_singleton_self a)
      rw [Finset.sum_singleton, Finset.singleton_biUnion]
      have hb := hK_bound a haK
      have h1 := deficit_m1 hb.1
      omega
    · have hH2 : 2 ≤ H.card := by have := Finset.card_pos.mpr hHne; omega
      have hs20 : ∀ a ∈ H, isValidS20 (D a).card := fun a ha => by
        obtain ⟨b, hb, hov_ab⟩ := hconn a ha hH2
        exact hs20_of_ov a (hH ha) b (hH hb) hov_ab
      have hle4 := hH_le4 H hH hs20
      have hcases : H.card = 2 ∨ H.card = 3 ∨ H.card = 4 := by omega
      rcases hcases with h2 | h3 | h4
      · -- `m = 2`
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        have haK := hH (Finset.mem_insert_self a {b})
        have hbK := hH (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hba := (hK_bound a haK).2
        have hbb := (hK_bound b hbK).2
        have hU : (D a).card + (D b).card - mi (D a).card (D b).card ≤ (({a, b} : Finset _).biUnion D).card := by
          have hEq : ({a, b} : Finset _).biUnion D = D a ∪ D b := by ext x; simp
          rw [hEq]
          have := card_union_ge_sub (D a) (D b) (hov_le a haK b hbK hab)
          have hmi_le : mi (D a).card (D b).card ≤ (D b).card := by
            unfold mi; split_ifs <;> omega
          omega
        have hm2 := deficit_m2 (hs20 a (by simp)) (hs20 b (by simp))
        rw [Finset.sum_pair hab]
        omega
      · -- `m = 3`
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
        -- Sort `(a, b, c)` so `(D x).card ≥ (D y).card ≥ (D z).card`
        have hsorted : ∀ (x y z : Finset (Fin k) × Vk k),
            ({x, y, z} : Finset _) = {a, b, c} →
            x ≠ y → x ≠ z → y ≠ z →
            (D y).card ≤ (D x).card → (D z).card ≤ (D y).card →
            8 * (∑ u ∈ ({a, b, c} : Finset _), (K u).card) + 11 ≤ 3 * (({a, b, c} : Finset _).biUnion D).card := by
          intro x y z hEq hxy hxz hyz hyx hzy
          rw [← hEq]
          have hxK : x ∈ Keys := hH (hEq ▸ by simp)
          have hyK : y ∈ Keys := hH (hEq ▸ by simp)
          have hzK : z ∈ Keys := hH (hEq ▸ by simp)
          have h1 := card_union_ge_sub (D x) (D y) (hov_le x hxK y hyK hxy)
          have h2 := card_union_biUnion_ge ({x, y} : Finset _) D (D z)
          have hEq1 : ({x, y} : Finset _).biUnion D = D x ∪ D y := by ext u; simp
          have hEq2 : ({x, y} : Finset _).biUnion D ∪ D z = ({x, y, z} : Finset _).biUnion D := by
            ext u; simp [or_assoc]
          rw [hEq2] at h2; rw [hEq1] at h2
          have hsum_iz : ∑ u ∈ ({x, y} : Finset _), (D u ∩ D z).card ≤
              mi (D x).card (D z).card + mi (D y).card (D z).card := by
            rw [Finset.sum_pair hxy]
            exact Nat.add_le_add (hov_le x hxK z hzK hxz) (hov_le y hyK z hzK hyz)
          have hlb_le : (D x).card + ((D y).card - mi (D x).card (D y).card) +
              ((D z).card - mi (D x).card (D z).card - mi (D y).card (D z).card) ≤
              (({x, y, z} : Finset _).biUnion D).card := by omega
          have hlb26 : (D x).card + ((D y).card - mi (D x).card (D y).card) +
              ((D z).card - mi (D x).card (D z).card - mi (D y).card (D z).card) ≤ 26 :=
            hlb_le.trans (hEq.symm ▸ hH26)
          have hm3 := deficit_m3 (hs20 x (hEq ▸ by simp)) (hs20 y (hEq ▸ by simp)) (hs20 z (hEq ▸ by simp))
            hyx hzy hlb26
          rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
          have hbx := (hK_bound x hxK).2; have hby := (hK_bound y hyK).2; have hbz := (hK_bound z hzK).2
          omega
        rcases le_total (D b).card (D a).card with hba | hab' <;>
          rcases le_total (D c).card (D b).card with hcb | hbc' <;>
          rcases le_total (D c).card (D a).card with hca | hac'
        · exact hsorted a b c rfl hab hac hbc hba hcb
        · exact hsorted a b c rfl hab hac hbc hba hcb
        · exact hsorted a c b (by ext u; simp [or_comm, or_left_comm, or_assoc]) hac hab hbc.symm hca hbc'
        · exact hsorted c a b (by ext u; simp [or_comm, or_left_comm, or_assoc]) hac.symm hbc.symm hab hac' hba
        · exact hsorted b a c (by ext u; simp [or_comm, or_left_comm, or_assoc]) hab.symm hbc hac hab' hca
        · exact hsorted b c a (by ext u; simp [or_comm, or_left_comm, or_assoc]) hbc hab.symm hac.symm hcb hac'
        · exact hsorted b a c (by ext u; simp [or_comm, or_left_comm, or_assoc]) hab.symm hbc hac hab' hca
        · exact hsorted c b a (by ext u; simp [or_comm, or_left_comm, or_assoc]) hbc.symm hac.symm hab.symm hbc' hab'
      · -- `m = 4`: `H` is `K_4`-free, so it has a non-edge `{v2, v3}`!
        obtain ⟨e⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, h4, Fintype.card_fin] :
          Fintype.card H = Fintype.card (Fin 4))
        let f : Fin 4 → Finset (Fin k) × Vk k := fun t => (e.symm t).1
        have hf_inj : Function.Injective f := fun s t h => e.symm.injective (Subtype.ext h)
        have hf_H : ∀ t : Fin 4, f t ∈ H := fun t => (e.symm t).2
        have hf_K : ∀ t : Fin 4, f t ∈ Keys := fun t => hH (hf_H t)
        -- By `overlap_graph_k4_free`, there exist `p ≠ q : Fin 4` with `Disjoint (D (f p)) (D (f q))`
        have hex_ne : ∃ p q : Fin 4, p ≠ q ∧ Disjoint (D (f p)) (D (f q)) := by
          by_contra hall; push_neg at hall
          exact overlap_graph_k4_free hl hdacc hS hD f hf_K hf_inj fun s t hst =>
            Finset.not_disjoint_iff_nonempty_inter.mp (hall s t hst)
        obtain ⟨p, q, hpq, hdisj_pq⟩ := hex_ne
        have hrem2 : ((Finset.univ : Finset (Fin 4)) \ {p, q}).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hpq]
        obtain ⟨r, s, hrs, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
        have hr_pq : r ≠ p ∧ r ≠ q := by
          have : r ∈ (Finset.univ : Finset (Fin 4)) \ {p, q} := hrem_eq ▸ by simp
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this; tauto
        have hs_pq : s ≠ p ∧ s ≠ q := by
          have : s ∈ (Finset.univ : Finset (Fin 4)) \ {p, q} := hrem_eq ▸ by simp
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this; tauto
        have h4_bound : ∀ (v0 v1 v2 v3 : Fin 4),
            v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
            Disjoint (D (f v2)) (D (f v3)) →
            (D (f v1)).card ≤ (D (f v0)).card → (D (f v3)).card ≤ (D (f v2)).card →
            8 * (∑ a ∈ H, (K a).card) + 11 ≤ 3 * (H.biUnion D).card := by
          intro v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 hdisj23 hle01 hle23
          have hH_v : H = {f v0, f v1, f v2, f v3} := by
            have h4eq : (Finset.univ : Finset (Fin 4)) = {v0, v1, v2, v3} := by
              symm
              exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
                rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
                  Finset.card_insert_of_notMem (by simp [h12, h13]),
                  Finset.card_pair h23, Finset.card_univ, Fintype.card_fin])
            ext x
            constructor
            · intro hx
              have ht : e ⟨x, hx⟩ ∈ ({v0, v1, v2, v3} : Finset (Fin 4)) := h4eq ▸ Finset.mem_univ _
              have hfx : f (e ⟨x, hx⟩) = x := by simp [f]
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
              rcases ht with h | h | h | h <;> rw [← hfx, h] <;> simp
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> exact hf_H _
          -- Ordering 1: `[v2, v3, v0, v1]`
          have hlb1 : (D (f v2)).card + (D (f v3)).card +
              ((D (f v0)).card - mi (D (f v2)).card (D (f v0)).card - mi (D (f v3)).card (D (f v0)).card) +
              ((D (f v1)).card - mi (D (f v2)).card (D (f v1)).card - mi (D (f v3)).card (D (f v1)).card -
                mi (D (f v0)).card (D (f v1)).card) ≤ (H.biUnion D).card := by
            have hU23 : (({f v2, f v3} : Finset _).biUnion D).card = (D (f v2)).card + (D (f v3)).card := by
              have hEq : ({f v2, f v3} : Finset _).biUnion D = D (f v2) ∪ D (f v3) := by ext u; simp
              rw [hEq, Finset.card_union_of_disjoint hdisj23]
            have hst1 := card_union_biUnion_ge ({f v2, f v3} : Finset _) D (D (f v0))
            have hst2 := card_union_biUnion_ge ({f v2, f v3, f v0} : Finset _) D (D (f v1))
            have hEq1 : ({f v2, f v3} : Finset _).biUnion D ∪ D (f v0) = ({f v2, f v3, f v0} : Finset _).biUnion D := by
              simp only [Finset.biUnion_insert, Finset.singleton_biUnion]; ac_rfl
            have hEq2 : ({f v2, f v3, f v0} : Finset _).biUnion D ∪ D (f v1) = H.biUnion D := by
              rw [hH_v]; simp only [Finset.biUnion_insert, Finset.singleton_biUnion]; ac_rfl
            rw [hEq1] at hst1; rw [hEq2] at hst2
            have hs1 : ∑ u ∈ ({f v2, f v3} : Finset _), (D u ∩ D (f v0)).card ≤
                mi (D (f v2)).card (D (f v0)).card + mi (D (f v3)).card (D (f v0)).card := by
              rw [Finset.sum_pair (fun h => h23 (hf_inj h))]
              exact Nat.add_le_add
                (hov_le (f v2) (hf_K v2) (f v0) (hf_K v0) (fun h => h02 (hf_inj h).symm))
                (hov_le (f v3) (hf_K v3) (f v0) (hf_K v0) (fun h => h03 (hf_inj h).symm))
            have hs2 : ∑ u ∈ ({f v2, f v3, f v0} : Finset _), (D u ∩ D (f v1)).card ≤
                mi (D (f v2)).card (D (f v1)).card + mi (D (f v3)).card (D (f v1)).card +
                mi (D (f v0)).card (D (f v1)).card := by
              rw [Finset.sum_insert (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => h23 (hf_inj h), fun h => h02 (hf_inj h).symm⟩),
                Finset.sum_pair (fun h => h03 (hf_inj h).symm)]
              have i1 := hov_le (f v2) (hf_K v2) (f v1) (hf_K v1) (fun h => h12 (hf_inj h).symm)
              have i2 := hov_le (f v3) (hf_K v3) (f v1) (hf_K v1) (fun h => h13 (hf_inj h).symm)
              have i3 := hov_le (f v0) (hf_K v0) (f v1) (hf_K v1) (fun h => h01 (hf_inj h))
              omega
            omega
          -- Ordering 2: `[v0, v2, v3, v1]`
          have hlb2 : (D (f v0)).card +
              ((D (f v2)).card - mi (D (f v0)).card (D (f v2)).card) +
              ((D (f v3)).card - mi (D (f v0)).card (D (f v3)).card) +
              ((D (f v1)).card - mi (D (f v0)).card (D (f v1)).card - mi (D (f v2)).card (D (f v1)).card -
                mi (D (f v3)).card (D (f v1)).card) ≤ (H.biUnion D).card := by
            have hst1 := card_union_ge_sub (D (f v0)) (D (f v2))
              (hov_le (f v0) (hf_K v0) (f v2) (hf_K v2) (fun h => h02 (hf_inj h)))
            have hst2 := card_union_biUnion_ge ({f v0, f v2} : Finset _) D (D (f v3))
            have hst3 := card_union_biUnion_ge ({f v0, f v2, f v3} : Finset _) D (D (f v1))
            have hEq0 : ({f v0, f v2} : Finset _).biUnion D = D (f v0) ∪ D (f v2) := by ext u; simp
            have hEq1 : ({f v0, f v2} : Finset _).biUnion D ∪ D (f v3) = ({f v0, f v2, f v3} : Finset _).biUnion D := by
              simp only [Finset.biUnion_insert, Finset.singleton_biUnion]; ac_rfl
            have hEq2 : ({f v0, f v2, f v3} : Finset _).biUnion D ∪ D (f v1) = H.biUnion D := by
              rw [hH_v]; simp only [Finset.biUnion_insert, Finset.singleton_biUnion]; ac_rfl
            rw [hEq1] at hst2; rw [hEq0] at hst2; rw [hEq2] at hst3
            have hs2 : ∑ u ∈ ({f v0, f v2} : Finset _), (D u ∩ D (f v3)).card ≤
                mi (D (f v0)).card (D (f v3)).card := by
              rw [Finset.sum_pair (fun h => h02 (hf_inj h))]
              have h23_0 : (D (f v2) ∩ D (f v3)).card = 0 := by
                rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj23, Finset.card_empty]
              have i1 := hov_le (f v0) (hf_K v0) (f v3) (hf_K v3) (fun h => h03 (hf_inj h))
              omega
            have hs3 : ∑ u ∈ ({f v0, f v2, f v3} : Finset _), (D u ∩ D (f v1)).card ≤
                mi (D (f v0)).card (D (f v1)).card + mi (D (f v2)).card (D (f v1)).card +
                mi (D (f v3)).card (D (f v1)).card := by
              rw [Finset.sum_insert (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => h02 (hf_inj h), fun h => h03 (hf_inj h)⟩),
                Finset.sum_pair (fun h => h23 (hf_inj h))]
              have i1 := hov_le (f v0) (hf_K v0) (f v1) (hf_K v1) (fun h => h01 (hf_inj h))
              have i2 := hov_le (f v2) (hf_K v2) (f v1) (hf_K v1) (fun h => h12 (hf_inj h).symm)
              have i3 := hov_le (f v3) (hf_K v3) (f v1) (hf_K v1) (fun h => h13 (hf_inj h).symm)
              omega
            omega
          have hmax_le : max _ _ ≤ (H.biUnion D).card := max_le hlb1 hlb2
          have hm4 := deficit_m4 (hs20 (f v0) (hf_H v0)) (hs20 (f v1) (hf_H v1))
            (hs20 (f v2) (hf_H v2)) (hs20 (f v3) (hf_H v3)) hle01 hle23 (hmax_le.trans hH26)
          have hsumK : ∑ a ∈ H, (K a).card =
              (K (f v0)).card + (K (f v1)).card + (K (f v2)).card + (K (f v3)).card := by
            rw [hH_v,
              Finset.sum_insert (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => h01 (hf_inj h), fun h => h02 (hf_inj h), fun h => h03 (hf_inj h)⟩),
              Finset.sum_insert (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => h12 (hf_inj h), fun h => h13 (hf_inj h)⟩),
              Finset.sum_pair (fun h => h23 (hf_inj h))]
            ring
          have hb0 := (hK_bound (f v0) (hf_K v0)).2; have hb1 := (hK_bound (f v1) (hf_K v1)).2
          have hb2 := (hK_bound (f v2) (hf_K v2)).2; have hb3 := (hK_bound (f v3) (hf_K v3)).2
          omega
        rcases le_total (D (f s)).card (D (f r)).card with hrs_le | hsr_le <;>
          rcases le_total (D (f q)).card (D (f p)).card with hqp_le | hpq_le
        · exact h4_bound r s p q hrs hr_pq.1 hr_pq.2 hs_pq.1 hs_pq.2 hpq hdisj_pq hrs_le hqp_le
        · exact h4_bound r s q p hrs hr_pq.2 hr_pq.1 hs_pq.2 hs_pq.1 hpq.symm hdisj_pq.symm hrs_le hpq_le
        · exact h4_bound s r p q hrs.symm hs_pq.1 hs_pq.2 hr_pq.1 hr_pq.2 hpq hdisj_pq hsr_le hqp_le
        · exact h4_bound s r q p hrs.symm hs_pq.2 hs_pq.1 hr_pq.2 hr_pq.1 hpq.symm hdisj_pq.symm hsr_le hpq_le
  -- Decompose `Keys` into connected components of the overlap graph by strong induction on `A.card`!
  -- Any nonempty `A ⊆ Keys` closed under `ov` satisfies `8 * ∑_{a ∈ A} |K a| + 11 ≤ 3 * |A.biUnion D|`.
  have hclosed_ind : ∀ n : ℕ, ∀ A : Finset (Finset (Fin k) × Vk k),
      A.card ≤ n → A ⊆ Keys → A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ Keys, ov a b → b ∈ A) →
      8 * (∑ a ∈ A, (K a).card) + 11 ≤ 3 * (A.biUnion D).card := by
    intro n
    induction n with
    | zero => intro A hA _ hne _; have := Finset.card_pos.mpr hne; omega
    | succ n ih =>
      classical
      intro A hA hAK hAne hAclosed
      -- Pick a vertex `a0 ∈ A` and take its connected component `H ⊆ A` (smallest nonempty subset containing `a0` closed under `ov`)
      obtain ⟨a0, ha0⟩ := hAne
      let reach (m : ℕ) : Finset (Finset (Fin k) × Vk k) :=
        Nat.rec {a0} (fun _ cur => cur ∪ A.filter fun b => ∃ a ∈ cur, ov a b) m
      have hreach_sub : ∀ m, reach m ⊆ A := by
        intro m; induction m with
        | zero => exact Finset.singleton_subset_iff.mpr ha0
        | succ m ihm => exact Finset.union_subset ihm (Finset.filter_subset _ _)
      have hreach_mono : ∀ m, reach m ⊆ reach (m + 1) := fun m => Finset.subset_union_left
      -- Since `reach m ⊆ A` and `A.card ≤ n + 1`, `reach` stabilizes at some `m ≤ A.card`
      have hex_stab : ∃ m, reach (m + 1) = reach m := by
        refine Classical.byContradiction fun hno => ?_
        push_neg at hno
        have hstrict : ∀ m, m + 1 ≤ (reach m).card := by
          intro m; induction m with
          | zero => simp [reach]
          | succ m ihm =>
            have hlt : (reach m).card < (reach (m + 1)).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hreach_mono m, (hno m).symm⟩)
            omega
        have := (hstrict A.card).trans (Finset.card_le_card (hreach_sub A.card))
        omega
      obtain ⟨m, hm_stab⟩ := hex_stab
      let H := reach m
      have hH_sub : H ⊆ A := hreach_sub m
      have hH_ne : H.Nonempty := ⟨a0, by
        have h0 : a0 ∈ reach 0 := Finset.mem_singleton_self a0
        have hinc : ∀ j, reach 0 ⊆ reach j := fun j => by
          induction j with | zero => exact subset_rfl | succ j ihj => exact ihj.trans (hreach_mono j)
        exact hinc m h0⟩
      have hH_closed_A : ∀ a ∈ H, ∀ b ∈ A, ov a b → b ∈ H := by
        intro a ha b hb hov_ab
        have : b ∈ reach (m + 1) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, a, ha, hov_ab⟩)
        rwa [hm_stab] at this
      -- Every vertex `a ∈ H` has a neighbor in `H` if `2 ≤ H.card`
      have hH_conn : ∀ a ∈ H, 2 ≤ H.card → ∃ b ∈ H, ov a b := by
        intro a ha hH2
        -- By induction on `j`: every `a ∈ reach j` either equals `a0` or has a neighbor in `reach j`
        have hreach_nbr : ∀ j, ∀ x ∈ reach j, x = a0 ∨ ∃ y ∈ reach j, ov x y := by
          intro j; induction j with
          | zero => intro x hx; left; exact Finset.mem_singleton.mp hx
          | succ j ihj =>
            intro x hx
            rcases Finset.mem_union.mp hx with hxj | hxf
            · rcases ihj x hxj with rfl | ⟨y, hy, hxy⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨y, Finset.mem_union_left _ hy, hxy⟩
            · rcases (Finset.mem_filter.mp hxf).2 with ⟨y, hy, hyx⟩
              exact Or.inr ⟨y, Finset.mem_union_left _ hy, hyx.1.symm, Finset.inter_comm (D y) (D x) ▸ hyx.2⟩
        rcases hreach_nbr m a ha with ha_eq | hnbr
        · -- `a = a0`, and since `H.card ≥ 2`, `reach 1` must contain some `b ≠ a0` with `ov a0 b`
          rw [ha_eq]
          have h01 : reach 0 ≠ reach 1 := by
            intro h01
            have hconst : ∀ j, reach j = reach 0 := fun j => by
              induction j with
              | zero => rfl
              | succ j ihj =>
                have : reach (j + 1) = reach j ∪ A.filter (fun b => ∃ a ∈ reach j, ov a b) := rfl
                rw [this, ihj]; exact h01.symm
            have hH1 : H.card = 1 := by simp [H, hconst m, reach]
            omega
          have hlt : (reach 0).card < (reach 1).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hreach_mono 0, h01⟩)
          obtain ⟨b, hb1, hb0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hbf : b ∈ A.filter fun b => ∃ a ∈ reach 0, ov a b := by
            rcases Finset.mem_union.mp hb1 with h | h
            · exact absurd h hb0
            · exact h
          rcases (Finset.mem_filter.mp hbf).2 with ⟨a', ha', ha'b⟩
          have ha'0 : a' = a0 := Finset.mem_singleton.mp ha'
          have hbH : b ∈ H := hH_closed_A a' (by
            have hinc : ∀ j, reach 0 ⊆ reach j := fun j => by
              induction j with | zero => exact subset_rfl | succ j ihj => exact ihj.trans (hreach_mono j)
            exact hinc m ha') b (Finset.mem_filter.mp hbf).1 ha'b
          exact ⟨b, hbH, ha'0 ▸ ha'b⟩
        · exact hnbr
      have hH_def := hcomp_bound H (hH_sub.trans hAK) hH_ne hH_conn
      rcases Classical.em (H = A) with hHA | hHA
      · rwa [hHA] at hH_def
      · let B := A \ H
        have hB_ne : B.Nonempty := Finset.sdiff_nonempty.mpr (fun h => hHA (Finset.Subset.antisymm hH_sub h))
        have hB_card : B.card ≤ n := by
          rw [Finset.card_sdiff_of_subset hH_sub]
          have := Finset.card_pos.mpr hH_ne; omega
        have hB_closed : ∀ a ∈ B, ∀ b ∈ Keys, ov a b → b ∈ B := by
          intro a ha b hb hov_ab
          rw [Finset.mem_sdiff] at ha ⊢
          refine ⟨hAclosed a ha.1 b hb hov_ab, fun hbH => ha.2 ?_⟩
          exact hH_closed_A b hbH a ha.1 ⟨hov_ab.1.symm, Finset.inter_comm (D a) (D b) ▸ hov_ab.2⟩
        have hB_def := ih B hB_card (Finset.sdiff_subset.trans hAK) hB_ne hB_closed
        have hdisj_HB : Disjoint H B := disjoint_sdiff_self_right
        have hunion_HB : H ∪ B = A := Finset.union_sdiff_of_subset hH_sub
        have hdisj_D : Disjoint (H.biUnion D) (B.biUnion D) := by
          refine Finset.disjoint_left.mpr fun u huH huB => ?_
          rcases Finset.mem_biUnion.mp huH with ⟨a, haH, hua⟩
          rcases Finset.mem_biUnion.mp huB with ⟨b, hbB, hub⟩
          have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hbB).2 (h ▸ haH)
          have hbH := hH_closed_A a haH b (Finset.mem_sdiff.mp hbB).1 ⟨hab, ⟨u, Finset.mem_inter.mpr ⟨hua, hub⟩⟩⟩
          exact (Finset.mem_sdiff.mp hbB).2 hbH
        have hsumA : ∑ a ∈ A, (K a).card = (∑ a ∈ H, (K a).card) + (∑ a ∈ B, (K a).card) := by
          rw [← hunion_HB, Finset.sum_union hdisj_HB]
        have hDA : (A.biUnion D).card = (H.biUnion D).card + (B.biUnion D).card := by
          rw [← hunion_HB, Finset.union_biUnion, Finset.card_union_of_disjoint hdisj_D]
        omega
  have hKeys_ne : Keys.Nonempty := hX2_ne.image key2
  have hfinal := hclosed_ind Keys.card Keys le_rfl subset_rfl hKeys_ne (fun _ _ _ hb _ => hb)
  have hX2_sum : (X2Set S).card = ∑ a ∈ Keys, (K a).card := by
    rw [hX2_eq, Finset.card_biUnion hK_disj]
  rw [hX2_sum, hD2_eq]
  exact hfinal

/-! ## Theorem 3: All-Dimension Local Optimality, `(81^k - 1)`-Rigidity, and Sharpness Ceiling `54` -/

/-- Theorem 3(1) for the standard product code `Qstd k = P^k`:
    if `|Q \ S| ≤ 26`, then `S ≠ Q → |S| < 81^k` and `¬(S ⊆ Q) → |S| ≤ 81^k - 2`. -/
theorem local_optimality_and_rigidity_std (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    {k : ℕ} {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26) :
    (S ≠ Qstd k → S.card < 81 ^ k) ∧
    (¬ S ⊆ Qstd k → S.card ≤ 81 ^ k - 2) := by
  have hQcard : (Qstd k).card = 81 ^ k := Qstd_card k
  have hsp1 : (S ∩ Qstd k).card + (S \ Qstd k).card = S.card := Finset.card_inter_add_card_sdiff S (Qstd k)
  have hsp2 : (Qstd k ∩ S).card + (Qstd k \ S).card = 81 ^ k := by
    rw [Finset.card_inter_add_card_sdiff, hQcard]
  rw [Finset.inter_comm] at hsp2
  -- First prove the `¬ S ⊆ Qstd k` part: `|S \ Q| + 2 ≤ |Q \ S|`
  have hnot_sub : ¬ S ⊆ Qstd k → S.card ≤ 81 ^ k - 2 := by
    intro hnsub
    have hX_ne : (S \ Qstd k).Nonempty := Finset.sdiff_nonempty.mpr hnsub
    have hpart : S \ Qstd k = X1Set S ∪ X2Set S := by
      ext w
      simp only [X1Set, X2Set, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        rcases outBlocks_card_one_or_two hS hD hw with h1 | h2
        · exact Or.inl ⟨hw, h1⟩
        · exact Or.inr ⟨hw, h2⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj12 : Disjoint (X1Set S) (X2Set S) := by
      rw [X1Set, X2Set, Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hX_sum : (S \ Qstd k).card = (X1Set S).card + (X2Set S).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj12]
    by_cases hX2_emp : X2Set S = ∅
    · -- `X₂ = ∅`, so `X₁ = S \ Q` is nonempty!
      have hX1_ne : (X1Set S).Nonempty := by
        rwa [hpart, hX2_emp, Finset.union_empty] at hX_ne
      -- Every nonempty one-block group has `|G| + 2 ≤ |N_Q(G)|`, and neighborhoods are disjoint!
      -- Even simpler: pick any `w0 ∈ X1Set S`, its group has `≥ 2` deficit, and all other groups
      -- have `|G| ≤ |N_Q(G)|` — in fact `line_discharging` with `D₂ = ∅` gives `|X₁| ≤ |D|`,
      -- wait: let's just sum `f_r - a_r ≥ 2` directly over the `ℓ ≥ 1` one-block groups!
      obtain ⟨w0, hw0⟩ := hX1_ne
      have h1_w0 : (outBlocks w0).card = 1 := (Finset.mem_filter.mp hw0).2
      have hk_pos : 0 < k := by
        obtain ⟨i0, _⟩ := Finset.card_eq_one.mp h1_w0
        exact Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 i0)
      let key (w : Vk k) : Fin k × Vk k :=
        if hw : (outBlocks w).card = 1 then
          let i := (Finset.card_eq_one.mp hw).choose
          (i, Function.update w i 0)
        else (⟨0, hk_pos⟩, w)
      let Keys : Finset (Fin k × Vk k) := (X1Set S).image key
      let G (p : Fin k × Vk k) : Finset (Vk k) := oneBlockGroup S p.1 p.2
      have hkey_spec : ∀ w ∈ X1Set S,
          outBlocks w = {(key w).1} ∧ (∀ r : Fin k, r ≠ (key w).1 → w r = (key w).2 r) := by
        intro w hw
        have h1 : (outBlocks w).card = 1 := (Finset.mem_filter.mp hw).2
        dsimp only [key]; rw [dif_pos h1]
        exact ⟨(Finset.card_eq_one.mp h1).choose_spec, fun r hr => (Function.update_of_ne hr _ _).symm⟩
      have hX1_eq : X1Set S = Keys.biUnion G := by
        ext w; simp only [Finset.mem_biUnion, G, oneBlockGroup, Finset.mem_filter]
        constructor
        · intro hw; have hk := hkey_spec w hw; exact ⟨key w, Finset.mem_image_of_mem key hw, hw, hk.1, hk.2⟩
        · rintro ⟨_, _, hw, _, _⟩; exact hw
      have hG_disj : Set.PairwiseDisjoint (↑Keys : Set (Fin k × Vk k)) G := by
        intro p₁ hp₁ p₂ hp₂ hne
        refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => hne ?_
        dsimp only [G] at hw₁ hw₂
        rw [oneBlockGroup, Finset.mem_filter] at hw₁ hw₂
        have hi : p₁.1 = p₂.1 := Finset.singleton_injective (hw₁.2.1.symm.trans hw₂.2.1)
        rcases Finset.mem_image.mp hp₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨u₂, hu₂, rfl⟩
        have h1 : (outBlocks u₁).card = 1 := (Finset.mem_filter.mp hu₁).2
        have h2 : (outBlocks u₂).card = 1 := (Finset.mem_filter.mp hu₂).2
        refine Prod.ext hi (funext fun r => ?_)
        by_cases hri : r = (key u₁).1
        · subst hri; dsimp only [key]; rw [dif_pos h1, dif_pos h2]
          have hi' : (Finset.card_eq_one.mp h1).choose = (Finset.card_eq_one.mp h2).choose := by
            simpa [key, dif_pos h1, dif_pos h2] using hi
          simp [hi']
        · exact (hw₁.2.2 r hri).symm.trans (hw₂.2.2 r (hi ▸ hri))
      have hNbr_disj : Set.PairwiseDisjoint (↑Keys : Set (Fin k × Vk k)) (fun p => nbrQSet (G p)) := by
        intro p₁ hp₁ p₂ hp₂ hne
        apply oneBlockGroup_nbr_disjoint hS
        by_cases hi : p₁.1 = p₂.1
        · right; by_contra hall; push_neg at hall; apply hne
          rcases Finset.mem_image.mp hp₁ with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨u₂, hu₂, rfl⟩
          have h1 : (outBlocks u₁).card = 1 := (Finset.mem_filter.mp hu₁).2
          have h2 : (outBlocks u₂).card = 1 := (Finset.mem_filter.mp hu₂).2
          refine Prod.ext hi (funext fun r => ?_)
          by_cases hri : r = (key u₁).1
          · subst hri; dsimp only [key]; rw [dif_pos h1, dif_pos h2]
            have hi' : (Finset.card_eq_one.mp h1).choose = (Finset.card_eq_one.mp h2).choose := by
              simpa [key, dif_pos h1, dif_pos h2] using hi
            simp [hi']
          · exact hall r hri
        · exact Or.inl hi
      have hterm2 : ∀ p ∈ Keys, (G p).card + 2 ≤ (nbrQSet (G p)).card := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        set i := (key w).1; set c := (key w).2
        have hk := hkey_spec w hw
        have hneG : (oneBlockGroup S i c).Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hk.1, hk.2⟩⟩
        have hf26 : (nbrQSet (oneBlockGroup S i c)).card ≤ 26 := by
          have hsub : nbrQSet (oneBlockGroup S i c) ⊆ Qstd k \ S :=
            (Finset.biUnion_subset_biUnion_of_subset_left nbrQ
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans (nbrQSet_subset_deleted hS)
          exact (Finset.card_le_card hsub).trans hD
        -- Project onto block `i` and use `outsider_deficit_ge_two`!
        set Grp := oneBlockGroup S i c with hGrp_def
        have hproj_inj : Set.InjOn (fun v : Vk k => v i) ((Grp : Finset (Vk k)) : Set (Vk k)) := by
          intro v₁ hv₁ v₂ hv₂ heq
          rw [Finset.mem_coe, hGrp_def, oneBlockGroup, Finset.mem_filter] at hv₁ hv₂
          funext r; by_cases hri : r = i; subst hri; exact heq; exact (hv₁.2.2 r hri).trans (hv₂.2.2 r hri).symm
        let Y : Finset V3 := Grp.image (fun v => v i)
        have hY_card : Y.card = Grp.card := Finset.card_image_of_injOn hproj_inj
        have hYO : Y ⊆ outsiders3 := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          rw [hGrp_def, oneBlockGroup, Finset.mem_filter] at hv
          have hi_mem : i ∈ outBlocks v := by rw [hv.2.1]; exact Finset.mem_singleton_self i
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi_mem).2⟩
        have hYInd : IsIndepSet G3 Y := fun x₁ hx₁ x₂ hx₂ hadj => by
          rcases Finset.mem_image.mp hx₁ with ⟨v₁, hv₁, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨v₂, hv₂, rfl⟩
          rw [hGrp_def, oneBlockGroup, Finset.mem_filter] at hv₁ hv₂
          apply hS v₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁.1).1).1
            v₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂.1).1).1
          refine ⟨fun h => G3.irrefl (h ▸ hadj), fun r => ?_⟩
          by_cases hri : r = i; subst hri; exact Or.inr hadj; rw [hv₁.2.2 r hri, hv₂.2.2 r hri]; exact conf3_refl _
        have hN_le : (planeNbrSet3 Y).card ≤ (nbrQSet Grp).card := by
          let lift : V3 → Vk k := fun x => Function.update c i x
          have hlift_inj : Function.Injective lift := fun x₁ x₂ h => by simpa [lift] using congrFun h i
          rw [← Finset.card_image_of_injective (planeNbrSet3 Y) hlift_inj]
          refine Finset.card_le_card fun u hu => ?_
          rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          rcases Finset.mem_biUnion.mp hx with ⟨y, hy, hxy⟩
          rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
          refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
          rw [hGrp_def, oneBlockGroup, Finset.mem_filter] at hv
          rw [mem_nbrQ_iff]; intro r
          by_cases hri : r = i
          · subst hri
            have hi_mem : i ∈ outBlocks v := by rw [hv.2.1]; exact Finset.mem_singleton_self i
            have hi_out : v i ∉ P3 := (Finset.mem_filter.mp hi_mem).2
            rw [if_neg hi_out]; simpa [lift] using hxy
          · have hr_in : v r ∈ P3 := by
              by_contra h; have : r ∈ outBlocks v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hv.2.1, Finset.mem_singleton] at this; exact hri this
            rw [if_pos hr_in]; dsimp only [lift]; rw [Function.update_of_ne hri]; exact (hv.2.2 r hri).symm
        have hGrp_le26 : (nbrQSet Grp).card ≤ 26 := hGrp_def ▸ hf26
        have hY_ne : Y.Nonempty := ⟨w i, Finset.mem_image_of_mem _ (by
          rw [hGrp_def]; exact Finset.mem_filter.mpr ⟨hw, hk.1, hk.2⟩)⟩
        have hdef := outsider_deficit_ge_two hl hYO hYInd hY_ne (hN_le.trans (by omega))
        change Grp.card + 2 ≤ (nbrQSet Grp).card
        omega
      have hD1_eq : D1Set S = Keys.biUnion (fun p => nbrQSet (G p)) := by
        ext u; simp only [D1Set, nbrQSet, Finset.mem_biUnion, hX1_eq]
        exact ⟨fun ⟨w, ⟨p, hp, hw⟩, huw⟩ => ⟨p, hp, w, hw, huw⟩, fun ⟨p, hp, w, hw, huw⟩ => ⟨w, ⟨p, hp, hw⟩, huw⟩⟩
      have hD1_sub : D1Set S ⊆ Qstd k \ S :=
        (Finset.biUnion_subset_biUnion_of_subset_left nbrQ (Finset.filter_subset _ _)).trans (nbrQSet_subset_deleted hS)
      have hsum : (X1Set S).card + 2 * Keys.card ≤ (D1Set S).card := by
        rw [hX1_eq, Finset.card_biUnion hG_disj, hD1_eq, Finset.card_biUnion hNbr_disj,
          show 2 * Keys.card = ∑ _p ∈ Keys, 2 by simp [mul_comm], ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hterm2
      have hKeys_pos : 1 ≤ Keys.card := Finset.card_pos.mpr ⟨key w0, Finset.mem_image_of_mem key hw0⟩
      have hD1_le := Finset.card_le_card hD1_sub
      rw [hX2_emp, Finset.card_empty, add_zero] at hX_sum
      omega
    · -- `X₂ ≠ ∅`: combine Lemma 3(2) (`line_discharging`) and Lemma 5(2) (`total_x2_deficit`)!
      have hX2_ne : (X2Set S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hX2_emp
      have h3 := line_discharging hl hS hD
      have h5 := total_x2_deficit hl hdacc hS hD hX2_ne
      omega
  refine ⟨fun hne => ?_, hnot_sub⟩
  by_cases hsub : S ⊆ Qstd k
  · have hlt : S.card < (Qstd k).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    omega
  · have hle := hnot_sub hsub
    have hpos : 1 ≤ 81 ^ k := Nat.one_le_pow k 81 (by norm_num)
    omega

/-- Theorem 3(1) for ANY product `Q = B₁ × ⋯ × B_k` of maximum planes `B_r ∈ ℬ` (`k ≥ 1`). -/
theorem local_optimality_and_rigidity (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    {k : ℕ} (B : Fin k → Finset V3) (hB : ∀ r : Fin k, B r ∈ allPlanes)
    {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S)
    (hD : ((Finset.univ.filter fun u : Vk k => ∀ r : Fin k, u r ∈ B r) \ S).card ≤ 26) :
    let Q := Finset.univ.filter fun u : Vk k => ∀ r : Fin k, u r ∈ B r
    (S ≠ Q → S.card < 81 ^ k) ∧ (¬ S ⊆ Q → S.card ≤ 81 ^ k - 2) := by
  classical
  intro Q
  -- Pull back via blockwise automorphisms `φ r` mapping `P3` to `B r`
  have hphi : ∀ r : Fin k, ∃ φ : SimpleGraph.Iso G3 G3, B r = P3.image φ :=
    fun r => planes_single_orbit (hB r)
  let φ : Fin k → SimpleGraph.Iso G3 G3 := fun r => (hphi r).choose
  have hφ_eq : ∀ r : Fin k, B r = P3.image (φ r) := fun r => (hphi r).choose_spec
  let Φ : Vk k ≃ Vk k := Equiv.piCongrRight fun r => (φ r).toEquiv
  let S' : Finset (Vk k) := S.map Φ.symm.toEmbedding
  have hS' : IsIndepSet (Gk k) S' := by
    intro x hx y hy ⟨hne, hconf⟩
    rw [Finset.mem_map] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    apply hS x₀ hx₀ y₀ hy₀
    refine ⟨fun h => hne (by rw [h]), fun r => ?_⟩
    rcases hconf r with heq | hadj
    · left; exact (φ r).symm.injective heq
    · right; exact (φ r).symm.map_adj_iff.mp hadj
  have hQ_iff : ∀ u : Vk k, Φ u ∈ Q ↔ u ∈ Qstd k := fun u => by
    simp only [Q, Qstd, Finset.mem_filter, Finset.mem_univ, true_and, hφ_eq, Finset.mem_image]
    constructor
    · intro h r; obtain ⟨v, hv, hveq⟩ := h r; exact (φ r).injective hveq ▸ hv
    · intro h r; exact ⟨u r, h r, rfl⟩
  have hD_eq : (Qstd k \ S').card = (Q \ S).card := by
    refine Finset.card_bij (fun u _ => Φ u) ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_sdiff] at hu ⊢
      exact ⟨(hQ_iff u).mpr hu.1, fun h => hu.2 (Finset.mem_map.mpr ⟨Φ u, h, by simp⟩)⟩
    · intro u₁ _ u₂ _ h; exact Φ.injective h
    · intro v hv; rw [Finset.mem_sdiff] at hv
      refine ⟨Φ.symm v, Finset.mem_sdiff.mpr ⟨(hQ_iff _).mp (by simpa using hv.1),
        fun h => hv.2 (by rcases Finset.mem_map.mp h with ⟨w, hw, hwv⟩; exact (Φ.symm.injective hwv) ▸ hw)⟩, by simp⟩
  have hS'_card : S'.card = S.card := Finset.card_map _
  have hres := local_optimality_and_rigidity_std hl hdacc hS' (hD_eq.trans_le hD)
  rw [hS'_card] at hres
  constructor
  · intro hne
    apply hres.1
    intro hEq; apply hne
    ext v
    have := Finset.ext_iff.mp hEq (Φ.symm v)
    simp only [S', Finset.mem_map, Equiv.coe_toEmbedding] at this
    constructor
    · intro hv; simpa using (hQ_iff (Φ.symm v)).mpr (this.mp ⟨v, hv, rfl⟩)
    · intro hv
      obtain ⟨w, hw, hwv⟩ := this.mpr ((hQ_iff (Φ.symm v)).mp (by simpa using hv))
      exact (Φ.symm.injective hwv) ▸ hw
  · intro hnsub
    apply hres.2
    intro hsub; apply hnsub
    intro v hv
    have hv' : Φ.symm v ∈ Qstd k := hsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    simpa using (hQ_iff (Φ.symm v)).mpr hv'

/-! ### Theorem 3(2): Universal 54-Deletion Sharpness Witness for All `k ≥ 1` and Exact Radius at `k = 1` -/

/-- Alternate maximum plane `B' = B_{5,7,0}` intersecting `P = B_{2,4,0}` in 27 points. -/
def Balt : Finset V3 := plane 5 7 0

private lemma P3_inter_Balt_card : (P3 ∩ Balt).card = 27 := by
  have hbij : (P3 ∩ Balt).card =
      ((Finset.univ : Finset (ZMod 9 × ZMod 9)).filter fun p => (3 : ZMod 9) * p.1 + 3 * p.2 = 0).card := by
    refine Finset.card_bij (fun v _ => (v 1, v 2)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_inter, P3, Balt, mem_plane, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h3 : (5 : ZMod 9) - 2 = 3 := by decide
      have h3' : (7 : ZMod 9) - 4 = 3 := by decide
      calc 3 * v 1 + 3 * v 2 = (5 - 2) * v 1 + (7 - 4) * v 2 := by rw [h3, h3']
        _ = (v 0 + 5 * v 1 + 7 * v 2) - (v 0 + 2 * v 1 + 4 * v 2) := by ring
        _ = 0 - 0 := by rw [hv.2, hv.1]
        _ = 0 := by ring
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [Finset.mem_inter, P3, mem_plane] at hv₁ hv₂
      have h1 : v₁ 1 = v₂ 1 := congrArg Prod.fst h
      have h2 : v₁ 2 = v₂ 2 := congrArg Prod.snd h
      funext i; fin_cases i
      · change v₁ 0 = v₂ 0; linear_combination hv₁.1 - hv₂.1 - 2 * h1 - 4 * h2
      · exact h1
      · exact h2
    · rintro ⟨y, z⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨mkV3 (-(2 * y + 4 * z)) y z, ?_, rfl⟩
      simp only [Finset.mem_inter, P3, Balt, mem_plane, mkV3_0, mkV3_1, mkV3_2]
      refine ⟨by ring, ?_⟩
      have h3 : (5 : ZMod 9) - 2 = 3 := by decide
      have h3' : (7 : ZMod 9) - 4 = 3 := by decide
      calc -(2 * y + 4 * z) + 5 * y + 7 * z = (5 - 2) * y + (7 - 4) * z := by ring
        _ = 3 * y + 3 * z := by rw [h3, h3']
        _ = 0 := hp
  rw [hbij]; decide

/-- Theorem 3(2a): For every `k ≥ 1`, there exists an independent set `S ≠ Qstd k` in `C_9^{⊠ 3k}`
    with `|S| = 81^k` and `|Qstd k \ S| = 54`. -/
theorem sharpness_witness_54 {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset (Vk k),
      IsIndepSet (Gk k) S ∧ S ≠ Qstd k ∧ S.card = 81 ^ k ∧ (Qstd k \ S).card = 54 := by
  let i0 : Fin k := ⟨0, hk⟩
  let p0 : Vk k := fun _ => mkV3 0 0 0
  have hp0_Q : p0 ∈ Qstd k := by
    rw [mem_Qstd]; intro _; rw [mem_P3, syn3]; decide
  -- Replace the single line `combLine i0 p0` from `P3` to `Balt`
  let L_P : Finset (Vk k) := (P3 \ Balt).image fun x => Function.update p0 i0 x
  let L_B : Finset (Vk k) := (Balt \ P3).image fun x => Function.update p0 i0 x
  let S : Finset (Vk k) := (Qstd k \ L_P) ∪ L_B
  have hupd_inj : Function.Injective (fun x : V3 => Function.update p0 i0 x) :=
    fun x₁ x₂ h => by simpa using congrFun h i0
  have hLP_sub : L_P ⊆ Qstd k := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rw [mem_Qstd]; intro r
    by_cases hri : r = i0
    · subst hri; simp [(Finset.mem_sdiff.mp hx).1]
    · rw [Function.update_of_ne hri]; exact mem_Qstd.mp hp0_Q r
  have hLB_disj : Disjoint L_B (Qstd k) := by
    refine Finset.disjoint_left.mpr fun v hv hvQ => ?_
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    have := mem_Qstd.mp hvQ i0
    simp only [Function.update_self] at this
    exact (Finset.mem_sdiff.mp hx).2 this
  have hLP_card : L_P.card = 54 := by
    rw [Finset.card_image_of_injective _ hupd_inj, Finset.card_sdiff, Finset.inter_comm,
      P3_inter_Balt_card, P3, plane_card]
  have hLB_card : L_B.card = 54 := by
    rw [Finset.card_image_of_injective _ hupd_inj, Finset.card_sdiff,
      P3_inter_Balt_card, Balt, plane_card]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · -- Independence of `S`
    have hBalt_ind : IsIndepSet G3 Balt := plane_isIndepSet (by unfold isPlaneSlope; decide)
    have hP_ind : IsIndepSet G3 P3 := plane_isIndepSet (by unfold isPlaneSlope; decide)
    intro u hu v hv ⟨hne, hconf⟩
    simp only [S, Finset.mem_union, Finset.mem_sdiff] at hu hv
    rcases hu with ⟨huQ, huLP⟩ | huLB <;> rcases hv with ⟨hvQ, hvLP⟩ | hvLB
    · exact Qstd_isIndepSet k u huQ v hvQ ⟨hne, hconf⟩
    · rcases Finset.mem_image.mp hvLB with ⟨y, hy, rfl⟩
      -- If `u r = p0 r` for all `r ≠ i0`, then `u = update p0 i0 (u i0)` with `u i0 ∈ P3 ∩ Balt`
      by_cases hall : ∀ r : Fin k, r ≠ i0 → u r = p0 r
      · have hu_in_Balt : u i0 ∈ Balt := by
          by_contra hnotB
          apply huLP
          refine Finset.mem_image.mpr ⟨u i0, Finset.mem_sdiff.mpr ⟨mem_Qstd.mp huQ i0, hnotB⟩, ?_⟩
          funext r; by_cases hri : r = i0; subst hri; simp; rw [Function.update_of_ne hri, hall r hri]
        have hyB : y ∈ Balt := (Finset.mem_sdiff.mp hy).1
        rcases hconf i0 with heq | hadj
        · simp only [Function.update_self] at heq
          exact (Finset.mem_sdiff.mp hy).2 (heq ▸ mem_Qstd.mp huQ i0)
        · simp only [Function.update_self] at hadj
          exact hBalt_ind (u i0) hu_in_Balt y hyB hadj
      · push_neg at hall
        obtain ⟨r, hri, hur⟩ := hall
        have hr_conf := hconf r
        rw [Function.update_of_ne hri] at hr_conf
        rcases hr_conf with heq | hadj
        · exact hur heq
        · exact hP_ind (u r) (mem_Qstd.mp huQ r) (p0 r) (mem_Qstd.mp hp0_Q r) hadj
    · rcases Finset.mem_image.mp huLB with ⟨x, hx, rfl⟩
      by_cases hall : ∀ r : Fin k, r ≠ i0 → v r = p0 r
      · have hv_in_Balt : v i0 ∈ Balt := by
          by_contra hnotB
          apply hvLP
          refine Finset.mem_image.mpr ⟨v i0, Finset.mem_sdiff.mpr ⟨mem_Qstd.mp hvQ i0, hnotB⟩, ?_⟩
          funext r; by_cases hri : r = i0; subst hri; simp; rw [Function.update_of_ne hri, hall r hri]
        have hxB : x ∈ Balt := (Finset.mem_sdiff.mp hx).1
        rcases hconf i0 with heq | hadj
        · simp only [Function.update_self] at heq
          exact (Finset.mem_sdiff.mp hx).2 (heq.symm ▸ mem_Qstd.mp hvQ i0)
        · simp only [Function.update_self] at hadj
          exact hBalt_ind x hxB (v i0) hv_in_Balt hadj
      · push_neg at hall
        obtain ⟨r, hri, hvr⟩ := hall
        have hr_conf := hconf r
        rw [Function.update_of_ne hri] at hr_conf
        rcases hr_conf with heq | hadj
        · exact hvr heq.symm
        · exact hP_ind (p0 r) (mem_Qstd.mp hp0_Q r) (v r) (mem_Qstd.mp hvQ r) hadj
    · rcases Finset.mem_image.mp huLB with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hvLB with ⟨y, hy, rfl⟩
      rcases hconf i0 with heq | hadj
      · simp only [Function.update_self] at heq; subst heq; exact hne rfl
      · simp only [Function.update_self] at hadj
        exact hBalt_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hadj
  · -- `S ≠ Qstd k`
    intro hEq
    have hdisj : L_B ∩ Qstd k = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hLB_disj
    have hLB_sub : L_B ⊆ Qstd k := hEq ▸ Finset.subset_union_right
    have : L_B = ∅ := by rw [← Finset.inter_eq_left.mpr hLB_sub, hdisj]
    rw [this, Finset.card_empty] at hLB_card; omega
  · -- `S.card = 81^k`
    have hdisj : Disjoint (Qstd k \ L_P) L_B := Disjoint.mono_left Finset.sdiff_subset hLB_disj.symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hLP_sub, Qstd_card, hLP_card, hLB_card]
    have h81 : 54 ≤ 81 ^ k := by
      calc 54 ≤ 81 ^ 1 := by norm_num
        _ ≤ 81 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  · -- `(Qstd k \ S).card = 54`
    have hEq : Qstd k \ S = L_P := by
      ext v
      simp only [S, Finset.mem_sdiff, Finset.mem_union]
      have hdisj : v ∈ L_B → v ∉ Qstd k := fun h1 => Finset.disjoint_left.mp hLB_disj h1
      constructor
      · rintro ⟨hvQ, hnot⟩
        by_contra hnotLP; exact hnot (Or.inl ⟨hvQ, hnotLP⟩)
      · intro hvLP
        exact ⟨hLP_sub hvLP, by rintro (⟨_, h⟩ | hvLB); exact h hvLP; exact hdisj hvLB (hLP_sub hvLP)⟩
    rw [hEq, hLP_card]

/-- Theorem 3(2b): At `k = 1`, the exact local optimality radius is `53`:
    every independent set `S ≠ B` in `C_9^{⊠ 3}` with `|B \ S| ≤ 53` satisfies `|S| < 81`. -/
theorem exact_radius_k1 (hl : LeafOutsiderBounds) {B S : Finset V3}
    (hB : B ∈ allPlanes) (hS : IsIndepSet G3 S) (hne : S ≠ B) (hD : (B \ S).card ≤ 53) :
    S.card < 81 := by
  have hle81 : S.card ≤ 81 := (card_le_indepNumber hS).trans indepNumber_c9_pow3_le_81
  by_contra hge
  have h81 : S.card = 81 := by omega
  have hS_plane : S ∈ allPlanes := hl.size81 S hS h81
  have hinter_le := plane_inter_card_le hB hS_plane hne.symm
  obtain ⟨a, b, t, _, rfl⟩ := mem_allPlanes_iff.mp hB
  have hsp := Finset.card_inter_add_card_sdiff (plane a b t) S
  rw [plane_card] at hsp
  omega

end InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidity
