import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Cap

/-!
# Proposition 2 (large-clique bound), Steps 1–3

`V` satisfies (V-hyp) and contains a positive clique `B` of size `10`.
* Step 1 (`majority`): every `v` has at most one or at least nine indices `b ∈ B` with
  `⟪v,b⟫ ≥ 1`; this splits `V` into two classes.
* Step 2 (`no_two_neg`, `cross_le_one`): inside a class the negative edges form a matching,
  and each point has at most one positive neighbour in the opposite class.
* Step 3 (`class_card_le`): each class has at most `2(n-1)` points, hence `|V| ≤ 4(n-1)`.
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Clique

variable {B : Finset E} (hB3 : ∀ v ∈ B, ⟪v, v⟫ = 3)
  (hB1 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → ⟪v, w⟫ = 1)
include hB3 hB1

theorem clique_inner_sum_self [DecidableEq E] {P : Finset E} (hP : P ⊆ B) :
    ⟪∑ b ∈ P, b, ∑ b ∈ P, b⟫ = P.card * (P.card + 2) := by
  rw [sum_inner]
  have : ∀ b ∈ P, ⟪b, ∑ b' ∈ P, b'⟫ = P.card + 2 := by
    intro b hb
    rw [inner_sum]
    have h : ∀ b' ∈ P, ⟪b, b'⟫ = 1 + (if b' = b then 2 else 0) := by
      intro b' hb'
      by_cases hbb : b' = b
      · subst hbb; rw [hB3 _ (hP hb)]; simp <;> norm_num
      · rw [hB1 _ (hP hb) _ (hP hb') (Ne.symm hbb)]; simp [hbb]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq' P b]
    simp [hb]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

theorem clique_inner_sum_disj {P N : Finset E} (hP : P ⊆ B) (hN : N ⊆ B)
    (hPN : Disjoint P N) : ⟪∑ b ∈ P, b, ∑ b ∈ N, b⟫ = P.card * N.card := by
  rw [sum_inner]
  have : ∀ b ∈ P, ⟪b, ∑ b' ∈ N, b'⟫ = N.card := by
    intro b hb
    rw [inner_sum]
    have : ∀ b' ∈ N, ⟪b, b'⟫ = 1 := by
      intro b' hb'
      exact hB1 _ (hP hb) _ (hN hb') (fun h => Finset.disjoint_left.1 hPN hb (h ▸ hb'))
    rw [Finset.sum_congr rfl this]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

/-- Step 1: the majority-sign dichotomy. -/
theorem majority [DecidableEq E] (hBc : B.card = 10) {v : E} (hv : ⟪v, v⟫ = 3)
    (hq : ∀ b ∈ B, 1 ≤ ⟪v, b⟫ ∨ ⟪v, b⟫ ≤ -1) :
    (B.filter (fun b => 1 ≤ ⟪v, b⟫)).card ≤ 1 ∨ 9 ≤ (B.filter (fun b => 1 ≤ ⟪v, b⟫)).card := by
  set P := B.filter (fun b => 1 ≤ ⟪v, b⟫) with hP
  set N := B.filter (fun b => ¬ 1 ≤ ⟪v, b⟫) with hN
  have hPN : P.card + N.card = 10 := by
    rw [← hBc]; exact Finset.card_filter_add_card_filter_not _
  have hPB : P ⊆ B := Finset.filter_subset _ _
  have hNB : N ⊆ B := Finset.filter_subset _ _
  have hdisj : Disjoint P N := Finset.disjoint_filter_filter_not B B (fun b => 1 ≤ ⟪v, b⟫)
  have hvP : (P.card : ℝ) ≤ ⟪v, ∑ b ∈ P, b⟫ := by
    rw [inner_sum]
    have h1 : ∀ b ∈ P, (1 : ℝ) ≤ ⟪v, b⟫ := fun b hb => (Finset.mem_filter.1 hb).2
    have := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  have hvN : ⟪v, ∑ b ∈ N, b⟫ ≤ -(N.card : ℝ) := by
    rw [inner_sum]
    have : ∀ b ∈ N, ⟪v, b⟫ ≤ -1 := by
      intro b hb
      obtain ⟨hbB, hb1⟩ := Finset.mem_filter.1 hb
      rcases hq b hbB with h | h
      · exact absurd h hb1
      · exact h
    have := Finset.sum_le_sum this
    rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at this
    exact this
  have hp0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hvw : 2 * ((P.card : ℝ) * N.card) ≤
      ⟪v, (N.card : ℝ) • (∑ b ∈ P, b) - (P.card : ℝ) • (∑ b ∈ N, b)⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  have hww : ⟪(N.card : ℝ) • (∑ b ∈ P, b) - (P.card : ℝ) • (∑ b ∈ N, b),
      (N.card : ℝ) • (∑ b ∈ P, b) - (P.card : ℝ) • (∑ b ∈ N, b)⟫ =
      2 * ((P.card : ℝ) * N.card) * (P.card + N.card) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [clique_inner_sum_self hB3 hB1 hPB, clique_inner_sum_self hB3 hB1 hNB,
      clique_inner_sum_disj hB3 hB1 hPB hNB hdisj,
      real_inner_comm, clique_inner_sum_disj hB3 hB1 hPB hNB hdisj]
    ring
  have hpq : (P.card : ℝ) + N.card = 10 := by exact_mod_cast hPN
  have hcs := real_inner_mul_inner_self_le v
    ((N.card : ℝ) • (∑ b ∈ P, b) - (P.card : ℝ) • (∑ b ∈ N, b))
  rw [hv, hww, hpq] at hcs
  have key : ∀ X Y : ℝ, 0 ≤ X → 2 * X ≤ Y → Y * Y ≤ 3 * (2 * X * 10) → X ≤ 15 := by
    intro X Y h0 h1 h2
    have : 4 * X * X ≤ Y * Y := by nlinarith
    nlinarith
  have hX := key _ _ (mul_nonneg hp0 hq0) hvw hcs
  have hXn : P.card * N.card ≤ 15 := by exact_mod_cast hX
  generalize hk : P.card = k at hXn hPN ⊢
  have hk10 : k ≤ 10 := by omega
  interval_cases k <;> omega

/-- Cauchy–Schwarz contradiction used in Step 2. -/
theorem cs_contra [DecidableEq E] {I : Finset E} (hI : I ⊆ B) (hI7 : 7 ≤ I.card) {u : E}
    (hu : ⟪u, u⟫ ≤ 12) {σ : ℝ} (hσ : σ * σ = 1) (hub : ∀ b ∈ I, 4 ≤ σ * ⟪u, b⟫) : False := by
  have hsum : 4 * (I.card : ℝ) ≤ σ * ⟪u, ∑ b ∈ I, b⟫ := by
    rw [inner_sum, Finset.mul_sum]
    have := Finset.sum_le_sum hub
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hss := clique_inner_sum_self hB3 hB1 hI
  have hcs := real_inner_mul_inner_self_le u (∑ b ∈ I, b)
  rw [hss] at hcs
  have hsq : (σ * ⟪u, ∑ b ∈ I, b⟫) ^ 2 = ⟪u, ∑ b ∈ I, b⟫ * ⟪u, ∑ b ∈ I, b⟫ := by
    rw [mul_pow, sq σ, hσ, one_mul, sq]
  have hc0 : (7 : ℝ) ≤ I.card := by exact_mod_cast hI7
  have h1 : (4 * (I.card : ℝ)) ^ 2 ≤ (σ * ⟪u, ∑ b ∈ I, b⟫) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hsum
  have hnn : 0 ≤ (I.card : ℝ) * (I.card + 2) := by positivity
  have h2 : ⟪u, u⟫ * ((I.card : ℝ) * (I.card + 2)) ≤ 12 * ((I.card : ℝ) * (I.card + 2)) :=
    mul_le_mul_of_nonneg_right hu hnn
  nlinarith [mul_self_nonneg ((I.card : ℝ) - 7)]

end Clique

/-- The two majority classes. -/
noncomputable def cls [DecidableEq E] (V B : Finset E) (σ : ℝ) : Finset E :=
  V.filter (fun v => 9 ≤ (B.filter (fun b => 1 ≤ σ * ⟪v, b⟫)).card)

section Classes

variable [DecidableEq E] {V B : Finset E} (hV : IsLocalCode V) (hBV : B ⊆ V)
  (hB1 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → ⟪v, w⟫ = 1) (hBc : B.card = 10)
include hV hBV hB1 hBc

theorem mem_cls_or (v : E) (hv : v ∈ V) : v ∈ cls V B 1 ∨ v ∈ cls V B (-1) := by
  have hB3 : ∀ v ∈ B, ⟪v, v⟫ = 3 := fun v hv => hV.norm3 (hBV hv)
  have hq : ∀ b ∈ B, 1 ≤ ⟪v, b⟫ ∨ ⟪v, b⟫ ≤ -1 := by
    intro b hb
    by_cases hvb : v = b
    · left; rw [hvb, hB3 b hb]; norm_num
    rcases hV.cases hv (hBV hb) hvb with h | h
    · right; exact h
    · left; rw [h]
  rcases majority hB3 hB1 hBc (hV.norm3 hv) hq with h | h
  · right
    refine Finset.mem_filter.2 ⟨hv, ?_⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := B)
      (fun b => 1 ≤ ⟪v, b⟫)
    have hsub : B.filter (fun b => ¬ 1 ≤ ⟪v, b⟫) ⊆ B.filter (fun b => 1 ≤ -1 * ⟪v, b⟫) := by
      intro b hb
      obtain ⟨hbB, hb1⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨hbB, ?_⟩
      rcases hq b hbB with h' | h'
      · exact absurd h' hb1
      · linarith
    have := Finset.card_le_card hsub
    omega
  · left
    refine Finset.mem_filter.2 ⟨hv, ?_⟩
    simpa using h

theorem cls_disjoint : Disjoint (cls V B 1) (cls V B (-1)) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  have c1 := (Finset.mem_filter.1 h1).2
  have c2 := (Finset.mem_filter.1 h2).2
  have hd : Disjoint (B.filter (fun b => 1 ≤ (1 : ℝ) * ⟪v, b⟫))
      (B.filter (fun b => 1 ≤ (-1 : ℝ) * ⟪v, b⟫)) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    have := (Finset.mem_filter.1 hb).2
    have := (Finset.mem_filter.1 hb').2
    linarith
  have := Finset.card_union_of_disjoint hd
  have hsub : B.filter (fun b => 1 ≤ (1 : ℝ) * ⟪v, b⟫) ∪
      B.filter (fun b => 1 ≤ (-1 : ℝ) * ⟪v, b⟫) ⊆ B :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  omega

/-- Three subsets of `B` of size `≥ 9` meet in at least `7` points. -/
theorem inter3_card {X Y Z : Finset E} (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B)
    (hX9 : 9 ≤ X.card) (hY9 : 9 ≤ Y.card) (hZ9 : 9 ≤ Z.card) : 7 ≤ (X ∩ Y ∩ Z).card := by
  have h1 := Finset.card_inter_add_card_union X Y
  have h2 := Finset.card_inter_add_card_union (X ∩ Y) Z
  have h3 := Finset.card_le_card (Finset.union_subset hX hY)
  have h4 := Finset.card_le_card (Finset.union_subset (show X ∩ Y ⊆ B from fun x hx => hX (Finset.mem_inter.1 hx).1) hZ)
  omega

/-- Step 2(a): inside a class, a point has at most one negative neighbour. -/
theorem no_two_neg {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v w z : E} (hv : v ∈ cls V B σ)
    (hw : w ∈ cls V B σ) (hz : z ∈ cls V B σ) (hwz : w ≠ z) (hvw : ⟪v, w⟫ ≤ -1)
    (hvz : ⟪v, z⟫ ≤ -1) : False := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hB3 : ∀ v ∈ B, ⟪v, v⟫ = 3 := fun v hv => hV.norm3 (hBV hv)
  obtain ⟨hvV, hv9⟩ := Finset.mem_filter.1 hv
  obtain ⟨hwV, hw9⟩ := Finset.mem_filter.1 hw
  obtain ⟨hzV, hz9⟩ := Finset.mem_filter.1 hz
  have hI := inter3_card hV hBV hB1 hBc (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hv9 hw9 hz9
  set u : E := (2 : ℝ) • v + w + z with hu
  have huu : ⟪u, u⟫ ≤ 12 := by
    have : ⟪u, u⟫ = 4 * ⟪v, v⟫ + ⟪w, w⟫ + ⟪z, z⟫ + 4 * ⟪v, w⟫ + 4 * ⟪v, z⟫ + 2 * ⟪w, z⟫ := by
      simp only [hu, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm v w, real_inner_comm v z, real_inner_comm w z]; ring
    rw [this, hV.norm3 hvV, hV.norm3 hwV, hV.norm3 hzV]
    have := hV.le_one hwV hzV hwz
    linarith
  refine cs_contra hB3 hB1 (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans
    (Finset.filter_subset _ _))) hI huu hσ2 (fun b hb => ?_)
  simp only [Finset.mem_inter, Finset.mem_filter] at hb
  rw [hu, inner_add_left, inner_add_left, real_inner_smul_left]
  nlinarith [hb.1.1.2, hb.1.2.2, hb.2.2]

/-- Step 2(b): a point has at most one positive neighbour in the opposite class. -/
theorem cross_le_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v w z : E} (hv : v ∈ cls V B σ)
    (hw : w ∈ cls V B (-σ)) (hz : z ∈ cls V B (-σ)) (hwz : w ≠ z) (hvw : ⟪v, w⟫ = 1)
    (hvz : ⟪v, z⟫ = 1) : False := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hB3 : ∀ v ∈ B, ⟪v, v⟫ = 3 := fun v hv => hV.norm3 (hBV hv)
  obtain ⟨hvV, hv9⟩ := Finset.mem_filter.1 hv
  obtain ⟨hwV, hw9⟩ := Finset.mem_filter.1 hw
  obtain ⟨hzV, hz9⟩ := Finset.mem_filter.1 hz
  have hI := inter3_card hV hBV hB1 hBc (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hv9 hw9 hz9
  set u : E := (2 : ℝ) • v - w - z with hu
  have huu : ⟪u, u⟫ ≤ 12 := by
    have : ⟪u, u⟫ = 4 * ⟪v, v⟫ + ⟪w, w⟫ + ⟪z, z⟫ - 4 * ⟪v, w⟫ - 4 * ⟪v, z⟫ + 2 * ⟪w, z⟫ := by
      simp only [hu, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm v w, real_inner_comm v z, real_inner_comm w z]
      ring
    rw [this, hV.norm3 hvV, hV.norm3 hwV, hV.norm3 hzV, hvw, hvz]
    have := hV.le_one hwV hzV hwz
    linarith
  refine cs_contra hB3 hB1 (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans
    (Finset.filter_subset _ _))) hI huu hσ2 (fun b hb => ?_)
  simp only [Finset.mem_inter, Finset.mem_filter] at hb
  rw [hu, inner_sub_left, inner_sub_left, real_inner_smul_left]
  nlinarith [hb.1.1.2, hb.1.2.2, hb.2.2]

end Classes

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
