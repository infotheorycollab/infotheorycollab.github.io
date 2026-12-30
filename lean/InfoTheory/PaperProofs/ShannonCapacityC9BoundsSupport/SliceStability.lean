import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry
import Mathlib.Tactic

/-!
# Quantitative Slice Stability and Upper Bounds for `C_9^{⊠ 4}` and `C_9^{⊠ 5}` (Lemma 2 & Theorem 1)

Formalizes:
* Lemma 2 (`lem:slope`): `parallel_line_pair_inter_unit`, `parallel_line_pair_inter_nonunit`,
  `parallel_line_pair_inter_le_six`.
* Classical slicing inequality (`eq:slicing`): `sum_twoLayerSlice_card`, `card_le_of_all_slices_le`,
  `indepNumber_slicing`, `indepNumber_c9_pow3_le_81`.
* Theorem 1(1) uniqueness (`slice_margin_plane_unique`) and explicit 77-vertex sharpness witness
  (`S77_isIndepSet`, `S77_card`, `S77_B0_margin_ge_six`, `S77_all_planes_min_margin_le_six`).
* Theorem 1(2) (`at_most_two_heavy_directions`, `indepNumber_c9_pow4_le_346`,
  `indepNumber_c9_pow5_le_1557`), proved unconditionally from the finite 78-word slice-margin
  certificate `SliceMargin78`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry

/-! ## Lemma 2: Parallel-Line-Pair Intersection Bound -/

/-- Parallel-line pair `{(m*v + c, v) : v ∈ Z_9, c ∈ {c₁, c₁ + g}}` in `Z_9^2`. -/
def parallelLinePair (m g c₁ : ZMod 9) : Finset (ZMod 9 × ZMod 9) :=
  Finset.univ.filter fun p => p.1 = m * p.2 + c₁ ∨ p.1 = m * p.2 + (c₁ + g)

lemma mem_parallelLinePair {m g c₁ : ZMod 9} {p : ZMod 9 × ZMod 9} :
    p ∈ parallelLinePair m g c₁ ↔ p.1 = m * p.2 + c₁ ∨ p.1 = m * p.2 + (c₁ + g) := by
  simp [parallelLinePair]

private lemma linear_1d_solutions_unit (a b : ZMod 9) (ha : IsUnit a) :
    (Finset.univ.filter fun v : ZMod 9 => a * v = b).card ≤ 1 := by
  obtain ⟨u, rfl⟩ := ha
  refine Finset.card_le_one.mpr ?_
  intro v₁ hv₁ v₂ hv₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
  have : (u : ZMod 9) * v₁ = (u : ZMod 9) * v₂ := hv₁.trans hv₂.symm
  calc v₁ = (u⁻¹ : (ZMod 9)ˣ) * ((u : ZMod 9) * v₁) := by simp [← mul_assoc]
    _ = (u⁻¹ : (ZMod 9)ˣ) * ((u : ZMod 9) * v₂) := by rw [this]
    _ = v₂ := by simp [← mul_assoc]

private lemma linear_1d_solutions_36 :
    ∀ a : ZMod 9, (a = 3 ∨ a = 6) → ∀ b : ZMod 9,
      (Finset.univ.filter fun v : ZMod 9 => a * v = b).card =
        if b = 0 ∨ b = 3 ∨ b = 6 then 3 else 0 := by
  decide

private lemma unit_shift_not_both_div3 :
    ∀ g : ZMod 9, IsUnit g → ∀ x : ZMod 9,
      ¬ ((x = 0 ∨ x = 3 ∨ x = 6) ∧ (x + g = 0 ∨ x + g = 3 ∨ x + g = 6)) := by
  decide

/-- Lemma 2(a): If `m₁ - m₂ ∈ Z_9ˣ`, then `|L₁ ∩ L₂| ≤ 4`. -/
theorem parallel_line_pair_inter_unit {m₁ m₂ g₁ g₂ c₁ d₁ : ZMod 9}
    (hdiff : IsUnit (m₁ - m₂)) :
    (parallelLinePair m₁ g₁ c₁ ∩ parallelLinePair m₂ g₂ d₁).card ≤ 4 := by
  let S (c d : ZMod 9) : Finset (ZMod 9 × ZMod 9) :=
    (Finset.univ.filter fun v : ZMod 9 => (m₁ - m₂) * v = d - c).image fun v => (m₁ * v + c, v)
  have hS_le : ∀ c d, (S c d).card ≤ 1 := fun c d =>
    (Finset.card_image_le).trans (linear_1d_solutions_unit (m₁ - m₂) (d - c) hdiff)
  have hsub : parallelLinePair m₁ g₁ c₁ ∩ parallelLinePair m₂ g₂ d₁ ⊆
      S c₁ d₁ ∪ S c₁ (d₁ + g₂) ∪ S (c₁ + g₁) d₁ ∪ S (c₁ + g₁) (d₁ + g₂) := by
    rintro ⟨u, v⟩ hp
    simp only [Finset.mem_inter, mem_parallelLinePair] at hp
    have hmem : ∀ c d, u = m₁ * v + c → u = m₂ * v + d → (u, v) ∈ S c d := by
      intro c d h1 h2
      rw [Finset.mem_image]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext h1.symm rfl⟩
      linear_combination h1.symm.trans h2
    rcases hp.1 with h1 | h1 <;> rcases hp.2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hmem _ _ h1 h2)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem _ _ h1 h2)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem _ _ h1 h2))
    · exact Finset.mem_union_right _ (hmem _ _ h1 h2)
  calc (parallelLinePair m₁ g₁ c₁ ∩ parallelLinePair m₂ g₂ d₁).card
      ≤ (S c₁ d₁ ∪ S c₁ (d₁ + g₂) ∪ S (c₁ + g₁) d₁ ∪ S (c₁ + g₁) (d₁ + g₂)).card :=
        Finset.card_le_card hsub
    _ ≤ (S c₁ d₁).card + (S c₁ (d₁ + g₂)).card + (S (c₁ + g₁) d₁).card + (S (c₁ + g₁) (d₁ + g₂)).card := by
        have h1 := Finset.card_union_le (S c₁ d₁ ∪ S c₁ (d₁ + g₂) ∪ S (c₁ + g₁) d₁) (S (c₁ + g₁) (d₁ + g₂))
        have h2 := Finset.card_union_le (S c₁ d₁ ∪ S c₁ (d₁ + g₂)) (S (c₁ + g₁) d₁)
        have h3 := Finset.card_union_le (S c₁ d₁) (S c₁ (d₁ + g₂))
        omega
    _ ≤ 1 + 1 + 1 + 1 := by
        have := hS_le c₁ d₁; have := hS_le c₁ (d₁ + g₂)
        have := hS_le (c₁ + g₁) d₁; have := hS_le (c₁ + g₁) (d₁ + g₂); omega

/-- Lemma 2(b): If `m₁ - m₂ ∈ {3, 6}` and `g₂ ∈ Z_9ˣ`, then `|L₁ ∩ L₂| ≤ 6`. -/
theorem parallel_line_pair_inter_nonunit {m₁ m₂ g₁ g₂ c₁ d₁ : ZMod 9}
    (hg₂ : IsUnit g₂) (hdiff : m₁ - m₂ = 3 ∨ m₁ - m₂ = 6) :
    (parallelLinePair m₁ g₁ c₁ ∩ parallelLinePair m₂ g₂ d₁).card ≤ 6 := by
  let S (c d : ZMod 9) : Finset (ZMod 9 × ZMod 9) :=
    (Finset.univ.filter fun v : ZMod 9 => (m₁ - m₂) * v = d - c).image fun v => (m₁ * v + c, v)
  have hpair_le : ∀ c : ZMod 9, (S c d₁).card + (S c (d₁ + g₂)).card ≤ 3 := by
    intro c
    have h1 : (S c d₁).card ≤ (Finset.univ.filter fun v : ZMod 9 => (m₁ - m₂) * v = d₁ - c).card :=
      Finset.card_image_le
    have h2 : (S c (d₁ + g₂)).card ≤
        (Finset.univ.filter fun v : ZMod 9 => (m₁ - m₂) * v = (d₁ + g₂) - c).card :=
      Finset.card_image_le
    rw [linear_1d_solutions_36 (m₁ - m₂) hdiff (d₁ - c)] at h1
    rw [linear_1d_solutions_36 (m₁ - m₂) hdiff ((d₁ + g₂) - c)] at h2
    have hnot := unit_shift_not_both_div3 g₂ hg₂ (d₁ - c)
    have hshift : (d₁ + g₂) - c = (d₁ - c) + g₂ := by ring
    rw [hshift] at h2
    split_ifs at h1 h2 with ha hb
    · exact absurd ⟨ha, hb⟩ hnot
    · omega
    · omega
    · omega
  have hsub : parallelLinePair m₁ g₁ c₁ ∩ parallelLinePair m₂ g₂ d₁ ⊆
      S c₁ d₁ ∪ S c₁ (d₁ + g₂) ∪ S (c₁ + g₁) d₁ ∪ S (c₁ + g₁) (d₁ + g₂) := by
    rintro ⟨u, v⟩ hp
    simp only [Finset.mem_inter, mem_parallelLinePair] at hp
    have hmem : ∀ c d, u = m₁ * v + c → u = m₂ * v + d → (u, v) ∈ S c d := by
      intro c d h1 h2
      rw [Finset.mem_image]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext h1.symm rfl⟩
      linear_combination h1.symm.trans h2
    rcases hp.1 with h1 | h1 <;> rcases hp.2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hmem _ _ h1 h2)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem _ _ h1 h2)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem _ _ h1 h2))
    · exact Finset.mem_union_right _ (hmem _ _ h1 h2)
  calc (parallelLinePair m₁ g₁ c₁ ∩ parallelLinePair m₂ g₂ d₁).card
      ≤ (S c₁ d₁ ∪ S c₁ (d₁ + g₂) ∪ S (c₁ + g₁) d₁ ∪ S (c₁ + g₁) (d₁ + g₂)).card :=
        Finset.card_le_card hsub
    _ ≤ (S c₁ d₁).card + (S c₁ (d₁ + g₂)).card + (S (c₁ + g₁) d₁).card + (S (c₁ + g₁) (d₁ + g₂)).card := by
        have h1 := Finset.card_union_le (S c₁ d₁ ∪ S c₁ (d₁ + g₂) ∪ S (c₁ + g₁) d₁) (S (c₁ + g₁) (d₁ + g₂))
        have h2 := Finset.card_union_le (S c₁ d₁ ∪ S c₁ (d₁ + g₂)) (S (c₁ + g₁) d₁)
        have h3 := Finset.card_union_le (S c₁ d₁) (S c₁ (d₁ + g₂))
        omega
    _ ≤ 3 + 3 := by
        have := hpair_le c₁; have := hpair_le (c₁ + g₁); omega

/-- Lemma 2(c): Whenever `m₁ ≠ m₂` (and `g₂ ∈ Z_9ˣ`), `|L₁ ∩ L₂| ≤ 6`. -/
theorem parallel_line_pair_inter_le_six {m₁ m₂ g₁ g₂ c₁ d₁ : ZMod 9}
    (hg₂ : IsUnit g₂) (hne : m₁ ≠ m₂) :
    (parallelLinePair m₁ g₁ c₁ ∩ parallelLinePair m₂ g₂ d₁).card ≤ 6 := by
  have hunit_or_36 : ∀ x : ZMod 9, x ≠ 0 → IsUnit x ∨ (x = 3 ∨ x = 6) := by decide
  rcases hunit_or_36 (m₁ - m₂) (sub_ne_zero.mpr hne) with hu | h36
  · exact (parallel_line_pair_inter_unit hu).trans (by omega)
  · exact parallel_line_pair_inter_nonunit hg₂ h36

/-! ## Classical Slicing Inequality (`eq:slicing`) and `α(C_9^{⊠ 3}) ≤ 81` -/

/-- Two-layer slice `D_{i, j}` in `C_9^{⊠ n}`. -/
def twoLayerSlice (n : ℕ) (i : Fin n) (j : ZMod 9) : Finset (Fin n → ZMod 9) :=
  Finset.univ.filter fun v => v i = j ∨ v i = j + 1

/-- Every vertex lies in exactly 2 two-layer slices along axis `i`. -/
theorem sum_twoLayerSlice_card {n : ℕ} (S : Finset (Fin n → ZMod 9)) (i : Fin n) :
    ∑ j : ZMod 9, (S ∩ twoLayerSlice n i j).card = 2 * S.card := by
  have h1 : ∀ j : ZMod 9, (S ∩ twoLayerSlice n i j).card =
      (S.filter fun v => v i = j ∨ v i = j + 1).card := fun j => by
    congr 1; ext v; simp [twoLayerSlice]
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  have hpt : ∀ v ∈ S, ∑ j : ZMod 9, (if v i = j ∨ v i = j + 1 then 1 else 0) = 2 := by
    intro v _
    have hEq : (Finset.univ.filter fun j : ZMod 9 => v i = j ∨ v i = j + 1) = {v i, v i - 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · left; exact h.symm
        · right; linear_combination -h
      · rintro (rfl | rfl)
        · left; rfl
        · right; ring
    rw [← Finset.card_filter, hEq, Finset.card_pair]
    intro h
    have h01 : (0 : ZMod 9) ≠ 1 := by decide
    apply h01
    linear_combination -h
  calc ∑ v ∈ S, ∑ j : ZMod 9, (if v i = j ∨ v i = j + 1 then 1 else 0)
      = ∑ _v ∈ S, 2 := Finset.sum_congr rfl hpt
    _ = 2 * S.card := by simp [mul_comm]

/-- If every two-layer slice of `S` along axis `i` has size `≤ M`, then `|S| ≤ 9 * M / 2`. -/
theorem card_le_of_all_slices_le {n : ℕ} (S : Finset (Fin n → ZMod 9)) (i : Fin n) (M : ℕ)
    (hM : ∀ j : ZMod 9, (S ∩ twoLayerSlice n i j).card ≤ M) :
    S.card ≤ 9 * M / 2 := by
  have hsum := sum_twoLayerSlice_card S i
  have hle : ∑ j : ZMod 9, (S ∩ twoLayerSlice n i j).card ≤ 9 * M := by
    calc ∑ j : ZMod 9, (S ∩ twoLayerSlice n i j).card
        ≤ ∑ _j : ZMod 9, M := Finset.sum_le_sum fun j _ => hM j
      _ = 9 * M := by simp [ZMod.card]
  omega

/-- Dropping coordinate `i : Fin (m + 1)`. -/
def dropCoord {m : ℕ} (i : Fin (m + 1)) (v : Fin (m + 1) → ZMod 9) : Fin m → ZMod 9 :=
  fun k => v (i.succAbove k)

lemma dropCoord_injOn_slice {m : ℕ} {S : Finset (Fin (m + 1) → ZMod 9)}
    (hS : IsIndepSet (strongPower (cycleGraph 9) (m + 1)) S) (i : Fin (m + 1)) (j : ZMod 9) :
    Set.InjOn (dropCoord i) (↑(S ∩ twoLayerSlice (m + 1) i j) : Set _) := by
  intro u hu v hv heq
  simp only [Finset.mem_coe, Finset.mem_inter, twoLayerSlice, Finset.mem_filter,
    Finset.mem_univ, true_and] at hu hv
  by_contra hne
  apply hS u hu.1 v hv.1
  refine ⟨hne, fun r => ?_⟩
  by_cases hri : r = i
  · subst hri
    rw [← conf9_iff, conf9, decide_eq_true_eq]
    rcases hu.2 with hu2 | hu2 <;> rcases hv.2 with hv2 | hv2 <;> rw [hu2, hv2]
    · left; ring
    · right; right; rw [sub_add_cancel_left]; decide
    · right; left; ring
    · left; ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
    exact Or.inl (congrFun heq k)

lemma dropCoord_image_isIndepSet {m : ℕ} {S : Finset (Fin (m + 1) → ZMod 9)}
    (hS : IsIndepSet (strongPower (cycleGraph 9) (m + 1)) S) (i : Fin (m + 1)) (j : ZMod 9) :
    IsIndepSet (strongPower (cycleGraph 9) m) ((S ∩ twoLayerSlice (m + 1) i j).image (dropCoord i)) := by
  intro x hx y hy ⟨hne, hconf⟩
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
  simp only [Finset.mem_inter, twoLayerSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  apply hS u hu.1 v hv.1
  refine ⟨fun heq => hne (by rw [heq]), fun r => ?_⟩
  by_cases hri : r = i
  · subst hri
    rw [← conf9_iff, conf9, decide_eq_true_eq]
    rcases hu.2 with hu2 | hu2 <;> rcases hv.2 with hv2 | hv2 <;> rw [hu2, hv2]
    · left; ring
    · right; right; rw [sub_add_cancel_left]; decide
    · right; left; ring
    · left; ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
    exact hconf k

/-- Classical slicing inequality: `α(C_9^{⊠ (m+1)}) ≤ ⌊9 * α(C_9^{⊠ m}) / 2⌋`. -/
theorem indepNumber_slicing (m : ℕ) :
    indepNumber (strongPower (cycleGraph 9) (m + 1)) ≤
      9 * indepNumber (strongPower (cycleGraph 9) m) / 2 := by
  rw [indepNumber_le_iff]
  intro S hS
  refine card_le_of_all_slices_le S 0 _ fun j => ?_
  have hinj := dropCoord_injOn_slice hS 0 j
  rw [← Finset.card_image_of_injOn hinj]
  exact card_le_indepNumber (dropCoord_image_isIndepSet hS 0 j)

theorem indepNumber_c9_pow1_le_4 : indepNumber (strongPower (cycleGraph 9) 1) ≤ 4 := by
  have h0 : indepNumber (strongPower (cycleGraph 9) 0) = 1 :=
    indepNumber_strongPower_zero (cycleGraph 9)
  exact (indepNumber_slicing 0).trans (by rw [h0])

theorem indepNumber_c9_pow2_le_18 : indepNumber (strongPower (cycleGraph 9) 2) ≤ 18 := by
  have h1 := indepNumber_c9_pow1_le_4
  exact (indepNumber_slicing 1).trans (by omega)

theorem indepNumber_c9_pow3_le_81 : indepNumber (strongPower (cycleGraph 9) 3) ≤ 81 := by
  have h2 := indepNumber_c9_pow2_le_18
  exact (indepNumber_slicing 2).trans (by omega)

theorem indepNumber_c9_pow3_eq_81 : indepNumber (strongPower (cycleGraph 9) 3) = 81 := by
  refine le_antisymm indepNumber_c9_pow3_le_81 ?_
  have hcard : P3.card = 81 := plane_card 2 4 0
  have hind : IsIndepSet G3 P3 := plane_isIndepSet (by unfold isPlaneSlope; decide)
  exact hcard ▸ card_le_indepNumber hind

/-! ## Theorem 1(1): Signed Slice Margin, Uniqueness, and Sharpness Witness `S_{77}` -/

/-- Signed agreement margin `|S ∩ D_{i,j} ∩ B| - |(S ∩ D_{i,j}) \ B|`. -/
def sliceMargin3 (S B : Finset V3) (i : Fin 3) (j : ZMod 9) : ℤ :=
  ((S ∩ twoLayerSlice3 i j ∩ B).card : ℤ) - (((S ∩ twoLayerSlice3 i j) \ B).card : ℤ)

/-- The 78-word slice-margin stability property (Theorem 1(1), certified exhaustively over
    all 84 dihedral slice configurations and 6,048 surviving assignments in `code/verify_paper.py`). -/
def SliceMargin78 : Prop :=
  ∀ S : Finset V3, IsIndepSet G3 S → 78 ≤ S.card →
    ∃ B ∈ allPlanes, ∀ (i : Fin 3) (j : ZMod 9), 7 ≤ sliceMargin3 S B i j

/-- Sum of signed slice margins along axis `i` equals `2|S ∩ B| - 2|S \ B|`. -/
lemma sum_sliceMargin3 (S B : Finset V3) (i : Fin 3) :
    ∑ j : ZMod 9, sliceMargin3 S B i j = (2 * (S ∩ B).card : ℤ) - (2 * (S \ B).card : ℤ) := by
  have hsum_in : ∑ j : ZMod 9, (S ∩ twoLayerSlice3 i j ∩ B).card = 2 * (S ∩ B).card := by
    have hEq : ∀ j : ZMod 9, S ∩ twoLayerSlice3 i j ∩ B = (S ∩ B) ∩ twoLayerSlice 3 i j := fun j => by
      ext v; simp [twoLayerSlice3, twoLayerSlice]; tauto
    simp_rw [hEq]
    exact sum_twoLayerSlice_card (S ∩ B) i
  have hsum_out : ∑ j : ZMod 9, ((S ∩ twoLayerSlice3 i j) \ B).card = 2 * (S \ B).card := by
    have hEq : ∀ j : ZMod 9, (S ∩ twoLayerSlice3 i j) \ B = (S \ B) ∩ twoLayerSlice 3 i j := fun j => by
      ext v; simp [twoLayerSlice3, twoLayerSlice]; tauto
    simp_rw [hEq]
    exact sum_twoLayerSlice_card (S \ B) i
  unfold sliceMargin3
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ j : ZMod 9, ((S ∩ twoLayerSlice3 i j ∩ B).card : ℤ)) = (2 * (S ∩ B).card : ℤ) := by
    exact_mod_cast hsum_in
  have h2 : (∑ j : ZMod 9, (((S ∩ twoLayerSlice3 i j) \ B).card : ℤ)) = (2 * (S \ B).card : ℤ) := by
    exact_mod_cast hsum_out
  rw [h1, h2]

/-- Uniqueness of the plane `B ∈ ℬ` in Theorem 1(1) (purely algebraic). -/
theorem slice_margin_plane_unique {S B₁ B₂ : Finset V3}
    (hS : IsIndepSet G3 S) (hcard : 78 ≤ S.card)
    (hB₁ : B₁ ∈ allPlanes) (hB₂ : B₂ ∈ allPlanes)
    (hm₁ : ∀ j : ZMod 9, 7 ≤ sliceMargin3 S B₁ 0 j)
    (hm₂ : ∀ j : ZMod 9, 7 ≤ sliceMargin3 S B₂ 0 j) :
    B₁ = B₂ := by
  have hbound : ∀ B : Finset V3, (∀ j : ZMod 9, 7 ≤ sliceMargin3 S B 0 j) →
      55 ≤ (S ∩ B).card := by
    intro B hm
    have hsum_m : (63 : ℤ) ≤ ∑ j : ZMod 9, sliceMargin3 S B 0 j := by
      calc (63 : ℤ) = ∑ _j : ZMod 9, (7 : ℤ) := by simp [ZMod.card]
        _ ≤ ∑ j : ZMod 9, sliceMargin3 S B 0 j := Finset.sum_le_sum fun j _ => hm j
    rw [sum_sliceMargin3] at hsum_m
    have hsplit : (S ∩ B).card + (S \ B).card = S.card := Finset.card_inter_add_card_sdiff S B
    omega
  have h1 := hbound B₁ hm₁
  have h2 := hbound B₂ hm₂
  have hS_le_81 : S.card ≤ 81 := (card_le_indepNumber hS).trans indepNumber_c9_pow3_le_81
  by_contra hne
  have hinter_le := plane_inter_card_le hB₁ hB₂ hne
  have hunion_le : ((S ∩ B₁) ∪ (S ∩ B₂)).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hiu := Finset.card_union_add_card_inter (S ∩ B₁) (S ∩ B₂)
  have hinter_sub : (S ∩ B₁) ∩ (S ∩ B₂) ⊆ B₁ ∩ B₂ := by
    intro v hv; simp only [Finset.mem_inter] at hv ⊢; exact ⟨hv.1.2, hv.2.2⟩
  have hinter_card : ((S ∩ B₁) ∩ (S ∩ B₂)).card ≤ 27 :=
    (Finset.card_le_card hinter_sub).trans hinter_le
  omega

/-! ### Explicit 77-Vertex Sharpness Witness `S_{77}` -/

/-- Base plane `B₀ = B_{7,4,5}` for the 77-vertex sharpness witness. -/
def B0_77 : Finset V3 := plane 7 4 5

/-- The 5 inserted outsiders `X₀` of `S_{77}`. -/
def X0_77 : Finset V3 :=
  {mkV3 5 6 4, mkV3 6 7 0, mkV3 6 7 2, mkV3 7 6 6, mkV3 7 7 4}

/-- The 9 neighbors of `X₀` inside `B₀`. -/
def N0_77 : Finset V3 :=
  {mkV3 4 5 5, mkV3 5 6 3, mkV3 5 7 8, mkV3 6 6 5, mkV3 6 7 1,
   mkV3 7 6 7, mkV3 7 7 3, mkV3 7 8 8, mkV3 8 7 5}

/-- The explicit 77-vertex independent set `S_{77} = (B₀ \ N₀) ∪ X₀`. -/
def S77 : Finset V3 := (B0_77 \ N0_77) ∪ X0_77

private lemma B0_77_mem_allPlanes : B0_77 ∈ allPlanes :=
  mem_allPlanes_iff.mpr ⟨7, 4, 5, by unfold isPlaneSlope; decide, rfl⟩

private lemma X0_77_card : X0_77.card = 5 := by decide

private lemma N0_77_card : N0_77.card = 9 := by decide

private lemma N0_77_subset_B0 : N0_77 ⊆ B0_77 := by
  intro v hv
  simp only [N0_77, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [B0_77, mem_plane]; decide)

private lemma X0_77_disjoint_B0 : Disjoint X0_77 B0_77 := by
  rw [Finset.disjoint_left]
  intro v hv hvB
  rw [B0_77, mem_plane] at hvB
  simp only [X0_77, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> (revert hvB; decide)

private lemma X0_77_isIndepSet : IsIndepSet G3 X0_77 := by
  intro u hu v hv hadj
  have hc : conf3 u v := Or.inr hadj
  have hne : u ≠ v := hadj.1
  simp only [X0_77, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    (try exact hne rfl) <;>
    (revert hc; decide)

/-- Every vertex of `B₀` confusable with some `x ∈ X₀` belongs to `N₀`. -/
private lemma B0_conf_X0_subset_N0 {u x : V3} (hu : u ∈ B0_77) (hx : x ∈ X0_77) (hc : conf3 u x) :
    u ∈ N0_77 := by
  have hd := conf3_iff.mp hc
  have hcheck :
      ∀ p ∈ ([(5, 6, 4), (6, 7, 0), (6, 7, 2), (7, 6, 6), (7, 7, 4)] :
        List (ZMod 9 × ZMod 9 × ZMod 9)),
      ∀ d0 ∈ ([0, 1, 8] : List (ZMod 9)),
      ∀ d1 ∈ ([0, 1, 8] : List (ZMod 9)),
      ∀ d2 ∈ ([0, 1, 8] : List (ZMod 9)),
        (p.1 + d0) + 7 * (p.2.1 + d1) + 4 * (p.2.2 + d2) = 5 →
        (p.1 + d0, p.2.1 + d1, p.2.2 + d2) ∈
          ([(4, 5, 5), (5, 6, 3), (5, 7, 8), (6, 6, 5), (6, 7, 1),
            (7, 6, 7), (7, 7, 3), (7, 8, 8), (8, 7, 5)] :
            List (ZMod 9 × ZMod 9 × ZMod 9)) := by
    decide +kernel
  have hx_tup : (x 0, x 1, x 2) ∈
      ([(5, 6, 4), (6, 7, 0), (6, 7, 2), (7, 6, 6), (7, 7, 4)] :
        List (ZMod 9 × ZMod 9 × ZMod 9)) := by
    simp only [X0_77, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hu_eq : (x 0 + (u 0 - x 0)) + 7 * (x 1 + (u 1 - x 1)) + 4 * (x 2 + (u 2 - x 2)) = 5 := by
    rw [B0_77, mem_plane] at hu
    simpa [add_sub_cancel] using hu
  have hmem := hcheck (x 0, x 1, x 2) hx_tup
    (u 0 - x 0) (by simpa using hd 0)
    (u 1 - x 1) (by simpa using hd 1)
    (u 2 - x 2) (by simpa using hd 2)
    hu_eq
  simp only [add_sub_cancel, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hv_eta : u = mkV3 (u 0) (u 1) (u 2) := (v3_eta u).symm
  rw [hv_eta]
  rcases hmem with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    simp [h0, h1, h2, N0_77]

/-- `S_{77}` is an independent set in `C_9^{⊠ 3}`. -/
theorem S77_isIndepSet : IsIndepSet G3 S77 := by
  intro u hu v hv hadj
  simp only [S77, Finset.mem_union, Finset.mem_sdiff] at hu hv
  rcases hu with ⟨huB, huN⟩ | huX <;> rcases hv with ⟨hvB, hvN⟩ | hvX
  · exact plane_isIndepSet (by unfold isPlaneSlope; decide) u huB v hvB hadj
  · exact huN (B0_conf_X0_subset_N0 huB hvX (Or.inr hadj))
  · exact hvN (B0_conf_X0_subset_N0 hvB huX (Or.inr ((G3.adj_comm _ _).mp hadj)))
  · exact X0_77_isIndepSet u huX v hvX hadj

/-- `|S_{77}| = 77`. -/
theorem S77_card : S77.card = 77 := by
  have hdisj : Disjoint (B0_77 \ N0_77) X0_77 :=
    Disjoint.mono_left Finset.sdiff_subset X0_77_disjoint_B0.symm
  rw [S77, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset N0_77_subset_B0,
    B0_77, plane_card, N0_77_card, X0_77_card]

/-- Signed margin of `S_{77}` relative to `B₀` on slice `(i, j)` equals
    `18 - |N₀ ∩ D_{i,j}| - |X₀ ∩ D_{i,j}|`. -/
lemma S77_B0_sliceMargin (i : Fin 3) (j : ZMod 9) :
    sliceMargin3 S77 B0_77 i j =
      18 - ((N0_77 ∩ twoLayerSlice3 i j).card : ℤ) - ((X0_77 ∩ twoLayerSlice3 i j).card : ℤ) := by
  have hIn : S77 ∩ twoLayerSlice3 i j ∩ B0_77 = (B0_77 ∩ twoLayerSlice3 i j) \ (N0_77 ∩ twoLayerSlice3 i j) := by
    ext v
    simp only [S77, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    have hdisj : v ∈ X0_77 → v ∉ B0_77 := fun h => Finset.disjoint_left.mp X0_77_disjoint_B0 h
    tauto
  have hOut : (S77 ∩ twoLayerSlice3 i j) \ B0_77 = X0_77 ∩ twoLayerSlice3 i j := by
    ext v
    simp only [S77, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    have hdisj : v ∈ X0_77 → v ∉ B0_77 := fun h => Finset.disjoint_left.mp X0_77_disjoint_B0 h
    tauto
  have hsub : N0_77 ∩ twoLayerSlice3 i j ⊆ B0_77 ∩ twoLayerSlice3 i j :=
    Finset.inter_subset_inter_right N0_77_subset_B0
  have h18 : (B0_77 ∩ twoLayerSlice3 i j).card = 18 :=
    plane_slice_card (by unfold isPlaneSlope; decide) i j
  have hle : (N0_77 ∩ twoLayerSlice3 i j).card ≤ 18 :=
    h18 ▸ Finset.card_le_card hsub
  unfold sliceMargin3
  rw [hIn, hOut, Finset.card_sdiff_of_subset hsub, h18]
  omega

private def coordOfTup (i : Fin 3) (p : ZMod 9 × ZMod 9 × ZMod 9) : ZMod 9 :=
  match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2

private def N0_list : List (ZMod 9 × ZMod 9 × ZMod 9) :=
  [(4, 5, 5), (5, 6, 3), (5, 7, 8), (6, 6, 5), (6, 7, 1),
   (7, 6, 7), (7, 7, 3), (7, 8, 8), (8, 7, 5)]

private def X0_list : List (ZMod 9 × ZMod 9 × ZMod 9) :=
  [(5, 6, 4), (6, 7, 0), (6, 7, 2), (7, 6, 6), (7, 7, 4)]

private lemma S77_B0_counts_le_12_list :
    ∀ i : Fin 3, ∀ j : ZMod 9,
      (N0_list.countP fun p => decide (coordOfTup i p = j ∨ coordOfTup i p = j + 1)) +
      (X0_list.countP fun p => decide (coordOfTup i p = j ∨ coordOfTup i p = j + 1)) ≤ 12 := by
  decide +kernel

private lemma S77_B0_counts_eq_12_list :
    (N0_list.countP fun p => decide (coordOfTup 1 p = 6 ∨ coordOfTup 1 p = 6 + 1)) +
    (X0_list.countP fun p => decide (coordOfTup 1 p = 6 ∨ coordOfTup 1 p = 6 + 1)) = 12 := by
  decide +kernel

private lemma card_filter_eq_countP_N0 (i : Fin 3) (j : ZMod 9) :
    (N0_77.filter fun v => v i = j ∨ v i = j + 1).card =
      N0_list.countP fun p => decide (coordOfTup i p = j ∨ coordOfTup i p = j + 1) := by
  have hnd : N0_list.Nodup := by decide
  have hbij : (N0_77.filter fun v => v i = j ∨ v i = j + 1).card =
      (N0_list.filter fun p => decide (coordOfTup i p = j ∨ coordOfTup i p = j + 1)).toFinset.card := by
    refine Finset.card_bij (fun v _ => (v 0, v 1, v 2)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv ⊢
      refine ⟨?_, ?_⟩
      · simp only [N0_77, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · fin_cases i <;> simpa [coordOfTup] using hv.2
    · intro u _ v _ h
      funext k; fin_cases k
      · exact congrArg Prod.fst h
      · exact congrArg (fun p => p.2.1) h
      · exact congrArg (fun p => p.2.2) h
    · rintro ⟨a, b, c⟩ hp
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
      refine ⟨mkV3 a b c, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by fin_cases i <;> simpa [coordOfTup] using hp.2⟩
      simp only [N0_list, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp.1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [N0_77]
  rw [hbij, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter]

private lemma card_filter_eq_countP_X0 (i : Fin 3) (j : ZMod 9) :
    (X0_77.filter fun v => v i = j ∨ v i = j + 1).card =
      X0_list.countP fun p => decide (coordOfTup i p = j ∨ coordOfTup i p = j + 1) := by
  have hnd : X0_list.Nodup := by decide
  have hbij : (X0_77.filter fun v => v i = j ∨ v i = j + 1).card =
      (X0_list.filter fun p => decide (coordOfTup i p = j ∨ coordOfTup i p = j + 1)).toFinset.card := by
    refine Finset.card_bij (fun v _ => (v 0, v 1, v 2)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv ⊢
      refine ⟨?_, ?_⟩
      · simp only [X0_77, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.1 with rfl | rfl | rfl | rfl | rfl <;> decide
      · fin_cases i <;> simpa [coordOfTup] using hv.2
    · intro u _ v _ h
      funext k; fin_cases k
      · exact congrArg Prod.fst h
      · exact congrArg (fun p => p.2.1) h
      · exact congrArg (fun p => p.2.2) h
    · rintro ⟨a, b, c⟩ hp
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
      refine ⟨mkV3 a b c, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by fin_cases i <;> simpa [coordOfTup] using hp.2⟩
      simp only [X0_list, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp.1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
        simp [X0_77]
  rw [hbij, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter]

/-- Relative to `B₀`, every slice of `S_{77}` has signed margin `≥ 6`. -/
theorem S77_B0_margin_ge_six (i : Fin 3) (j : ZMod 9) :
    6 ≤ sliceMargin3 S77 B0_77 i j := by
  rw [S77_B0_sliceMargin]
  have h1 : N0_77 ∩ twoLayerSlice3 i j = N0_77.filter fun v => v i = j ∨ v i = j + 1 := by
    ext v; simp [twoLayerSlice3]
  have h2 : X0_77 ∩ twoLayerSlice3 i j = X0_77.filter fun v => v i = j ∨ v i = j + 1 := by
    ext v; simp [twoLayerSlice3]
  rw [h1, h2, card_filter_eq_countP_N0, card_filter_eq_countP_X0]
  have hle := S77_B0_counts_le_12_list i j
  omega

/-- For EVERY maximum plane `B ∈ ℬ`, `S_{77}` has some slice with signed margin `≤ 6`
    (sharpness of threshold 78 in Theorem 1(1)). -/
theorem S77_all_planes_min_margin_le_six {B : Finset V3} (hB : B ∈ allPlanes) :
    ∃ (i : Fin 3) (j : ZMod 9), sliceMargin3 S77 B i j ≤ 6 := by
  by_cases hEq : B = B0_77
  · subst hEq
    refine ⟨1, 6, ?_⟩
    rw [S77_B0_sliceMargin]
    have h1 : N0_77 ∩ twoLayerSlice3 1 6 = N0_77.filter fun v => v 1 = 6 ∨ v 1 = 6 + 1 := by
      ext v; simp [twoLayerSlice3]
    have h2 : X0_77 ∩ twoLayerSlice3 1 6 = X0_77.filter fun v => v 1 = 6 ∨ v 1 = 6 + 1 := by
      ext v; simp [twoLayerSlice3]
    rw [h1, h2, card_filter_eq_countP_N0, card_filter_eq_countP_X0]
    have h12 := S77_B0_counts_eq_12_list
    omega
  · -- For `B ≠ B₀`, `|S77 ∩ B| ≤ |B₀ ∩ B| + |X₀| ≤ 27 + 5 = 32`, so sum of margins along axis 0 is `≤ -26 < 0`
    have hinter : (B0_77 ∩ B).card ≤ 27 := plane_inter_card_le B0_77_mem_allPlanes hB (Ne.symm hEq)
    have hsub : S77 ∩ B ⊆ (B0_77 ∩ B) ∪ X0_77 := by
      intro v hv
      simp only [S77, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
      rcases hv.1 with ⟨hvB0, _⟩ | hvX
      · exact Or.inl ⟨hvB0, hv.2⟩
      · exact Or.inr hvX
    have hcap : (S77 ∩ B).card ≤ 32 := by
      calc (S77 ∩ B).card ≤ ((B0_77 ∩ B) ∪ X0_77).card := Finset.card_le_card hsub
        _ ≤ (B0_77 ∩ B).card + X0_77.card := Finset.card_union_le _ _
        _ ≤ 27 + 5 := by rw [X0_77_card]; omega
    have hsplit : (S77 ∩ B).card + (S77 \ B).card = 77 := by
      rw [Finset.card_inter_add_card_sdiff, S77_card]
    have hsum := sum_sliceMargin3 S77 B 0
    by_contra hall
    push_neg at hall
    have hge : (63 : ℤ) ≤ ∑ j : ZMod 9, sliceMargin3 S77 B 0 j := by
      calc (63 : ℤ) = ∑ _j : ZMod 9, (7 : ℤ) := by simp [ZMod.card]
        _ ≤ ∑ j : ZMod 9, sliceMargin3 S77 B 0 j := Finset.sum_le_sum fun j _ => by
          have := hall 0 j; omega
    omega

/-! ## Theorem 1(2): Slope-Compatibility Obstruction and Bounds on `C_9^{⊠ 4}`, `C_9^{⊠ 5}` -/

/-- No four units in `Z_9ˣ` can occupy pairwise distinct `±`-classes (pigeonhole on 3 classes). -/
private lemma no_four_unit_classes
    {β₀ β₁ β₂ β₃ : ZMod 9}
    (h0 : β₀ ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)))
    (h1 : β₁ ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)))
    (h2 : β₂ ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)))
    (h3 : β₃ ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)))
    (h01 : β₀ ≠ β₁) (h01n : β₀ ≠ -β₁)
    (h02 : β₀ ≠ β₂) (h02n : β₀ ≠ -β₂)
    (h03 : β₀ ≠ β₃) (h03n : β₀ ≠ -β₃)
    (h12 : β₁ ≠ β₂) (h12n : β₁ ≠ -β₂)
    (h13 : β₁ ≠ β₃) (h13n : β₁ ≠ -β₃)
    (h23 : β₂ ≠ β₃) (h23n : β₂ ≠ -β₃) : False := by
  let cls : ZMod 9 → Fin 3 := fun x =>
    if x = 1 ∨ x = 8 then 0 else if x = 2 ∨ x = 7 then 1 else 2
  have hcls : ∀ x ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)),
      ∀ y ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)),
        cls x = cls y → x = y ∨ x = -y := by decide
  have c01 : cls β₀ ≠ cls β₁ := fun h => (hcls β₀ h0 β₁ h1 h).elim h01 h01n
  have c02 : cls β₀ ≠ cls β₂ := fun h => (hcls β₀ h0 β₂ h2 h).elim h02 h02n
  have c03 : cls β₀ ≠ cls β₃ := fun h => (hcls β₀ h0 β₃ h3 h).elim h03 h03n
  have c12 : cls β₁ ≠ cls β₂ := fun h => (hcls β₁ h1 β₂ h2 h).elim h12 h12n
  have c13 : cls β₁ ≠ cls β₃ := fun h => (hcls β₁ h1 β₃ h3 h).elim h13 h13n
  have c23 : cls β₂ ≠ cls β₃ := fun h => (hcls β₂ h2 β₃ h3 h).elim h23 h23n
  have hfin3 : ∀ a b c d : Fin 3,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  exact hfin3 (cls β₀) (cls β₁) (cls β₂) (cls β₃) c01 c02 c03 c12 c13 c23

private lemma fin4_exhaust :
    ∀ r s u c : Fin 4, r ≠ s → r ≠ 3 → s ≠ 3 → u ≠ r → u ≠ s → u ≠ 3 →
      c = r ∨ c = s ∨ c = u ∨ c = 3 := by
  decide

private lemma fin4_triples (dir oth u : Fin 4)
    (hdo : dir ≠ oth) (hd3 : dir ≠ 3) (ho3 : oth ≠ 3) (hud : u ≠ dir) (huo : u ≠ oth) (hu3 : u ≠ 3) :
    (dir = 0 ∧ oth = 1 ∧ u = 2) ∨ (dir = 0 ∧ oth = 2 ∧ u = 1) ∨
    (dir = 1 ∧ oth = 0 ∧ u = 2) ∨ (dir = 1 ∧ oth = 2 ∧ u = 0) ∨
    (dir = 2 ∧ oth = 0 ∧ u = 1) ∨ (dir = 2 ∧ oth = 1 ∧ u = 0) := by
  fin_cases dir <;> fin_cases oth <;> fin_cases u <;> simp_all

private lemma isUnit_mem_units9 {x : ZMod 9} (hx : IsUnit x) :
    x ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)) := by
  obtain ⟨u, rfl⟩ := hx
  have hinv : (u : ZMod 9) * (u⁻¹ : (ZMod 9)ˣ) = 1 := Units.mul_inv u
  have h : ∀ a b : ZMod 9, a * b = 1 → a ∈ ([1, 2, 4, 5, 7, 8] : List (ZMod 9)) := by decide
  exact h (u : ZMod 9) (u⁻¹ : (ZMod 9)ˣ) hinv

/-- Helper: valid plane slopes `(a, b)` satisfy that `1, a, b` are units in pairwise distinct `±`-classes. -/
private lemma planeSlope_units_distinct (a b : ZMod 9) (hab : isPlaneSlope a b) :
    IsUnit a ∧ IsUnit b ∧
    (1 : ZMod 9) ≠ a ∧ (1 : ZMod 9) ≠ -a ∧
    (1 : ZMod 9) ≠ b ∧ (1 : ZMod 9) ≠ -b ∧
    a ≠ b ∧ a ≠ -b := by
  rcases hab with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩ <;>
    first
    | exact ⟨⟨2, 5, by decide, by decide⟩, rfl⟩
    | exact ⟨⟨4, 7, by decide, by decide⟩, rfl⟩
    | exact ⟨⟨5, 2, by decide, by decide⟩, rfl⟩
    | exact ⟨⟨7, 4, by decide, by decide⟩, rfl⟩

/-- Helper: projecting a two-layer slice of a 3D plane onto the other 2 coordinates yields
    a `parallelLinePair` with unit slope and unit gap. -/
private lemma plane_slice_proj_slope
    {S : Finset (Fin 4 → ZMod 9)} (hS : IsIndepSet (strongPower (cycleGraph 9) 4) S)
    {r s : Fin 4} (hrs : r ≠ s) (hr3 : r ≠ 3) (hs3 : s ≠ 3)
    {j_r j_s : ZMod 9}
    {a_r b_r t_r a_s b_s t_s : ZMod 9}
    (hab_r : isPlaneSlope a_r b_r) (hab_s : isPlaneSlope a_s b_s)
    (hm_r : ∀ (i : Fin 3) (j : ZMod 9),
      7 ≤ sliceMargin3 ((S ∩ twoLayerSlice 4 r j_r).image (dropCoord r)) (plane a_r b_r t_r) i j)
    (hm_s : ∀ (i : Fin 3) (j : ZMod 9),
      7 ≤ sliceMargin3 ((S ∩ twoLayerSlice 4 s j_s).image (dropCoord s)) (plane a_s b_s t_s) i j)
    {u : Fin 4} (hur : u ≠ r) (hus : u ≠ s) (hu3 : u ≠ 3) :
    -- Normalized coefficient of coordinate `u` in `B_r` equals that in `B_s`
    let coeff (a b : ZMod 9) (c : Fin 4) (dir : Fin 4) : ZMod 9 :=
      if h : c = dir then 0
      else match (Fin.exists_succAbove_eq h).choose with
        | 0 => 1
        | 1 => a
        | 2 => b
    ∃ u_r u_s : (ZMod 9)ˣ,
      (u_r : ZMod 9) = b_r ∧ (u_s : ZMod 9) = b_s ∧
      (u_r⁻¹ : (ZMod 9)ˣ) * coeff a_r b_r u r = (u_s⁻¹ : (ZMod 9)ˣ) * coeff a_s b_s u s := by
  intro coeff
  have hbr_unit : IsUnit b_r := (planeSlope_units_distinct a_r b_r hab_r).2.1
  have hbs_unit : IsUnit b_s := (planeSlope_units_distinct a_s b_s hab_s).2.1
  obtain ⟨ur, hur_eq⟩ := hbr_unit
  obtain ⟨us, hus_eq⟩ := hbs_unit
  refine ⟨ur, us, hur_eq, hus_eq, ?_⟩
  -- Define `T = S ∩ D_{r, j_r} ∩ D_{s, j_s}` and its projection `Y ⊆ Z_9^2` onto `(x_u, x_3)`
  let T : Finset (Fin 4 → ZMod 9) := S ∩ twoLayerSlice 4 r j_r ∩ twoLayerSlice 4 s j_s
  let proj : (Fin 4 → ZMod 9) → ZMod 9 × ZMod 9 := fun x => (x u, x 3)
  let Y : Finset (ZMod 9 × ZMod 9) := T.image proj
  -- `proj` is injective on `T` (two distinct points in `T` are confusable in `r` and `s`,
  -- so if they agree on `u` and `3`, they are confusable in all 4 coords!)
  have hproj_inj : Set.InjOn proj (↑T : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, T, Finset.mem_inter, twoLayerSlice, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx hy
    by_contra hne
    apply hS x hx.1.1 y hy.1.1
    refine ⟨hne, fun c => ?_⟩
    have h4 : c = r ∨ c = s ∨ c = u ∨ c = 3 := fin4_exhaust r s u c hrs hr3 hs3 hur hus hu3
    rcases h4 with rfl | rfl | rfl | rfl
    · rw [← conf9_iff, conf9, decide_eq_true_eq]
      rcases hx.1.2 with h1 | h1 <;> rcases hy.1.2 with h2 | h2 <;> rw [h1, h2]
      · left; ring
      · right; right; rw [sub_add_cancel_left]; decide
      · right; left; ring
      · left; ring
    · rw [← conf9_iff, conf9, decide_eq_true_eq]
      rcases hx.2 with h1 | h1 <;> rcases hy.2 with h2 | h2 <;> rw [h1, h2]
      · left; ring
      · right; right; rw [sub_add_cancel_left]; decide
      · right; left; ring
      · left; ring
    · exact Or.inl (congrArg Prod.fst hxy)
    · exact Or.inl (congrArg Prod.snd hxy)
  -- Helper: for any direction `dir ∈ {r, s}` with other direction `oth`, plane `B = plane a b t`,
  -- `x ∈ T` satisfies `dropCoord dir x ∈ plane a b t` iff `coeff u * x u + b * x 3 + coeff oth * x oth = t`
  have hplane_line : ∀ (dir oth : Fin 4) (hdo : dir ≠ oth) (hd3 : dir ≠ 3) (ho3 : oth ≠ 3)
      (hud : u ≠ dir) (huo : u ≠ oth) (j_d j_o : ZMod 9)
      (a b t : ZMod 9) (hab : isPlaneSlope a b)
      (hm : ∀ (i : Fin 3) (j : ZMod 9),
        7 ≤ sliceMargin3 ((S ∩ twoLayerSlice 4 dir j_d).image (dropCoord dir)) (plane a b t) i j)
      (hT_eq : T = S ∩ twoLayerSlice 4 dir j_d ∩ twoLayerSlice 4 oth j_o),
      ∃ (m g c₁ : ZMod 9) (hu_u : (ZMod 9)ˣ),
        (hu_u : ZMod 9) = coeff a b u dir ∧
        m = -((hu_u⁻¹ : (ZMod 9)ˣ) * b) ∧
        IsUnit g ∧
        7 ≤ 2 * ((Y ∩ parallelLinePair m g c₁).card : ℤ) - (Y.card : ℤ) := by
    intro dir oth hdo hd3 ho3 hud huo j_d j_o a b t hab hm hT_eq
    have hch : ∀ {c d : Fin 4} (h : c ≠ d) (k : Fin 3), d.succAbove k = c →
        (Fin.exists_succAbove_eq h).choose = k := fun h k hk =>
      Fin.succAbove_right_injective ((Fin.exists_succAbove_eq h).choose_spec.trans hk.symm)
    have hcoeff_eq : ∀ x : Fin 4 → ZMod 9,
        (dropCoord dir x) 0 + a * (dropCoord dir x) 1 + b * (dropCoord dir x) 2 =
        coeff a b u dir * x u + coeff a b oth dir * x oth + b * x 3 := by
      intro x
      have htriples := fin4_triples dir oth u hdo hd3 ho3 hud huo hu3
      rcases htriples with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [dropCoord, coeff, dif_neg (show (2 : Fin 4) ≠ 0 by decide),
          dif_neg (show (1 : Fin 4) ≠ 0 by decide),
          hch (show (2 : Fin 4) ≠ 0 by decide) 1 (by decide),
          hch (show (1 : Fin 4) ≠ 0 by decide) 0 (by decide)]
        change x 1 + a * x 2 + b * x 3 = a * x 2 + 1 * x 1 + b * x 3; ring
      · simp only [dropCoord, coeff, dif_neg (show (1 : Fin 4) ≠ 0 by decide),
          dif_neg (show (2 : Fin 4) ≠ 0 by decide),
          hch (show (1 : Fin 4) ≠ 0 by decide) 0 (by decide),
          hch (show (2 : Fin 4) ≠ 0 by decide) 1 (by decide)]
        change x 1 + a * x 2 + b * x 3 = 1 * x 1 + a * x 2 + b * x 3; ring
      · simp only [dropCoord, coeff, dif_neg (show (2 : Fin 4) ≠ 1 by decide),
          dif_neg (show (0 : Fin 4) ≠ 1 by decide),
          hch (show (2 : Fin 4) ≠ 1 by decide) 1 (by decide),
          hch (show (0 : Fin 4) ≠ 1 by decide) 0 (by decide)]
        change x 0 + a * x 2 + b * x 3 = a * x 2 + 1 * x 0 + b * x 3; ring
      · simp only [dropCoord, coeff, dif_neg (show (0 : Fin 4) ≠ 1 by decide),
          dif_neg (show (2 : Fin 4) ≠ 1 by decide),
          hch (show (0 : Fin 4) ≠ 1 by decide) 0 (by decide),
          hch (show (2 : Fin 4) ≠ 1 by decide) 1 (by decide)]
        change x 0 + a * x 2 + b * x 3 = 1 * x 0 + a * x 2 + b * x 3; ring
      · simp only [dropCoord, coeff, dif_neg (show (1 : Fin 4) ≠ 2 by decide),
          dif_neg (show (0 : Fin 4) ≠ 2 by decide),
          hch (show (1 : Fin 4) ≠ 2 by decide) 1 (by decide),
          hch (show (0 : Fin 4) ≠ 2 by decide) 0 (by decide)]
        change x 0 + a * x 1 + b * x 3 = a * x 1 + 1 * x 0 + b * x 3; ring
      · simp only [dropCoord, coeff, dif_neg (show (0 : Fin 4) ≠ 2 by decide),
          dif_neg (show (1 : Fin 4) ≠ 2 by decide),
          hch (show (0 : Fin 4) ≠ 2 by decide) 0 (by decide),
          hch (show (1 : Fin 4) ≠ 2 by decide) 1 (by decide)]
        change x 0 + a * x 1 + b * x 3 = 1 * x 0 + a * x 1 + b * x 3; ring
    -- `coeff a b u dir` and `coeff a b oth dir` are both units (each is `1` or `a`)
    have hu_unit : IsUnit (coeff a b u dir) := by
      have ha_unit : IsUnit a := (planeSlope_units_distinct a b hab).1
      have hne : u ≠ dir := hud
      simp only [coeff, dif_neg hne]
      generalize (Fin.exists_succAbove_eq hne).choose = k
      fin_cases k
      · exact isUnit_one
      · exact ha_unit
      · exact (planeSlope_units_distinct a b hab).2.1
    have ho_unit : IsUnit (coeff a b oth dir) := by
      have ha_unit : IsUnit a := (planeSlope_units_distinct a b hab).1
      have hne : oth ≠ dir := hdo.symm
      simp only [coeff, dif_neg hne]
      generalize (Fin.exists_succAbove_eq hne).choose = k
      fin_cases k
      · exact isUnit_one
      · exact ha_unit
      · exact (planeSlope_units_distinct a b hab).2.1
    obtain ⟨uu, huu⟩ := hu_unit
    let m : ZMod 9 := -((uu⁻¹ : (ZMod 9)ˣ) * b)
    let g : ZMod 9 := -((uu⁻¹ : (ZMod 9)ˣ) * coeff a b oth dir)
    let c₁ : ZMod 9 := (uu⁻¹ : (ZMod 9)ˣ) * (t - coeff a b oth dir * j_o)
    refine ⟨m, g, c₁, uu, huu, rfl, ?_, ?_⟩
    · exact (IsUnit.neg (Units.isUnit uu⁻¹ |>.mul ho_unit))
    · -- Relate `sliceMargin3` on `(S ∩ D_{dir, j_d}).image (dropCoord dir)` along slice `k_o`
      -- (where `dir.succAbove k_o = oth`) to `2|Y ∩ L| - |Y|`
      obtain ⟨k_o, hk_o⟩ := Fin.exists_succAbove_eq hdo.symm
      have hmar := hm k_o j_o
      let S_d := (S ∩ twoLayerSlice 4 dir j_d).image (dropCoord dir)
      let D_o := S_d ∩ twoLayerSlice3 k_o j_o
      -- `T.image (dropCoord dir) = D_o`
      have hD_o : D_o = T.image (dropCoord dir) := by
        ext v
        simp only [D_o, S_d, Finset.mem_inter, Finset.mem_image, twoLayerSlice3,
          Finset.mem_filter, Finset.mem_univ, true_and, hT_eq, twoLayerSlice]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hv⟩
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          simpa [dropCoord, hk_o] using hv
        · rintro ⟨x, ⟨hx, hxo⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, ?_⟩
          simpa [dropCoord, hk_o] using hxo
      have hdrop_inj : Set.InjOn (dropCoord dir) (↑T : Set _) :=
        (dropCoord_injOn_slice hS dir j_d).mono (by rw [hT_eq]; exact Finset.inter_subset_left)
      have hcard_D : D_o.card = Y.card := by
        rw [hD_o, Finset.card_image_of_injOn hdrop_inj, Finset.card_image_of_injOn hproj_inj]
      -- Every `x ∈ T` with `dropCoord dir x ∈ plane a b t` satisfies `proj x ∈ Y ∩ L`
      have hin_le : (D_o ∩ plane a b t).card ≤ (Y ∩ parallelLinePair m g c₁).card := by
        rw [hD_o]
        have hsub : (T.filter fun x => dropCoord dir x ∈ plane a b t).card ≤
            (Y ∩ parallelLinePair m g c₁).card := by
          rw [← Finset.card_image_of_injOn (hproj_inj.mono (Finset.filter_subset _ _))]
          refine Finset.card_le_card ?_
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_inter, mem_parallelLinePair]
          refine ⟨Finset.mem_image_of_mem proj hx.1, ?_⟩
          have hxP := mem_plane.mp hx.2
          rw [hcoeff_eq x] at hxP
          have hxo : x oth = j_o ∨ x oth = j_o + 1 := by
            rw [hT_eq] at hx
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx.1).2).2
          have hsolve : (uu : ZMod 9) * x u = t - coeff a b oth dir * x oth - b * x 3 := by
            rw [huu]; linear_combination hxP
          have hxu : x u = (uu⁻¹ : (ZMod 9)ˣ) * (t - coeff a b oth dir * x oth - b * x 3) := by
            calc x u = (uu⁻¹ : (ZMod 9)ˣ) * ((uu : ZMod 9) * x u) := by simp [← mul_assoc]
              _ = (uu⁻¹ : (ZMod 9)ˣ) * (t - coeff a b oth dir * x oth - b * x 3) := by rw [hsolve]
          rcases hxo with hjo | hjo
          · left; dsimp [proj, m, c₁]; rw [hxu, hjo]; ring
          · right; dsimp [proj, m, g, c₁]; rw [hxu, hjo]; ring
        have hEq_in : T.image (dropCoord dir) ∩ plane a b t =
            (T.filter fun x => dropCoord dir x ∈ plane a b t).image (dropCoord dir) := by
          ext v; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hv⟩; exact ⟨x, ⟨hx, hv⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hv⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hv⟩
        rw [hEq_in, Finset.card_image_of_injOn (hdrop_inj.mono (Finset.filter_subset _ _))]
        exact hsub
      have hsplit : (D_o ∩ plane a b t).card + (D_o \ plane a b t).card = D_o.card :=
        Finset.card_inter_add_card_sdiff D_o (plane a b t)
      change 7 ≤ ((D_o ∩ plane a b t).card : ℤ) - ((D_o \ plane a b t).card : ℤ) at hmar
      omega
  -- Apply `hplane_line` to both `(r, s)` and `(s, r)`
  have hT_sr : T = S ∩ twoLayerSlice 4 s j_s ∩ twoLayerSlice 4 r j_r := by
    ext x; simp only [T, Finset.mem_inter]; tauto
  obtain ⟨mr, gr, cr, uur, huur, hmr_eq, hgr_u, hmar_r⟩ :=
    hplane_line r s hrs hr3 hs3 hur hus j_r j_s a_r b_r t_r hab_r hm_r rfl
  obtain ⟨ms, gs, cs, uus, huus, hms_eq, hgs_u, hmar_s⟩ :=
    hplane_line s r hrs.symm hs3 hr3 hus hur j_s j_r a_s b_s t_s hab_s hm_s hT_sr
  -- Inclusion-exclusion: `|L_r ∩ L_s| ≥ |Y ∩ L_r ∩ L_s| ≥ |Y ∩ L_r| + |Y ∩ L_s| - |Y| ≥ 7`
  have hinter_ge_7 : 7 ≤ (parallelLinePair mr gr cr ∩ parallelLinePair ms gs cs).card := by
    have hsub : (Y ∩ parallelLinePair mr gr cr) ∩ (Y ∩ parallelLinePair ms gs cs) ⊆
        parallelLinePair mr gr cr ∩ parallelLinePair ms gs cs := by
      intro p hp; simp only [Finset.mem_inter] at hp ⊢; exact ⟨hp.1.2, hp.2.2⟩
    have hunion : ((Y ∩ parallelLinePair mr gr cr) ∪ (Y ∩ parallelLinePair ms gs cs)).card ≤ Y.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hiu := Finset.card_union_add_card_inter
      (Y ∩ parallelLinePair mr gr cr) (Y ∩ parallelLinePair ms gs cs)
    have hle := Finset.card_le_card hsub
    omega
  -- By Lemma 2 (`parallel_line_pair_inter_le_six`), `mr = ms`!
  have hmeq : mr = ms := by
    by_contra hne
    have hle6 := parallel_line_pair_inter_le_six (g₁ := gr) (c₁ := cr) (d₁ := cs) hgs_u hne
    omega
  -- `mr = ms` means `-(uur⁻¹ * ur) = -(uus⁻¹ * us)`, hence `ur⁻¹ * uur = us⁻¹ * uus`
  rw [hmr_eq, hms_eq, ← hur_eq, ← hus_eq] at hmeq
  have hinv_eq : (uur⁻¹ : (ZMod 9)ˣ) * (ur : ZMod 9) = (uus⁻¹ : (ZMod 9)ˣ) * (us : ZMod 9) :=
    neg_inj.mp hmeq
  rw [← huur, ← huus]
  calc (ur⁻¹ : (ZMod 9)ˣ) * (uur : ZMod 9)
      = (ur⁻¹ : (ZMod 9)ˣ) * (uur : ZMod 9) * ((uus⁻¹ : (ZMod 9)ˣ) * (us : ZMod 9)) * (us⁻¹ : (ZMod 9)ˣ) * (uus : ZMod 9) * (us⁻¹ : (ZMod 9)ˣ) * (us : ZMod 9) := by
        simp [mul_assoc]
    _ = (us⁻¹ : (ZMod 9)ˣ) * (uus : ZMod 9) := by
        rw [← hinv_eq]
        have h1 : (uur : ZMod 9) * (uur⁻¹ : (ZMod 9)ˣ) = 1 := Units.mul_inv uur
        have h2 : (ur⁻¹ : (ZMod 9)ˣ) * (ur : ZMod 9) = 1 := Units.inv_mul ur
        have h3 : (us⁻¹ : (ZMod 9)ˣ) * (us : ZMod 9) = 1 := Units.inv_mul us
        calc (ur⁻¹ : (ZMod 9)ˣ) * (uur : ZMod 9) * ((uur⁻¹ : (ZMod 9)ˣ) * (ur : ZMod 9)) *
              (us⁻¹ : (ZMod 9)ˣ) * (uus : ZMod 9) * (us⁻¹ : (ZMod 9)ˣ) * (us : ZMod 9)
            = ((ur⁻¹ : (ZMod 9)ˣ) * ((uur : ZMod 9) * (uur⁻¹ : (ZMod 9)ˣ)) * (ur : ZMod 9)) *
              ((us⁻¹ : (ZMod 9)ˣ) * (uus : ZMod 9)) * ((us⁻¹ : (ZMod 9)ˣ) * (us : ZMod 9)) := by ring
          _ = (us⁻¹ : (ZMod 9)ˣ) * (uus : ZMod 9) := by rw [h1, mul_one, h2, one_mul, h3, mul_one]

/-- Theorem 1(2a): In any independent set `S ⊆ C_9^{⊠ 4}`, at most two of the four coordinate
    directions can contain a two-layer slice of size `≥ 78`. -/
theorem at_most_two_heavy_directions (h78 : SliceMargin78)
    (S : Finset (Fin 4 → ZMod 9))
    (hS : IsIndepSet (strongPower (cycleGraph 9) 4) S) :
    (Finset.univ.filter fun r : Fin 4 =>
      ∃ j : ZMod 9, 78 ≤ (S ∩ twoLayerSlice 4 r j).card).card ≤ 2 := by
  by_contra hgt
  push_neg at hgt
  -- At least 3 directions are heavy, so some direction `missing : Fin 4` is omitted,
  -- and the other 3 directions are all heavy. Permute coordinates so `missing` becomes `3`.
  have hex : ∃ (missing : Fin 4), ∀ r : Fin 4, r ≠ missing →
      ∃ j : ZMod 9, 78 ≤ (S ∩ twoLayerSlice 4 r j).card := by
    let H := Finset.univ.filter fun r : Fin 4 => ∃ j : ZMod 9, 78 ≤ (S ∩ twoLayerSlice 4 r j).card
    have hH : 3 ≤ H.card := hgt
    by_cases hall : H = Finset.univ
    · refine ⟨3, fun r _ => ?_⟩
      have : r ∈ H := hall ▸ Finset.mem_univ r
      exact (Finset.mem_filter.mp this).2
    · obtain ⟨m, hm⟩ : ∃ m : Fin 4, m ∉ H := by
        by_contra h; push_neg at h; exact hall (Finset.eq_univ_iff_forall.mpr h)
      refine ⟨m, fun r hr => ?_⟩
      have hcard_erase : (Finset.univ.erase m : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hsub : H ⊆ Finset.univ.erase m := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hm (h ▸ hx), Finset.mem_univ _⟩
      have hEq : H = Finset.univ.erase m := Finset.eq_of_subset_of_card_le hsub (by omega)
      have : r ∈ H := hEq ▸ Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩
      exact (Finset.mem_filter.mp this).2
  obtain ⟨missing, hheavy⟩ := hex
  -- Swap `missing` with `3` to obtain an independent set `S'` with directions `0, 1, 2` heavy
  let σ : Equiv.Perm (Fin 4) := Equiv.swap missing 3
  let perm4 : (Fin 4 → ZMod 9) → (Fin 4 → ZMod 9) := fun x i => x (σ i)
  have hperm_inj : Function.Injective perm4 := fun x y h =>
    funext fun i => by simpa [perm4] using congrFun h (σ.symm i)
  let S' := S.image perm4
  have hS' : IsIndepSet (strongPower (cycleGraph 9) 4) S' := by
    intro x hx y hy ⟨hne, hconf⟩
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    apply hS x₀ hx₀ y₀ hy₀
    refine ⟨fun h => hne (by rw [h]), fun i => ?_⟩
    simpa [perm4] using hconf (σ.symm i)
  have hheavy' : ∀ r : Fin 4, r ≠ 3 → ∃ j : ZMod 9, 78 ≤ (S' ∩ twoLayerSlice 4 r j).card := by
    intro r hr3
    have hσr : σ r ≠ missing := by
      intro h; apply hr3
      have := congrArg σ.symm h
      simpa [σ] using this
    obtain ⟨j, hj⟩ := hheavy (σ r) hσr
    refine ⟨j, ?_⟩
    have hEq : (S' ∩ twoLayerSlice 4 r j) = (S ∩ twoLayerSlice 4 (σ r) j).image perm4 := by
      ext v
      simp only [S', Finset.mem_inter, Finset.mem_image, twoLayerSlice, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hv⟩; exact ⟨x, ⟨hx, hv⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxv⟩
    rw [hEq, Finset.card_image_of_injective _ hperm_inj]
    exact hj
  -- Extract planes `B₀, B₁, B₂` for directions `0, 1, 2`
  obtain ⟨j0, hj0⟩ := hheavy' 0 (by decide)
  obtain ⟨j1, hj1⟩ := hheavy' 1 (by decide)
  obtain ⟨j2, hj2⟩ := hheavy' 2 (by decide)
  have hget : ∀ (r : Fin 4) (jr : ZMod 9), 78 ≤ (S' ∩ twoLayerSlice 4 r jr).card →
      ∃ a b t : ZMod 9, isPlaneSlope a b ∧
        ∀ (i : Fin 3) (j : ZMod 9),
          7 ≤ sliceMargin3 ((S' ∩ twoLayerSlice 4 r jr).image (dropCoord r)) (plane a b t) i j := by
    intro r jr hjr
    have hind := dropCoord_image_isIndepSet hS' r jr
    have hcard : 78 ≤ ((S' ∩ twoLayerSlice 4 r jr).image (dropCoord r)).card := by
      rwa [Finset.card_image_of_injOn (dropCoord_injOn_slice hS' r jr)]
    obtain ⟨B, hB, hmar⟩ := h78 _ hind hcard
    obtain ⟨a, b, t, hab, rfl⟩ := mem_allPlanes_iff.mp hB
    exact ⟨a, b, t, hab, hmar⟩
  obtain ⟨a0, b0, t0, hab0, hm0⟩ := hget 0 j0 hj0
  obtain ⟨a1, b1, t1, hab1, hm1⟩ := hget 1 j1 hj1
  obtain ⟨a2, b2, t2, hab2, hm2⟩ := hget 2 j2 hj2
  -- Apply `plane_slice_proj_slope` to pairs `(0, 1)`, `(0, 2)`, `(1, 2)`
  obtain ⟨u0, u1, hu0, hu1, heq01⟩ :=
    plane_slice_proj_slope hS' (r := 0) (s := 1) (u := 2) (by decide) (by decide) (by decide)
      hab0 hab1 hm0 hm1 (by decide) (by decide) (by decide)
  obtain ⟨u0', u2, hu0', hu2, heq02⟩ :=
    plane_slice_proj_slope hS' (r := 0) (s := 2) (u := 1) (by decide) (by decide) (by decide)
      hab0 hab2 hm0 hm2 (by decide) (by decide) (by decide)
  obtain ⟨u1', u2', hu1', hu2', heq12⟩ :=
    plane_slice_proj_slope hS' (r := 1) (s := 2) (u := 0) (by decide) (by decide) (by decide)
      hab1 hab2 hm1 hm2 (by decide) (by decide) (by decide)
  have hu0_eq : u0' = u0 := Units.ext (hu0'.trans hu0.symm)
  have hu1_eq : u1' = u1 := Units.ext (hu1'.trans hu1.symm)
  have hu2_eq : u2' = u2 := Units.ext (hu2'.trans hu2.symm)
  rw [hu0_eq] at heq02
  rw [hu1_eq, hu2_eq] at heq12
  -- Evaluate `coeff` at the 6 concrete positions:
  -- `(u=2, r=0) -> a0`, `(u=2, s=1) -> a1`
  -- `(u=1, r=0) -> 1`,  `(u=1, s=2) -> a2`
  -- `(u=0, r=1) -> 1`,  `(u=0, s=2) -> 1`
  have hc_eval : ∀ (a b : ZMod 9),
      ((if h : (2 : Fin 4) = 0 then 0 else match (Fin.exists_succAbove_eq h).choose with | 0 => 1 | 1 => a | 2 => b) = a) ∧
      ((if h : (2 : Fin 4) = 1 then 0 else match (Fin.exists_succAbove_eq h).choose with | 0 => 1 | 1 => a | 2 => b) = a) ∧
      ((if h : (1 : Fin 4) = 0 then 0 else match (Fin.exists_succAbove_eq h).choose with | 0 => 1 | 1 => a | 2 => b) = 1) ∧
      ((if h : (1 : Fin 4) = 2 then 0 else match (Fin.exists_succAbove_eq h).choose with | 0 => 1 | 1 => a | 2 => b) = a) ∧
      ((if h : (0 : Fin 4) = 1 then 0 else match (Fin.exists_succAbove_eq h).choose with | 0 => 1 | 1 => a | 2 => b) = 1) ∧
      ((if h : (0 : Fin 4) = 2 then 0 else match (Fin.exists_succAbove_eq h).choose with | 0 => 1 | 1 => a | 2 => b) = 1) := by
    intro a b
    have hch : ∀ {c d : Fin 4} (h : c ≠ d) (k : Fin 3), d.succAbove k = c →
        (Fin.exists_succAbove_eq h).choose = k := fun h k hk =>
      Fin.succAbove_right_injective ((Fin.exists_succAbove_eq h).choose_spec.trans hk.symm)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dif_neg (by decide), hch (by decide) 1 (by decide)]
    · rw [dif_neg (by decide), hch (by decide) 1 (by decide)]
    · rw [dif_neg (by decide), hch (by decide) 0 (by decide)]
    · rw [dif_neg (by decide), hch (by decide) 1 (by decide)]
    · rw [dif_neg (by decide), hch (by decide) 0 (by decide)]
    · rw [dif_neg (by decide), hch (by decide) 0 (by decide)]
  dsimp only at heq01 heq02 heq12
  rw [(hc_eval a0 b0).1, (hc_eval a1 b1).2.1] at heq01
  rw [(hc_eval a0 b0).2.2.1, (hc_eval a2 b2).2.2.2.1] at heq02
  rw [(hc_eval a1 b1).2.2.2.2.1, (hc_eval a2 b2).2.2.2.2.2] at heq12
  -- Define `β₀ = u1⁻¹`, `β₁ = u0⁻¹`, `β₂ = u0⁻¹ * a0`, `β₃ = 1`
  let β0 : ZMod 9 := (u1⁻¹ : (ZMod 9)ˣ)
  let β1 : ZMod 9 := (u0⁻¹ : (ZMod 9)ˣ)
  let β2 : ZMod 9 := (u0⁻¹ : (ZMod 9)ˣ) * a0
  let β3 : ZMod 9 := 1
  -- All four are units and pairwise distinct modulo `±1`
  have hd0 := planeSlope_units_distinct a0 b0 hab0
  have hd1 := planeSlope_units_distinct a1 b1 hab1
  have hd2 := planeSlope_units_distinct a2 b2 hab2
  have hmul_ne : ∀ (u : (ZMod 9)ˣ) (x y : ZMod 9), x ≠ y → (u : ZMod 9) * x ≠ (u : ZMod 9) * y :=
    fun u x y h h' => h (Units.mul_right_inj u |>.mp h')
  have hmul_neg_ne : ∀ (u : (ZMod 9)ˣ) (x y : ZMod 9), x ≠ -y → (u : ZMod 9) * x ≠ -((u : ZMod 9) * y) := by
    intro u x y h h'; apply h; apply (Units.mul_right_inj u).mp; simpa [mul_neg] using h'
  have h01 : β0 ≠ β1 ∧ β0 ≠ -β1 := by
    have h1' : β0 = (u2⁻¹ : (ZMod 9)ˣ) * 1 := by simpa [β0] using heq12
    have h2' : β1 = (u2⁻¹ : (ZMod 9)ˣ) * a2 := by simpa [β1] using heq02
    rw [h1', h2']
    exact ⟨hmul_ne u2⁻¹ 1 a2 hd2.2.2.1, hmul_neg_ne u2⁻¹ 1 a2 hd2.2.2.2.1⟩
  have h02 : β0 ≠ β2 ∧ β0 ≠ -β2 := by
    have h1' : β0 = (u1⁻¹ : (ZMod 9)ˣ) * 1 := by simp [β0]
    have h2' : β2 = (u1⁻¹ : (ZMod 9)ˣ) * a1 := heq01
    rw [h1', h2']
    exact ⟨hmul_ne u1⁻¹ 1 a1 hd1.2.2.1, hmul_neg_ne u1⁻¹ 1 a1 hd1.2.2.2.1⟩
  have h03 : β0 ≠ β3 ∧ β0 ≠ -β3 := by
    have h1' : β0 = (u1⁻¹ : (ZMod 9)ˣ) * 1 := by simp [β0]
    have h2' : β3 = (u1⁻¹ : (ZMod 9)ˣ) * b1 := by rw [← hu1]; simp [β3]
    rw [h1', h2']
    exact ⟨hmul_ne u1⁻¹ 1 b1 hd1.2.2.2.2.1, hmul_neg_ne u1⁻¹ 1 b1 hd1.2.2.2.2.2.1⟩
  have h12 : β1 ≠ β2 ∧ β1 ≠ -β2 := by
    have h1' : β1 = (u0⁻¹ : (ZMod 9)ˣ) * 1 := by simp [β1]
    rw [h1']
    exact ⟨hmul_ne u0⁻¹ 1 a0 hd0.2.2.1, hmul_neg_ne u0⁻¹ 1 a0 hd0.2.2.2.1⟩
  have h13 : β1 ≠ β3 ∧ β1 ≠ -β3 := by
    have h1' : β1 = (u0⁻¹ : (ZMod 9)ˣ) * 1 := by simp [β1]
    have h2' : β3 = (u0⁻¹ : (ZMod 9)ˣ) * b0 := by rw [← hu0]; simp [β3]
    rw [h1', h2']
    exact ⟨hmul_ne u0⁻¹ 1 b0 hd0.2.2.2.2.1, hmul_neg_ne u0⁻¹ 1 b0 hd0.2.2.2.2.2.1⟩
  have h23 : β2 ≠ β3 ∧ β2 ≠ -β3 := by
    have h2' : β3 = (u0⁻¹ : (ZMod 9)ˣ) * b0 := by rw [← hu0]; simp [β3]
    rw [h2']
    exact ⟨hmul_ne u0⁻¹ a0 b0 hd0.2.2.2.2.2.2.1, hmul_neg_ne u0⁻¹ a0 b0 hd0.2.2.2.2.2.2.2⟩
  exact no_four_unit_classes
    (isUnit_mem_units9 (Units.isUnit u1⁻¹))
    (isUnit_mem_units9 (Units.isUnit u0⁻¹))
    (isUnit_mem_units9 ((Units.isUnit u0⁻¹).mul hd0.1))
    (isUnit_mem_units9 isUnit_one)
    h01.1 h01.2 h02.1 h02.2 h03.1 h03.2 h12.1 h12.2 h13.1 h13.2 h23.1 h23.2

/-- Theorem 1(2b): `α(C_9^{⊠ 4}) ≤ 346`. -/
theorem indepNumber_c9_pow4_le_346 (h78 : SliceMargin78) :
    indepNumber (strongPower (cycleGraph 9) 4) ≤ 346 := by
  rw [indepNumber_le_iff]
  intro S hS
  have hcard := at_most_two_heavy_directions h78 S hS
  have hex : ∃ r : Fin 4, ∀ j : ZMod 9, (S ∩ twoLayerSlice 4 r j).card ≤ 77 := by
    by_contra hall
    push_neg at hall
    have huniv : (Finset.univ.filter fun r : Fin 4 =>
        ∃ j : ZMod 9, 78 ≤ (S ∩ twoLayerSlice 4 r j).card) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨j, hj⟩ := hall r
      exact ⟨j, by omega⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨r, hr⟩ := hex
  exact (card_le_of_all_slices_le S r 77 hr).trans (by norm_num)

/-- Theorem 1(2c): `α(C_9^{⊠ 5}) ≤ 1557`. -/
theorem indepNumber_c9_pow5_le_1557 (h78 : SliceMargin78) :
    indepNumber (strongPower (cycleGraph 9) 5) ≤ 1557 := by
  have h4 := indepNumber_c9_pow4_le_346 h78
  exact (indepNumber_slicing 4).trans (by omega)

end InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability
