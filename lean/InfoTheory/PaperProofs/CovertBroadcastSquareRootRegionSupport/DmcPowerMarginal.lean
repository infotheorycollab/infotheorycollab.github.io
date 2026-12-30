import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridPrefixHelpers

open scoped BigOperators Topology
open InfoTheory

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section DmcPowerMarginal

/-- Universal product-marginalization identity for `DMC.power`:
    fixing any subset of coordinates `c : Fin n → Option B` and summing over all `y : Fin n → B`
    matching `c` yields the product of `M.trans (x j) b` over fixed coordinates.
    Uses `Fintype.prod_sum` directly with zero `Equiv` / `Subtype` overhead. -/
lemma dmc_power_sum_option {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : DMC A B) {n : ℕ} (x : Fin n → A) (c : Fin n → Option B) :
    (∑ y : Fin n → B,
      if (∀ j : Fin n, ∀ b : B, c j = some b → y j = b) then (M.power n).trans x y else 0) =
    ∏ j : Fin n, match c j with | some b => M.trans (x j) b | none => 1 := by
  classical
  let f : Fin n → B → ℝ := fun j v =>
    match c j with | some b => if v = b then M.trans (x j) v else 0 | none => M.trans (x j) v
  have hterm : ∀ y : Fin n → B,
      (if (∀ j : Fin n, ∀ b : B, c j = some b → y j = b) then (M.power n).trans x y else 0) =
      ∏ j : Fin n, f j (y j) := fun y => by
    by_cases h : ∀ j : Fin n, ∀ b : B, c j = some b → y j = b
    · rw [ite_eq_left h]
      simp only [DMC.power, f]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases hc : c j with
      | none => rfl
      | some b => simp [h j b hc]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j0, b0, hcj0, hyj0⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      simp [f, hcj0, hyj0]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only [f]
  cases c j with
  | none => exact M.sum_one (x j)
  | some b => simp

/-- Marginalizing `M^{⊗ n}` onto a prefix `vecPref hk y = yp`. -/
lemma dmc_power_sum_vecPref {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : DMC A B) {n k : ℕ} (hk : k ≤ n) (x : Fin n → A) (yp : Fin k → B) :
    (∑ y : Fin n → B, if vecPref hk y = yp then (M.power n).trans x y else 0) =
    (M.power k).trans (vecPref hk x) yp := by
  classical
  let c : Fin n → Option B := fun j => if h : j.1 < k then some (yp ⟨j.1, h⟩) else none
  have hiff : ∀ y : Fin n → B, vecPref hk y = yp ↔ ∀ j : Fin n, ∀ b : B, c j = some b → y j = b := fun y => by
    constructor
    · intro h j b hc
      dsimp only [c] at hc
      split_ifs at hc with hj
      · injection hc with hb; subst hb
        exact congrFun h ⟨j.1, hj⟩
    · intro h
      funext j
      apply h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ (yp j)
      simp [c, j.2]
  have h1 : (∑ y : Fin n → B, if vecPref hk y = yp then (M.power n).trans x y else 0) =
      ∑ y : Fin n → B, if (∀ j : Fin n, ∀ b : B, c j = some b → y j = b) then (M.power n).trans x y else 0 :=
    Finset.sum_congr rfl fun y _ => by simp only [hiff y]
  rw [h1, dmc_power_sum_option]
  simp only [DMC.power, vecPref]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.1 < k)]
  have hnot : (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < k),
      match c j with | some b => M.trans (x j) b | none => 1) = 1 :=
    Finset.prod_eq_one fun j hj => by
      have hnj := (Finset.mem_filter.mp hj).2
      simp [c, hnj]
  rw [hnot, mul_one]
  refine Finset.prod_bij (fun (j : Fin n) hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j1 _ j2 _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
    (fun j hj => by
      have hjk := (Finset.mem_filter.mp hj).2
      simp [c, hjk])

/-- Marginalizing `M^{⊗ n}` onto a suffix `vecSuff k z = zs`. -/
lemma dmc_power_sum_vecSuff {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : DMC A B) {n : ℕ} (k : ℕ) (x : Fin n → A) (zs : Fin (n - k) → B) :
    (∑ z : Fin n → B, if vecSuff k z = zs then (M.power n).trans x z else 0) =
    ∏ j : Fin (n - k), M.trans (x ⟨k + j.1, by omega⟩) (zs j) := by
  classical
  let c : Fin n → Option B := fun j => if h : k ≤ j.1 then some (zs ⟨j.1 - k, by omega⟩) else none
  have hiff : ∀ z : Fin n → B, vecSuff k z = zs ↔ ∀ j : Fin n, ∀ b : B, c j = some b → z j = b := fun z => by
    constructor
    · intro h j b hc
      dsimp only [c] at hc
      split_ifs at hc with hj
      · injection hc with hb; subst hb
        have h2 := congrFun h ⟨j.1 - k, by omega⟩
        simp only [vecSuff] at h2
        convert h2 using 2; ext; dsimp; omega
    · intro h
      funext j
      apply h ⟨k + j.1, by omega⟩ (zs j)
      simp only [c, show k ≤ k + j.1 by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
  have h1 : (∑ z : Fin n → B, if vecSuff k z = zs then (M.power n).trans x z else 0) =
      ∑ z : Fin n → B, if (∀ j : Fin n, ∀ b : B, c j = some b → z j = b) then (M.power n).trans x z else 0 :=
    Finset.sum_congr rfl fun z _ => by simp only [hiff z]
  rw [h1, dmc_power_sum_option]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => k ≤ j.1)]
  have hnot : (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ k ≤ j.1),
      match c j with | some b => M.trans (x j) b | none => 1) = 1 :=
    Finset.prod_eq_one fun j hj => by
      have hnj := (Finset.mem_filter.mp hj).2
      simp [c, hnj]
  rw [hnot, mul_one]
  refine Finset.prod_bij (fun (j : Fin n) hj => ⟨j.1 - k, by have := (Finset.mem_filter.mp hj).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j1 hj1 j2 hj2 h => Fin.ext (by have := (Finset.mem_filter.mp hj1).2; have := (Finset.mem_filter.mp hj2).2; have := congrArg Fin.val h; dsimp at this; omega))
    (fun j _ => ⟨⟨k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    (fun j hj => by
      have hjk := (Finset.mem_filter.mp hj).2
      simp only [c, hjk, ↓reduceDIte]
      congr 2; ext; dsimp; omega)

/-- Marginalizing `M^{⊗ n}` onto a prefix `vecPref i.2.le y = yp` AND coordinate `y i = yi`. -/
lemma dmc_power_sum_vecPref_coord {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : DMC A B) {n : ℕ} (i : Fin n) (x : Fin n → A) (yp : Fin i.1 → B) (yi : B) :
    (∑ y : Fin n → B, if vecPref i.2.le y = yp ∧ y i = yi then (M.power n).trans x y else 0) =
    (M.power i.1).trans (vecPref i.2.le x) yp * M.trans (x i) yi := by
  classical
  let c : Fin n → Option B := fun j =>
    if h : j.1 < i.1 then some (yp ⟨j.1, h⟩) else if j = i then some yi else none
  have hiff : ∀ y : Fin n → B, (vecPref i.2.le y = yp ∧ y i = yi) ↔
      ∀ j : Fin n, ∀ b : B, c j = some b → y j = b := fun y => by
    constructor
    · rintro ⟨hp, hi⟩ j b hc
      dsimp only [c] at hc
      split_ifs at hc with hj hji
      · injection hc with hb; subst hb; exact congrFun hp ⟨j.1, hj⟩
      · injection hc with hb; subst hb; subst hji; exact hi
    · intro h
      refine ⟨funext fun j => h ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2.le⟩ (yp j) (by simp only [c, j.2, ↓reduceDIte]),
        h i yi (by simp [c])⟩
  have h1 : (∑ y : Fin n → B, if vecPref i.2.le y = yp ∧ y i = yi then (M.power n).trans x y else 0) =
      ∑ y : Fin n → B, if (∀ j : Fin n, ∀ b : B, c j = some b → y j = b) then (M.power n).trans x y else 0 :=
    Finset.sum_congr rfl fun y _ => by simp only [hiff y]
  rw [h1, dmc_power_sum_option]
  simp only [DMC.power, vecPref]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.1 < i.1)]
  congr 1
  · refine Finset.prod_bij (fun (j : Fin n) hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 i.2.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun j hj => by have hji := (Finset.mem_filter.mp hj).2; simp only [c, hji, ↓reduceDIte])
  · rw [Finset.prod_eq_single i]
    · simp [c]
    · intro j hj hji
      have hnj := (Finset.mem_filter.mp hj).2
      simp only [c, hnj, hji, ↓reduceDIte, ↓reduceIte]
    · intro hi; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl i.1⟩) hi

/-- Marginalizing `M^{⊗ n}` onto a suffix `vecSuff (i.1 + 1) z = zs` AND coordinate `z i = zi`. -/
lemma dmc_power_sum_vecSuff_coord {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : DMC A B) {n : ℕ} (i : Fin n) (x : Fin n → A) (zs : Fin (n - (i.1 + 1)) → B) (zi : B) :
    (∑ z : Fin n → B, if vecSuff (i.1 + 1) z = zs ∧ z i = zi then (M.power n).trans x z else 0) =
    (∏ j : Fin (n - (i.1 + 1)), M.trans (x ⟨i.1 + 1 + j.1, by omega⟩) (zs j)) * M.trans (x i) zi := by
  classical
  let c : Fin n → Option B := fun j =>
    if h : i.1 + 1 ≤ j.1 then some (zs ⟨j.1 - (i.1 + 1), by omega⟩) else if j = i then some zi else none
  have hiff : ∀ z : Fin n → B, (vecSuff (i.1 + 1) z = zs ∧ z i = zi) ↔
      ∀ j : Fin n, ∀ b : B, c j = some b → z j = b := fun z => by
    constructor
    · rintro ⟨hs, hi⟩ j b hc
      dsimp only [c] at hc
      split_ifs at hc with hj hji
      · injection hc with hb; subst hb
        have h2 := congrFun hs ⟨j.1 - (i.1 + 1), by omega⟩
        simp only [vecSuff] at h2
        convert h2 using 2; ext; dsimp; omega
      · injection hc with hb; subst hb; subst hji; exact hi
    · intro h
      refine ⟨funext fun j => ?_, h i zi (by simp [c])⟩
      apply h ⟨i.1 + 1 + j.1, by omega⟩ (zs j)
      simp only [c, show i.1 + 1 ≤ i.1 + 1 + j.1 by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
  have h1 : (∑ z : Fin n → B, if vecSuff (i.1 + 1) z = zs ∧ z i = zi then (M.power n).trans x z else 0) =
      ∑ z : Fin n → B, if (∀ j : Fin n, ∀ b : B, c j = some b → z j = b) then (M.power n).trans x z else 0 :=
    Finset.sum_congr rfl fun z _ => by simp only [hiff z]
  rw [h1, dmc_power_sum_option]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => i.1 + 1 ≤ j.1)]
  congr 1
  · refine Finset.prod_bij (fun (j : Fin n) hj => ⟨j.1 - (i.1 + 1), by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 hj1 j2 hj2 h => Fin.ext (by have := (Finset.mem_filter.mp hj1).2; have := (Finset.mem_filter.mp hj2).2; have := congrArg Fin.val h; dsimp at this; omega))
      (fun j _ => ⟨⟨i.1 + 1 + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun j hj => by
        have hji := (Finset.mem_filter.mp hj).2
        simp only [c, hji, ↓reduceDIte]
        congr 2; ext; dsimp; omega)
  · rw [Finset.prod_eq_single i]
    · simp [c]
    · intro j hj hji
      have hnj := (Finset.mem_filter.mp hj).2
      simp only [c, hnj, hji, ↓reduceDIte, ↓reduceIte]
    · intro hi; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩) hi

/-- Composition of `DMC.power`: `∑ y1, (W1.power n).trans x y1 * (M.power n).trans y1 y2 = ((dmcComp W1 M).power n).trans x y2`. -/
lemma dmc_power_comp_sum {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (W1 : DMC A B) (M : DMC B C) {n : ℕ} (x : Fin n → A) (y2 : Fin n → C) :
    (∑ y1 : Fin n → B, (W1.power n).trans x y1 * (M.power n).trans y1 y2) =
    ((dmcComp W1 M).power n).trans x y2 := by
  simp only [DMC.power, dmcComp]
  have h1 : ∀ y1 : Fin n → B, (∏ j, W1.trans (x j) (y1 j)) * (∏ j, M.trans (y1 j) (y2 j)) =
      ∏ j, W1.trans (x j) (y1 j) * M.trans (y1 j) (y2 j) := fun y1 => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun (j : Fin n) (b : B) => W1.trans (x j) b * M.trans b (y2 j))).symm

end DmcPowerMarginal

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
