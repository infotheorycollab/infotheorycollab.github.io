import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.FourRowExact

/-!
# Two-Length Fractional Cover and Exact-vs.-Variable Separation

Formalizes:
- Lemma 3 (`lem:run-budget`): `runCount_le_sum_burstBalls_b` and
  `runCount_le_sum_burstBalls_bm1`: for `2 ≤ b < n` and `y ∈ D_b(x) ∪ D_{b-1}(x)`,
  `R(y) ≤ d_b(x) + d_{b-1}(x)`.
- Theorem 3 (`thm:two-length`): `twoLength_fractional_cover`, `twoLength_binary_bound`,
  and `twoLength_binary_redundancy`.
- Corollary 1 (`cor:separation`): `exact_vs_variable_separation_below`,
  `exact_vs_variable_separation_above_strict` (`< 4b`, constant `log₂ 360`), and
  `exact_vs_variable_separation_above` (`≤ 4b`, constant `log₂ 720`).
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

open scoped BigOperators

section Lemma3

/-- Helper: `distNeqCount s x` as a sum over `Finset.range (n - s)`. -/
lemma distNeqCount_eq_sum_range {q n s : ℕ} (x : Word q n) :
    distNeqCount s x =
      ∑ j ∈ Finset.range (n - s),
        if h : j + s < n then (if x ⟨j, by omega⟩ ≠ x ⟨j + s, h⟩ then 1 else 0) else 0 := by
  unfold distNeqCount
  rw [Finset.card_filter]
  symm
  refine Finset.sum_bij (fun (j : ℕ) hj => (⟨j, Finset.mem_range.mp hj⟩ : Fin (n - s)))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ c _ h; exact congr_arg Fin.val h
  · intro i _; exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
  · intro j hj
    have hlt : j < n - s := Finset.mem_range.mp hj
    simp [show j + s < n by omega]

/-- Helper: `runCount y = 1 + distNeqCount 1 y`. -/
lemma runCount_eq_one_add_distNeqCount_one {q ℓ : ℕ} (y : Word q ℓ) :
    runCount y = 1 + distNeqCount 1 y := by
  rfl

/-- **Lemma 3 (Two-Length Run-Count Inequality, case `s = b`).**
    For `2 ≤ b < n`, `x ∈ Σ_q^n`, and `y ∈ D_b(x)`, `R(y) ≤ d_b(x) + d_{b-1}(x)`. -/
theorem runCount_le_sum_burstBalls_b {q b n : ℕ} (hb : 2 ≤ b) (hbn : b < n)
    (x : Word q n) {y : Word q (n - b)} (hy : y ∈ burstDelBall b x) :
    runCount y ≤ dBallSize b x + dBallSize (b - 1) x := by
  rw [mem_burstDelBall (by omega)] at hy
  rcases hy with ⟨p, hp, rfl⟩
  rw [card_burstDelBall (by omega), card_burstDelBall (by omega),
    runCount_eq_one_add_distNeqCount_one, distNeqCount_eq_sum_range,
    distNeqCount_eq_sum_range, distNeqCount_eq_sum_range]
  let Eb : ℕ → ℕ := fun j =>
    if h : j + b < n then (if x ⟨j, by omega⟩ ≠ x ⟨j + b, h⟩ then 1 else 0) else 0
  let Ebm1 : ℕ → ℕ := fun j =>
    if h : j + (b - 1) < n then (if x ⟨j, by omega⟩ ≠ x ⟨j + (b - 1), h⟩ then 1 else 0) else 0
  let gy : ℕ → ℕ := fun i =>
    if h : i + 1 < n - b then
      (if burstDelete b x p hp ⟨i, by omega⟩ ≠ burstDelete b x p hp ⟨i + 1, h⟩ then 1 else 0)
    else 0
  -- Partition `range (n - b - 1)` into `L = {i | i + 1 < p}`, `J = {i | i + 1 = p}`, `R = {i | p ≤ i}`
  let S := Finset.range (n - b - 1)
  let L := S.filter (fun i => i + 1 < p)
  let J := S.filter (fun i => i + 1 = p)
  let R := S.filter (fun i => p ≤ i)
  have hS_eq : S = L ∪ J ∪ R := by
    ext i
    simp only [S, L, J, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi
      by_cases h1 : p ≤ i
      · right; exact ⟨hi, h1⟩
      · left; by_cases h2 : i + 1 < p
        · left; exact ⟨hi, h2⟩
        · right; exact ⟨hi, by omega⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hLJ : Disjoint L J := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hLJR : Disjoint (L ∪ J) R := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  have hsum_split : ∑ i ∈ S, gy i = (∑ i ∈ L, gy i) + (∑ i ∈ J, gy i) + (∑ i ∈ R, gy i) := by
    conv_lhs => rw [hS_eq]
    rw [Finset.sum_union hLJR, Finset.sum_union hLJ]
  have hJ_le : ∑ i ∈ J, gy i ≤ 1 := by
    have hcard : J.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b' hb'
      simp only [J, Finset.mem_filter] at ha hb'
      omega
    calc ∑ i ∈ J, gy i ≤ ∑ _i ∈ J, 1 := Finset.sum_le_sum (fun i _ => by dsimp [gy]; split_ifs <;> omega)
      _ = J.card := by simp
      _ ≤ 1 := hcard
  have hL_le : ∑ i ∈ L, gy i ≤ (∑ i ∈ L, Eb i) + (∑ i ∈ L, Ebm1 (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [L, S, Finset.mem_filter, Finset.mem_range] at hi
    have hidx : i + 1 + (b - 1) = i + b := by omega
    simp only [gy, Eb, Ebm1, burstDelete, show i + 1 < n - b by omega, show i + b < n by omega,
      show i + 1 + (b - 1) < n by omega, show i < p by omega, hi.2, ↓reduceDIte]
    have harg : (⟨i + 1 + (b - 1), by omega⟩ : Fin n) = ⟨i + b, by omega⟩ := by ext; dsimp; exact hidx
    rw [harg]
    split_ifs <;> simp_all
  have hR_le : ∑ i ∈ R, gy i ≤ (∑ i ∈ R, Eb (i + 1)) + (∑ i ∈ R, Ebm1 (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [R, S, Finset.mem_filter, Finset.mem_range] at hi
    have hidx1 : i + 1 + (b - 1) = i + b := by omega
    have hidx2 : i + 1 + b = i + b + 1 := by omega
    simp only [gy, Eb, Ebm1, burstDelete, show i + 1 < n - b by omega,
      show i + 1 + b < n by omega, show i + 1 + (b - 1) < n by omega,
      show ¬ (i < p) by omega, show ¬ (i + 1 < p) by omega, ↓reduceDIte]
    have harg1 : (⟨i + 1 + (b - 1), by omega⟩ : Fin n) = ⟨i + b, by omega⟩ := by ext; dsimp; exact hidx1
    rw [harg1]
    split_ifs <;> simp_all
  -- Disjointness for `Eb`: `L` (in `[0, p - 2]`) and `R.image (· + 1)` (in `[p + 1, n - b - 1]`)
  let R1 := R.image (· + 1)
  let L1 := L.image (· + 1)
  have hEb_sum : (∑ i ∈ L, Eb i) + (∑ i ∈ R, Eb (i + 1)) ≤ ∑ j ∈ Finset.range (n - b), Eb j := by
    have hR1 : ∑ i ∈ R, Eb (i + 1) = ∑ j ∈ R1, Eb j :=
      (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
    have hdisj : Disjoint L R1 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [L, R1, R, S, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj1 hj2
      rcases hj2 with ⟨i, ⟨_, hpi⟩, rfl⟩; omega
    have hsub : L ∪ R1 ⊆ Finset.range (n - b) := by
      intro j hj
      simp only [Finset.mem_union, L, R1, R, S, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image] at hj ⊢
      rcases hj with ⟨h1, _⟩ | ⟨i, ⟨h1, _⟩, rfl⟩ <;> omega
    rw [hR1, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  have hEbm1_sum : (∑ i ∈ L, Ebm1 (i + 1)) + (∑ i ∈ R, Ebm1 (i + 1)) ≤
      ∑ j ∈ Finset.range (n - (b - 1)), Ebm1 j := by
    have hL1 : ∑ i ∈ L, Ebm1 (i + 1) = ∑ j ∈ L1, Ebm1 j :=
      (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
    have hR1 : ∑ i ∈ R, Ebm1 (i + 1) = ∑ j ∈ R1, Ebm1 j :=
      (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
    have hdisj : Disjoint L1 R1 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [L1, R1, L, R, S, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj1 hj2
      rcases hj1 with ⟨i1, ⟨_, h1⟩, rfl⟩
      rcases hj2 with ⟨i2, ⟨_, h2⟩, heq⟩; omega
    have hsub : L1 ∪ R1 ⊆ Finset.range (n - (b - 1)) := by
      intro j hj
      simp only [Finset.mem_union, L1, R1, L, R, S, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image] at hj ⊢
      rcases hj with ⟨i, ⟨h1, _⟩, rfl⟩ | ⟨i, ⟨h1, _⟩, rfl⟩ <;> omega
    rw [hL1, hR1, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  change 1 + ∑ i ∈ S, gy i ≤ (1 + ∑ j ∈ Finset.range (n - b), Eb j) +
    (1 + ∑ j ∈ Finset.range (n - (b - 1)), Ebm1 j)
  rw [hsum_split]
  omega

/-- **Lemma 3 (Two-Length Run-Count Inequality, case `s = b - 1`).**
    For `2 ≤ b < n`, `x ∈ Σ_q^n`, and `y ∈ D_{b-1}(x)`, `R(y) ≤ d_b(x) + d_{b-1}(x)`. -/
theorem runCount_le_sum_burstBalls_bm1 {q b n : ℕ} (hb : 2 ≤ b) (hbn : b < n)
    (x : Word q n) {y : Word q (n - (b - 1))} (hy : y ∈ burstDelBall (b - 1) x) :
    runCount y ≤ dBallSize b x + dBallSize (b - 1) x := by
  rw [mem_burstDelBall (by omega)] at hy
  rcases hy with ⟨p, hp, rfl⟩
  rw [card_burstDelBall (by omega), card_burstDelBall (by omega),
    runCount_eq_one_add_distNeqCount_one, distNeqCount_eq_sum_range,
    distNeqCount_eq_sum_range, distNeqCount_eq_sum_range]
  let Eb : ℕ → ℕ := fun j =>
    if h : j + b < n then (if x ⟨j, by omega⟩ ≠ x ⟨j + b, h⟩ then 1 else 0) else 0
  let Ebm1 : ℕ → ℕ := fun j =>
    if h : j + (b - 1) < n then (if x ⟨j, by omega⟩ ≠ x ⟨j + (b - 1), h⟩ then 1 else 0) else 0
  let gy : ℕ → ℕ := fun i =>
    if h : i + 1 < n - (b - 1) then
      (if burstDelete (b - 1) x p hp ⟨i, by omega⟩ ≠ burstDelete (b - 1) x p hp ⟨i + 1, h⟩ then 1 else 0)
    else 0
  let S := Finset.range (n - (b - 1) - 1)
  let L := S.filter (fun i => i + 1 < p)
  let J := S.filter (fun i => i + 1 = p)
  let R := S.filter (fun i => p ≤ i)
  have hS_eq : S = L ∪ J ∪ R := by
    ext i
    simp only [S, L, J, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi
      by_cases h1 : p ≤ i
      · right; exact ⟨hi, h1⟩
      · left; by_cases h2 : i + 1 < p
        · left; exact ⟨hi, h2⟩
        · right; exact ⟨hi, by omega⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hLJ : Disjoint L J := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hLJR : Disjoint (L ∪ J) R := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  have hsum_split : ∑ i ∈ S, gy i = (∑ i ∈ L, gy i) + (∑ i ∈ J, gy i) + (∑ i ∈ R, gy i) := by
    conv_lhs => rw [hS_eq]
    rw [Finset.sum_union hLJR, Finset.sum_union hLJ]
  have hJ_le : ∑ i ∈ J, gy i ≤ 1 := by
    have hcard : J.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b' hb'
      simp only [J, Finset.mem_filter] at ha hb'
      omega
    calc ∑ i ∈ J, gy i ≤ ∑ _i ∈ J, 1 := Finset.sum_le_sum (fun i _ => by dsimp [gy]; split_ifs <;> omega)
      _ = J.card := by simp
      _ ≤ 1 := hcard
  have hL_le : ∑ i ∈ L, gy i ≤ (∑ i ∈ L, Eb i) + (∑ i ∈ L, Ebm1 (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [L, S, Finset.mem_filter, Finset.mem_range] at hi
    have hidx : i + 1 + (b - 1) = i + b := by omega
    simp only [gy, Eb, Ebm1, burstDelete, show i + 1 < n - (b - 1) by omega,
      show i + b < n by omega, show i + 1 + (b - 1) < n by omega,
      show i < p by omega, hi.2, ↓reduceDIte]
    have harg : (⟨i + 1 + (b - 1), by omega⟩ : Fin n) = ⟨i + b, by omega⟩ := by ext; dsimp; exact hidx
    rw [harg]
    split_ifs <;> simp_all
  have hR_le : ∑ i ∈ R, gy i ≤ (∑ i ∈ R, Eb i) + (∑ i ∈ R, Ebm1 i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [R, S, Finset.mem_filter, Finset.mem_range] at hi
    have hidx : i + 1 + (b - 1) = i + b := by omega
    simp only [gy, Eb, Ebm1, burstDelete, show i + 1 < n - (b - 1) by omega,
      show i + b < n by omega, show i + (b - 1) < n by omega,
      show ¬ (i < p) by omega, show ¬ (i + 1 < p) by omega, ↓reduceDIte]
    have harg : (⟨i + 1 + (b - 1), by omega⟩ : Fin n) = ⟨i + b, by omega⟩ := by ext; dsimp; exact hidx
    rw [harg]
    split_ifs <;> simp_all
  let L1 := L.image (· + 1)
  have hEb_sum : (∑ i ∈ L, Eb i) + (∑ i ∈ R, Eb i) ≤ ∑ j ∈ Finset.range (n - b), Eb j := by
    have hdisj : Disjoint L R := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hsub : L ∪ R ⊆ Finset.range (n - b) := by
      intro j hj
      simp only [Finset.mem_union, L, R, S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  have hEbm1_sum : (∑ i ∈ L, Ebm1 (i + 1)) + (∑ i ∈ R, Ebm1 i) ≤
      ∑ j ∈ Finset.range (n - (b - 1)), Ebm1 j := by
    have hL1 : ∑ i ∈ L, Ebm1 (i + 1) = ∑ j ∈ L1, Ebm1 j :=
      (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
    have hdisj : Disjoint L1 R := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [L1, L, R, S, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj1 hj2
      rcases hj1 with ⟨i1, ⟨_, h1⟩, rfl⟩; omega
    have hsub : L1 ∪ R ⊆ Finset.range (n - (b - 1)) := by
      intro j hj
      simp only [Finset.mem_union, L1, L, R, S, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image] at hj ⊢
      rcases hj with ⟨i, ⟨h1, _⟩, rfl⟩ | ⟨h1, _⟩ <;> omega
    rw [hL1, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  change 1 + ∑ i ∈ S, gy i ≤ (1 + ∑ j ∈ Finset.range (n - b), Eb j) +
    (1 + ∑ j ∈ Finset.range (n - (b - 1)), Ebm1 j)
  rw [hsum_split]
  omega

end Lemma3

section Theorem3

/-- Sum of `1 / R(y)` over all `y ∈ Σ_q^ℓ` equals `q (q^ℓ - 1) / ((q - 1) ℓ)`. -/
lemma sum_inv_runCount {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) :
    ∑ y : Word q ℓ, (1 : ℝ) / (runCount y : ℝ) =
      ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (((q : ℝ) ^ ℓ - 1) / (ℓ : ℝ)) := by
  have h1 := sum_inv_one_add_distNeqCount (q := q) (b := 1) (m := ℓ) hq le_rfl hℓ
  have hcongr : ∑ y : Word q ℓ, (1 : ℝ) / (runCount y : ℝ) =
      ∑ y : Word q ℓ, (1 : ℝ) / ((1 + distNeqCount 1 y : ℕ) : ℝ) := by
    rfl
  rw [hcongr, h1]
  have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
  rw [hℓ1, pow_one, pow_succ]
  have hq1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  field_simp [hq1_ne, hℓ_ne]

/-- **Theorem 3 (Two-Length Fractional-Cover Converse).**
    For `q ≥ 2`, `2 ≤ b < n`, and `a = n - b ≥ 1`,
    `B_{q,{b-1,b}}(n) ≤ (q / (q - 1)) * ((q^a - 1) / a + (q^{a+1} - 1) / (a + 1))`. -/
theorem twoLength_fractional_cover {q b n : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) (hbn : b < n) :
    let a := n - b
    (maxTwoLengthBurstCodeSize q b n : ℝ) ≤
      ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) *
        (((q : ℝ) ^ a - 1) / (a : ℝ) + ((q : ℝ) ^ (a + 1) - 1) / ((a + 1 : ℕ) : ℝ)) := by
  intro a
  obtain ⟨C, hC, hcard⟩ := exists_maxTwoLengthBurstCode q b n
  rw [← hcard]
  have hwt : ∀ x ∈ C,
      (1 : ℝ) ≤ (∑ y ∈ burstDelBall b x, (1 : ℝ) / (runCount y : ℝ)) +
                (∑ y ∈ burstDelBall (b - 1) x, (1 : ℝ) / (runCount y : ℝ)) := by
    intro x _
    let D : ℕ := dBallSize b x + dBallSize (b - 1) x
    have hD_pos : 0 < D := by
      dsimp [D]; rw [card_burstDelBall (by omega)]; omega
    have hle1 : ∑ y ∈ burstDelBall b x, (1 : ℝ) / (D : ℝ) ≤
        ∑ y ∈ burstDelBall b x, (1 : ℝ) / (runCount y : ℝ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hRy_pos : (0 : ℝ) < (runCount y : ℝ) := by unfold runCount; positivity
      have hRy_le : (runCount y : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast runCount_le_sum_burstBalls_b hb hbn x hy
      exact one_div_le_one_div_of_le hRy_pos hRy_le
    have hle2 : ∑ y ∈ burstDelBall (b - 1) x, (1 : ℝ) / (D : ℝ) ≤
        ∑ y ∈ burstDelBall (b - 1) x, (1 : ℝ) / (runCount y : ℝ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hRy_pos : (0 : ℝ) < (runCount y : ℝ) := by unfold runCount; positivity
      have hRy_le : (runCount y : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast runCount_le_sum_burstBalls_bm1 hb hbn x hy
      exact one_div_le_one_div_of_le hRy_pos hRy_le
    have hsum1 : (∑ _y ∈ burstDelBall b x, (1 : ℝ) / (D : ℝ)) +
        (∑ _y ∈ burstDelBall (b - 1) x, (1 : ℝ) / (D : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change (dBallSize b x : ℝ) * (1 / (D : ℝ)) + (dBallSize (b - 1) x : ℝ) * (1 / (D : ℝ)) = 1
      have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have hD_eq : (D : ℝ) = (dBallSize b x : ℝ) + (dBallSize (b - 1) x : ℝ) := by
        exact_mod_cast rfl
      rw [← add_mul, ← hD_eq]
      field_simp [hD_ne]
    linarith
  have hC_le : (C.card : ℝ) ≤
      (∑ y : Word q (n - b), (1 : ℝ) / (runCount y : ℝ)) +
      (∑ y : Word q (n - (b - 1)), (1 : ℝ) / (runCount y : ℝ)) := by
    calc (C.card : ℝ) = ∑ _x ∈ C, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ C, ((∑ y ∈ burstDelBall b x, (1 : ℝ) / (runCount y : ℝ)) +
                    (∑ y ∈ burstDelBall (b - 1) x, (1 : ℝ) / (runCount y : ℝ))) :=
          Finset.sum_le_sum hwt
      _ = (∑ x ∈ C, ∑ y ∈ burstDelBall b x, (1 : ℝ) / (runCount y : ℝ)) +
          (∑ x ∈ C, ∑ y ∈ burstDelBall (b - 1) x, (1 : ℝ) / (runCount y : ℝ)) :=
          Finset.sum_add_distrib
      _ = (∑ y ∈ C.biUnion (burstDelBall b), (1 : ℝ) / (runCount y : ℝ)) +
          (∑ y ∈ C.biUnion (burstDelBall (b - 1)), (1 : ℝ) / (runCount y : ℝ)) := by
          rw [Finset.sum_biUnion (fun x hx z hz hxz => hC.1 x hx z hz hxz),
              Finset.sum_biUnion (fun x hx z hz hxz => hC.2 x hx z hz hxz)]
      _ ≤ (∑ y : Word q (n - b), (1 : ℝ) / (runCount y : ℝ)) +
          (∑ y : Word q (n - (b - 1)), (1 : ℝ) / (runCount y : ℝ)) := by
          exact add_le_add
            (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
            (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
  have heq1 := sum_inv_runCount (q := q) (ℓ := n - b) hq (by omega)
  have heq2 := sum_inv_runCount (q := q) (ℓ := n - (b - 1)) hq (by omega)
  have ha1 : n - (b - 1) = a + 1 := by omega
  have heq2' : ∑ y : Word q (n - (b - 1)), (1 : ℝ) / (runCount y : ℝ) =
      ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (((q : ℝ) ^ (a + 1) - 1) / ((a + 1 : ℕ) : ℝ)) := by
    rw [heq2, ha1]
  rw [heq1, heq2', ← mul_add] at hC_le
  exact hC_le

/-- Binary specialization of Theorem 3: `B_{≤b}(n) ≤ B_{{b-1,b}}(n) < 6 * 2^{n-b} / (n - b)`. -/
theorem twoLength_binary_bound {b n : ℕ} (hb : 2 ≤ b) (hbn : b < n) :
    (maxVarBurstCodeSize 2 b n : ℝ) ≤ (maxTwoLengthBurstCodeSize 2 b n : ℝ) ∧
    (maxTwoLengthBurstCodeSize 2 b n : ℝ) < 6 * (2 : ℝ) ^ (n - b) / ((n - b : ℕ) : ℝ) := by
  constructor
  · exact_mod_cast maxVarBurstCodeSize_le_twoLength hb
  · have h := twoLength_fractional_cover (q := 2) (by omega) hb hbn
    dsimp only at h
    set a := n - b
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    have hlt1 : ((2 : ℝ) ^ a - 1) / (a : ℝ) < (2 : ℝ) ^ a / (a : ℝ) := by
      apply div_lt_div_of_pos_right _ ha_pos; linarith
    have hlt2 : ((2 : ℝ) ^ (a + 1) - 1) / ((a + 1 : ℕ) : ℝ) < (2 * (2 : ℝ) ^ a) / (a : ℝ) := by
      calc ((2 : ℝ) ^ (a + 1) - 1) / ((a + 1 : ℕ) : ℝ)
          < (2 : ℝ) ^ (a + 1) / ((a + 1 : ℕ) : ℝ) := by
            apply div_lt_div_of_pos_right _ ha1_pos; linarith
        _ ≤ (2 : ℝ) ^ (a + 1) / (a : ℝ) := by
            apply div_le_div_of_nonneg_left (by positivity) ha_pos
            exact_mod_cast (by omega : a ≤ a + 1)
        _ = (2 * (2 : ℝ) ^ a) / (a : ℝ) := by rw [pow_succ']
    have hq2 : ((2 : ℕ) : ℝ) / ((2 - 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hq2, Nat.cast_ofNat] at h
    have hring : 2 * ((2 : ℝ) ^ a / (a : ℝ) + 2 * (2 : ℝ) ^ a / (a : ℝ)) =
        6 * (2 : ℝ) ^ a / (a : ℝ) := by ring
    linarith

/-- Binary redundancy form of Theorem 3:
    `r_{≤b}(n) ≥ r_{{b-1,b}}(n) > b + log₂(n - b) - log₂ 6`. -/
theorem twoLength_binary_redundancy {b n : ℕ} (hb : 2 ≤ b) (hbn : b < n) :
    (b : ℝ) + Real.logb 2 ((n - b : ℕ) : ℝ) - Real.logb 2 6 < twoLengthBurstRedundancy 2 b n ∧
    twoLengthBurstRedundancy 2 b n ≤ varBurstRedundancy 2 b n := by
  refine ⟨?_, twoLengthBurstRedundancy_le_var (by omega) hb⟩
  unfold twoLengthBurstRedundancy
  rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]
  have hB_pos : (0 : ℝ) < (maxTwoLengthBurstCodeSize 2 b n : ℝ) := by
    exact_mod_cast maxTwoLengthBurstCodeSize_pos (by omega : 1 ≤ 2)
  have hlt := (twoLength_binary_bound hb hbn).2
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hB_pos hlt
  have ha_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - b)
  rw [Real.logb_div (by positivity) ha_pos.ne',
    Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_sub (by omega)] at hlog
  rw [Nat.cast_sub (by omega)]
  linarith

end Theorem3

section Corollary1

/-- **Corollary 1(1) (Exact-vs.-Variable Separation for `b < n ≤ 2b`).**
    For `b ≥ 2` and `b < n ≤ 2b`,
    `r_{≤b}(n) - r_b^{exact}(n) ≥ r_{{b-1,b}}(n) - r_b^{exact}(n) > log₂(n - b) - log₂ 6`. -/
theorem exact_vs_variable_separation_below {b n : ℕ} (hb : 2 ≤ b) (hlo : b < n) (hhi : n ≤ 2 * b) :
    Real.logb 2 ((n - b : ℕ) : ℝ) - Real.logb 2 6 <
      twoLengthBurstRedundancy 2 b n - exactBurstRedundancy 2 b n ∧
    twoLengthBurstRedundancy 2 b n - exactBurstRedundancy 2 b n ≤
      varBurstRedundancy 2 b n - exactBurstRedundancy 2 b n := by
  have hexact := exactBurst_short_regime_redundancy (q := 2) (by omega) (by omega) hhi
  rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hexact
  have htwo := twoLength_binary_redundancy hb hlo
  constructor <;> linarith

/-- **Corollary 1(2) (Exact-vs.-Variable Separation for `2b < n < 4b`, constant `log₂ 360`).** -/
theorem exact_vs_variable_separation_above_strict {b n : ℕ} (hb : 2 ≤ b) (hlo : 2 * b < n)
    (hhi : n < 4 * b) :
    Real.logb 2 (((n - b : ℕ) : ℝ) / ((1 + fourRowM b n : ℕ) : ℝ)) - Real.logb 2 360 <
      twoLengthBurstRedundancy 2 b n - exactBurstRedundancy 2 b n ∧
    twoLengthBurstRedundancy 2 b n - exactBurstRedundancy 2 b n ≤
      varBurstRedundancy 2 b n - exactBurstRedundancy 2 b n := by
  have htwo := twoLength_binary_redundancy (n := n) hb (by omega)
  -- Upper bound `exactBurstRedundancy 2 b n ≤ b + log₂(1 + m) + log₂ 60`
  have hsz := fourRow_size_bound (by omega) hlo (by omega)
  have hg2 : fourRowG b n = 2 := by simp [fourRowG, hhi]
  have h60 : 2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4)) ≤ 60 * (1 + fourRowM b n) := by
    rw [hg2]; omega
  have hB_pos : (0 : ℝ) < (maxExactBurstCodeSize 2 b n : ℝ) := by
    exact_mod_cast maxExactBurstCodeSize_pos (by omega : 1 ≤ 2)
  have hmul_nat : 2 ^ n ≤ 60 * (1 + fourRowM b n) * 2 ^ b * maxExactBurstCodeSize 2 b n := by
    have h1 : 2 ^ n = 2 ^ b * (2 ^ fourRowG b n * 2 ^ (n - b - fourRowG b n)) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [hg2]; omega
    rw [h1]
    calc 2 ^ b * (2 ^ fourRowG b n * 2 ^ (n - b - fourRowG b n))
        ≤ 2 ^ b * (2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4) * maxExactBurstCodeSize 2 b n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsz)
      _ = 2 ^ b * ((2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4))) * maxExactBurstCodeSize 2 b n) := by
          ring
      _ ≤ 2 ^ b * ((60 * (1 + fourRowM b n)) * maxExactBurstCodeSize 2 b n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h60)
      _ = 60 * (1 + fourRowM b n) * 2 ^ b * maxExactBurstCodeSize 2 b n := by ring
  have hmul_R : (2 : ℝ) ^ n ≤
      (60 : ℝ) * ((1 + fourRowM b n : ℕ) : ℝ) * (2 : ℝ) ^ b * (maxExactBurstCodeSize 2 b n : ℝ) := by
    exact_mod_cast hmul_nat
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmul_R
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by positivity) hB_pos.ne',
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hex_ub : exactBurstRedundancy 2 b n ≤
      (b : ℝ) + Real.logb 2 ((1 + fourRowM b n : ℕ) : ℝ) + Real.logb 2 60 := by
    unfold exactBurstRedundancy
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]
    linarith
  have h360 : Real.logb 2 360 = Real.logb 2 6 + Real.logb 2 60 := by
    have : (360 : ℝ) = 6 * 60 := by norm_num
    rw [this, Real.logb_mul (by norm_num) (by norm_num)]
  have hdiv : Real.logb 2 (((n - b : ℕ) : ℝ) / ((1 + fourRowM b n : ℕ) : ℝ)) =
      Real.logb 2 ((n - b : ℕ) : ℝ) - Real.logb 2 ((1 + fourRowM b n : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - b)
    have h2 : (0 : ℝ) < ((1 + fourRowM b n : ℕ) : ℝ) := by positivity
    exact Real.logb_div h1.ne' h2.ne'
  rw [hdiv, h360]
  constructor <;> linarith

/-- **Corollary 1(2) (Exact-vs.-Variable Separation for `2b < n ≤ 4b`, constant `log₂ 720`).** -/
theorem exact_vs_variable_separation_above {b n : ℕ} (hb : 2 ≤ b) (hlo : 2 * b < n)
    (hhi : n ≤ 4 * b) :
    Real.logb 2 (((n - b : ℕ) : ℝ) / ((1 + fourRowM b n : ℕ) : ℝ)) - Real.logb 2 720 <
      twoLengthBurstRedundancy 2 b n - exactBurstRedundancy 2 b n ∧
    twoLengthBurstRedundancy 2 b n - exactBurstRedundancy 2 b n ≤
      varBurstRedundancy 2 b n - exactBurstRedundancy 2 b n := by
  have htwo := twoLength_binary_redundancy (n := n) hb (by omega)
  have hsz := fourRow_size_bound (by omega) hlo hhi
  have h120 : 2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4)) ≤ 120 * (1 + fourRowM b n) := by
    unfold fourRowG; split_ifs <;> omega
  have hB_pos : (0 : ℝ) < (maxExactBurstCodeSize 2 b n : ℝ) := by
    exact_mod_cast maxExactBurstCodeSize_pos (by omega : 1 ≤ 2)
  have hmul_nat : 2 ^ n ≤ 120 * (1 + fourRowM b n) * 2 ^ b * maxExactBurstCodeSize 2 b n := by
    have hg_le : b + fourRowG b n ≤ n := by unfold fourRowG; split_ifs <;> omega
    have h1 : 2 ^ n = 2 ^ b * (2 ^ fourRowG b n * 2 ^ (n - b - fourRowG b n)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h1]
    calc 2 ^ b * (2 ^ fourRowG b n * 2 ^ (n - b - fourRowG b n))
        ≤ 2 ^ b * (2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4) * maxExactBurstCodeSize 2 b n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsz)
      _ = 2 ^ b * ((2 ^ fourRowG b n * (3 * (5 * fourRowM b n + 4))) * maxExactBurstCodeSize 2 b n) := by
          ring
      _ ≤ 2 ^ b * ((120 * (1 + fourRowM b n)) * maxExactBurstCodeSize 2 b n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h120)
      _ = 120 * (1 + fourRowM b n) * 2 ^ b * maxExactBurstCodeSize 2 b n := by ring
  have hmul_R : (2 : ℝ) ^ n ≤
      (120 : ℝ) * ((1 + fourRowM b n : ℕ) : ℝ) * (2 : ℝ) ^ b * (maxExactBurstCodeSize 2 b n : ℝ) := by
    exact_mod_cast hmul_nat
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmul_R
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by positivity) hB_pos.ne',
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hex_ub : exactBurstRedundancy 2 b n ≤
      (b : ℝ) + Real.logb 2 ((1 + fourRowM b n : ℕ) : ℝ) + Real.logb 2 120 := by
    unfold exactBurstRedundancy
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]
    linarith
  have h720 : Real.logb 2 720 = Real.logb 2 6 + Real.logb 2 120 := by
    have : (720 : ℝ) = 6 * 120 := by norm_num
    rw [this, Real.logb_mul (by norm_num) (by norm_num)]
  have hdiv : Real.logb 2 (((n - b : ℕ) : ℝ) / ((1 + fourRowM b n : ℕ) : ℝ)) =
      Real.logb 2 ((n - b : ℕ) : ℝ) - Real.logb 2 ((1 + fourRowM b n : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - b)
    have h2 : (0 : ℝ) < ((1 + fourRowM b n : ℕ) : ℝ) := by positivity
    exact Real.logb_div h1.ne' h2.ne'
  rw [hdiv, h720]
  constructor <;> linarith

end Corollary1

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
