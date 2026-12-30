import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPAndComputability

/-! # Dimensions and mesh complexity of the Bernstein linear program -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- The decision variables are the coefficients in the tensor Bernstein basis. -/
def bernsteinLPNumVars {k l : ℕ} {A0 M0 ε : ℝ} (p : BernsteinLPParams k l A0 M0 ε) : ℕ :=
  Fintype.card (Fin ((k - 1) + (l - 1)) → Fin (p.n + 1))

/-- Rows of the LP, counting both box inequalities and every grid inequality. -/
noncomputable def bernsteinLPNumRows {k l : ℕ} {A0 M0 ε : ℝ}
    (p : BernsteinLPParams k l A0 M0 ε) : ℕ :=
  2 * bernsteinLPNumVars p + (simplexGrid k l p.N).card *
    (1 + (dirGrid (k - 1) p.J).card + (dirGrid (l - 1) p.J).card)

theorem bernsteinLPNumVars_eq {k l : ℕ} {A0 M0 ε : ℝ}
    (p : BernsteinLPParams k l A0 M0 ε) :
    bernsteinLPNumVars p = (p.n + 1) ^ ((k - 1) + (l - 1)) := by
  simp [bernsteinLPNumVars]

/-- The boundary grid is covered by its coordinate faces. -/
theorem dirGrid_card_le_faces (b J : ℕ) :
    (dirGrid b J).card ≤ 2 * b * (2 * J + 1) ^ (b - 1) := by
  classical
  cases b with
  | zero =>
    simp [dirGrid]
  | succ b =>
    let face : (Fin (b + 1) × Bool × (Fin b → Fin (2 * J + 1))) →
        (Fin (b + 1) → Fin (2 * J + 1)) :=
      fun ⟨i, side, m⟩ => i.insertNth (if side then ⟨2 * J, by omega⟩ else 0) m
    have hcover :
        (Finset.univ.filter fun m : Fin (b + 1) → Fin (2 * J + 1) =>
          ∃ i : Fin (b + 1), (m i).1 = 0 ∨ (m i).1 = 2 * J) ⊆ Finset.univ.image face := by
      intro m hm
      obtain ⟨i, hi | hi⟩ := (Finset.mem_filter.mp hm).2
      · refine Finset.mem_image.mpr ⟨⟨i, false, i.removeNth m⟩, Finset.mem_univ _, ?_⟩
        have he : m i = 0 := Fin.ext hi
        exact (Fin.eq_insertNth_iff.mpr ⟨he, rfl⟩).symm
      · refine Finset.mem_image.mpr ⟨⟨i, true, i.removeNth m⟩, Finset.mem_univ _, ?_⟩
        have he : m i = ⟨2 * J, by omega⟩ := Fin.ext hi
        exact (Fin.eq_insertNth_iff.mpr ⟨he, rfl⟩).symm
    unfold dirGrid
    calc
      _ ≤ _ := Finset.card_image_le
      _ ≤ (Finset.univ.image face).card := Finset.card_le_card hcover
      _ ≤ (Finset.univ : Finset (Fin (b + 1) × Bool × (Fin b → Fin (2 * J + 1)))).card :=
        Finset.card_image_le
      _ = _ := by simp [Nat.mul_comm 2, Nat.mul_assoc]

theorem bernsteinLPNumRows_le {k l : ℕ} {A0 M0 ε : ℝ}
    (p : BernsteinLPParams k l A0 M0 ε) :
    bernsteinLPNumRows p ≤ 2 * bernsteinLPNumVars p +
      (p.N + 1) ^ ((k - 1) + (l - 1)) *
        (1 + 2 * ((k - 1) + (l - 1)) * (2 * p.J + 1) ^ (((k - 1) + (l - 1)) - 1)) := by
  let a := k - 1
  let b := l - 1
  have hpowerA : (2 * p.J + 1) ^ (a - 1) ≤ (2 * p.J + 1) ^ (a + b - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpowerB : (2 * p.J + 1) ^ (b - 1) ≤ (2 * p.J + 1) ^ (a + b - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hA := (dirGrid_card_le_faces a p.J).trans (Nat.mul_le_mul_left (2 * a) hpowerA)
  have hB := (dirGrid_card_le_faces b p.J).trans (Nat.mul_le_mul_left (2 * b) hpowerB)
  unfold bernsteinLPNumRows
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul (simplexGrid_card_le k l p.N)
  change 1 + (dirGrid a p.J).card + (dirGrid b p.J).card ≤
    1 + 2 * (a + b) * (2 * p.J + 1) ^ (a + b - 1)
  rw [Nat.mul_add, Nat.add_mul]
  omega

private theorem ceil_le_add_one {x : ℝ} (hx : 0 ≤ x) : (Nat.ceil x : ℝ) ≤ x + 1 :=
  (Nat.ceil_lt_add_one hx).le

private theorem power_bound {x C q : ℝ} (hx : 0 ≤ x) {a b : ℕ} (h : x ≤ C * q ^ a) :
    x ^ b ≤ C ^ b * q ^ (a * b) := by
  calc
    x ^ b ≤ (C * q ^ a) ^ b := pow_le_pow_left₀ hx h _
    _ = C ^ b * q ^ (a * b) := by rw [mul_pow, pow_mul]

private theorem scaled_add_one {x A K y : ℝ} (hx : x ≤ A * y) (hy : 1 ≤ y)
    (hK : A + 1 ≤ K) : x + 1 ≤ K * y := by
  calc
    x + 1 ≤ A * y + y := add_le_add hx hy
    _ = (A + 1) * y := by ring
    _ ≤ K * y := mul_le_mul_of_nonneg_right hK (zero_le_one.trans hy)

private def bernsteinMeshFormulas {k l : ℕ} {A0 M0 ε : ℝ}
    (p : BernsteinLPParams k l A0 M0 ε) : Prop :=
  let d : ℝ := ((k - 1) + (l - 1) : ℕ)
  let kl : ℝ := (k + l : ℕ)
  let U := M0 + 1
  let α := ε / (16 * (d + 1))
  let ρ := p.η / (4 * (d + 1) ^ 2)
  let B₀ := M0 * 46 ^ 3 * ρ ^ (-3 : ℤ)
  let τ := min (ε / 16) (α / (2 * d))
  p.η = min (1 / 4 : ℝ) (ε ^ 2 / (1024 * kl * (A0 + 8) ^ 2)) ∧
    p.n = max 2 (Nat.ceil ((3 * B₀ * (d + 1) / τ) ^ 2)) ∧
    p.N = max 1 (max (Nat.ceil (32 * U * (p.n : ℝ) * d / ε))
      (max (Nat.ceil (1 / (2 * p.η))) (Nat.ceil (32 * U * (p.n : ℝ) ^ 3 * d ^ 3 / α)))) ∧
    p.J = max 1 (Nat.ceil (32 * U * (p.n : ℝ) ^ 2 * d ^ 2 / α))

private theorem monomial_step (a b c e q : ℝ) (n : ℕ) :
    a * (b * q ^ n) * c * (e * q) = (a * b * c * e) * q ^ (n + 1) := by
  rw [pow_succ]
  ring

set_option maxHeartbeats 600000 in
private theorem meshFormulas_degree {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ Cη Cn : ℝ, 0 < Cη ∧ 0 < Cn ∧
      ∀ {A0 ε : ℝ} (_hA0 : 0 ≤ A0) (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
        (p : BernsteinLPParams k l A0 M0 ε), bernsteinMeshFormulas p →
        let q := (A0 + 8) / ε
        1 / p.η ≤ Cη * q ^ 2 ∧ (p.n : ℝ) ≤ Cn * q ^ 14 := by
  let d : ℝ := ((k - 1) + (l - 1) : ℕ)
  let kl : ℝ := (k + l : ℕ)
  have hd_pos : 0 < d := by
    dsimp only [d]
    exact_mod_cast (show 0 < (k - 1) + (l - 1) by omega)
  have hkl_pos : 0 < kl := by dsimp only [kl]; exact_mod_cast (show 0 < k + l by omega)
  let Cη : ℝ := 4 + 1024 * kl
  let Cρ := 4 * (d + 1) ^ 2 * Cη
  let C₀ := M0 * 46 ^ 3 * Cρ ^ 3
  let Cτ := 16 + 32 * (d + 1) * d
  let Cn := (3 * C₀ * (d + 1) * Cτ) ^ 2 + 3
  let Cα := 16 * (d + 1)
  refine ⟨Cη, Cn, by positivity, by positivity, ?_⟩
  intro A0 ε hA0 hε hε₁ p hform
  let α := ε / (16 * (d + 1))
  rcases hform with ⟨heta_formula, hn_formula, _, _⟩
  let q := (A0 + 8) / ε
  let ρ := p.η / (4 * (d + 1) ^ 2)
  let B₀ := M0 * 46 ^ 3 * ρ ^ (-3 : ℤ)
  let τ := min (ε / 16) (α / (2 * d))
  change 1 / p.η ≤ Cη * q ^ 2 ∧ (p.n : ℝ) ≤ Cn * q ^ 14
  change p.n = max 2 (Nat.ceil ((3 * B₀ * (d + 1) / τ) ^ 2)) at hn_formula
  have hq : 1 ≤ q := (le_div_iff₀ hε).mpr (by linarith only [hA0, hε₁])
  have hq_nonneg : 0 ≤ q := zero_le_one.trans hq
  have hqone (i : ℕ) : 1 ≤ q ^ i := one_le_pow₀ hq
  have hinv : 1 / ε ≤ q := div_le_div_of_nonneg_right (by linarith only [hA0]) hε.le
  have hα : 0 < α := by positivity
  have hηpos : 0 < p.η := p.hη_pos
  have hρ : 0 < ρ := by positivity
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hη : 1 / p.η ≤ Cη * q ^ 2 := by
    rw [heta_formula]
    by_cases h : (1 / 4 : ℝ) ≤ ε ^ 2 / (1024 * kl * (A0 + 8) ^ 2)
    · rw [min_eq_left h]
      norm_num only [one_div_div, div_one]
      exact (show 4 ≤ Cη by dsimp only [Cη]; exact le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (hqone 2))
    · rw [min_eq_right (le_of_not_ge h)]
      have heq : 1 / (ε ^ 2 / (1024 * kl * (A0 + 8) ^ 2)) = (1024 * kl) * q ^ 2 := by
        dsimp only [q]
        field_simp [hε.ne', show A0 + 8 ≠ 0 by linarith only [hA0], hkl_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (by dsimp only [Cη]; exact le_add_of_nonneg_left (by norm_num)) (pow_nonneg hq_nonneg _)
  have hρinv : 1 / ρ ≤ Cρ * q ^ 2 := by
    have heq : 1 / ρ = (4 * (d + 1) ^ 2) * (1 / p.η) := by
      dsimp only [ρ]
      field_simp [hηpos.ne', show d + 1 ≠ 0 by linarith only [hd_pos]]
    rw [heq]
    calc
      _ ≤ (4 * (d + 1) ^ 2) * (Cη * q ^ 2) := mul_le_mul_of_nonneg_left hη (by positivity)
      _ = Cρ * q ^ 2 := by dsimp only [Cρ]; ring
  have hB : B₀ ≤ C₀ * q ^ 6 := by
    have hpow := power_bound (a := 2) (b := 3) (by positivity : 0 ≤ 1 / ρ) hρinv
    calc
      B₀ = (M0 * 46 ^ 3) * (1 / ρ) ^ 3 := by simp [B₀, zpow_neg, one_div, inv_pow]
      _ ≤ (M0 * 46 ^ 3) * (Cρ ^ 3 * q ^ 6) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C₀ * q ^ 6 := by dsimp only [C₀]; ring
  have hαinv : 1 / α ≤ Cα * q := by
    have heq : 1 / α = Cα * (1 / ε) := by
      dsimp only [α, Cα]; field_simp [hε.ne', show d + 1 ≠ 0 by linarith only [hd_pos]]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hτinv : 1 / τ ≤ Cτ * q := by
    dsimp only [τ]
    by_cases h : ε / 16 ≤ α / (2 * d)
    · rw [min_eq_left h]
      have heq : 1 / (ε / 16) = 16 * (1 / ε) := by field_simp [hε.ne']
      rw [heq]
      calc
        _ ≤ 16 * q := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ ≤ Cτ * q := mul_le_mul_of_nonneg_right
          (by dsimp only [Cτ]; exact le_add_of_nonneg_right (by positivity)) hq_nonneg
    · rw [min_eq_right (le_of_not_ge h)]
      have heq : 1 / (α / (2 * d)) = 2 * d * (1 / α) := by
        field_simp [hα.ne', hd_pos.ne']
      rw [heq]
      calc
        _ ≤ 2 * d * (Cα * q) := mul_le_mul_of_nonneg_left hαinv (by positivity)
        _ = (32 * (d + 1) * d) * q := by dsimp only [Cα]; ring
        _ ≤ Cτ * q := mul_le_mul_of_nonneg_right
          (by dsimp only [Cτ]; exact le_add_of_nonneg_left (by norm_num)) hq_nonneg
  have hn : (p.n : ℝ) ≤ Cn * q ^ 14 := by
    have hs : 3 * B₀ * (d + 1) / τ ≤ (3 * C₀ * (d + 1) * Cτ) * q ^ 7 := by
      rw [div_eq_mul_one_div]
      calc
        _ ≤ 3 * (C₀ * q ^ 6) * (d + 1) * (Cτ * q) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num))
            (by positivity)) hτinv (by positivity) (by positivity)
        _ = _ := monomial_step 3 C₀ (d + 1) Cτ q 6
    have hsq := power_bound (a := 7) (b := 2) (by positivity) hs
    rw [hn_formula, Nat.cast_max, max_le_iff]
    constructor
    · have hC : 2 ≤ Cn := by dsimp only [Cn]; linarith only [sq_nonneg (3 * C₀ * (d + 1) * Cτ)]
      norm_num only [Nat.cast_ofNat]
      exact hC.trans (le_mul_of_one_le_right (by positivity) (hqone 14))
    · exact (ceil_le_add_one (sq_nonneg _)).trans
        (scaled_add_one hsq (hqone 14) (by dsimp only [Cn]; linarith only))
  exact ⟨hη, hn⟩

set_option maxHeartbeats 500000 in
private theorem meshFormulas_polynomial {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ Cη Cn CN CJ : ℝ, 0 < Cη ∧ 0 < Cn ∧ 0 < CN ∧ 0 < CJ ∧
      ∀ {A0 ε : ℝ} (_hA0 : 0 ≤ A0) (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
        (p : BernsteinLPParams k l A0 M0 ε), bernsteinMeshFormulas p →
        let q := (A0 + 8) / ε
        1 / p.η ≤ Cη * q ^ 2 ∧ (p.n : ℝ) ≤ Cn * q ^ 14 ∧
          (p.N : ℝ) ≤ CN * q ^ 43 ∧ (p.J : ℝ) ≤ CJ * q ^ 29 := by
  obtain ⟨Cη, Cn, hCη, hCn, hdegree⟩ := meshFormulas_degree hk hl hd M0 hM0
  let d : ℝ := ((k - 1) + (l - 1) : ℕ)
  let U := M0 + 1
  have hd_pos : 0 < d := by
    dsimp only [d]
    exact_mod_cast (show 0 < (k - 1) + (l - 1) by omega)
  let Cα := 16 * (d + 1)
  let CN := 4 + 32 * U * Cn * d + Cη + 32 * U * Cn ^ 3 * d ^ 3 * Cα
  let CJ := 2 + 32 * U * Cn ^ 2 * d ^ 2 * Cα
  refine ⟨Cη, Cn, CN, CJ, hCη, hCn, by positivity, by positivity, ?_⟩
  intro A0 ε hA0 hε hε₁ p hform
  obtain ⟨hη, hn⟩ := hdegree hA0 hε hε₁ p hform
  rcases hform with ⟨_, _, hN_formula, hJ_formula⟩
  let q := (A0 + 8) / ε
  let α := ε / (16 * (d + 1))
  have hq : 1 ≤ q := (le_div_iff₀ hε).mpr (by linarith only [hA0, hε₁])
  have hq_nonneg : 0 ≤ q := zero_le_one.trans hq
  have hpowers (i j : ℕ) (hij : i ≤ j) : q ^ i ≤ q ^ j := pow_le_pow_right₀ hq hij
  have hqone (i : ℕ) : 1 ≤ q ^ i := one_le_pow₀ hq
  have hinv : 1 / ε ≤ q := div_le_div_of_nonneg_right (by linarith only [hA0]) hε.le
  have hα : 0 < α := by positivity
  have hηpos : 0 < p.η := p.hη_pos
  have hαinv : 1 / α ≤ Cα * q := by
    have heq : 1 / α = Cα * (1 / ε) := by
      dsimp only [α, Cα]; field_simp [hε.ne', show d + 1 ≠ 0 by linarith only [hd_pos]]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  change 1 / p.η ≤ Cη * q ^ 2 ∧ (p.n : ℝ) ≤ Cn * q ^ 14 ∧
    (p.N : ℝ) ≤ CN * q ^ 43 ∧ (p.J : ℝ) ≤ CJ * q ^ 29
  have hn₃ := power_bound (a := 14) (b := 3) (Nat.cast_nonneg p.n) hn
  have hn₂ := power_bound (a := 14) (b := 2) (Nat.cast_nonneg p.n) hn
  have hN₁ : 32 * U * (p.n : ℝ) * d / ε ≤ (32 * U * Cn * d) * q ^ 43 := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ 32 * U * (Cn * q ^ 14) * d * q :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity))
          hd_pos.le) hinv (by positivity) (by positivity)
      _ = (32 * U * Cn * d) * q ^ 15 := by
        simpa only [one_mul, mul_one] using monomial_step (32 * U) Cn d 1 q 14
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpowers 15 43 (by decide)) (by positivity)
  have hN₂ : 1 / (2 * p.η) ≤ Cη * q ^ 43 := by
    have heq : 1 / (2 * p.η) = (1 / 2) * (1 / p.η) := by field_simp [hηpos.ne']
    rw [heq]
    calc
      _ ≤ 1 * (Cη * q ^ 2) := mul_le_mul (by norm_num) hη (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hpowers 2 43 (by decide)) (by positivity)
  have hN₃ : 32 * U * (p.n : ℝ) ^ 3 * d ^ 3 / α ≤
      (32 * U * Cn ^ 3 * d ^ 3 * Cα) * q ^ 43 := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ 32 * U * (Cn ^ 3 * q ^ 42) * d ^ 3 * (Cα * q) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₃ (by positivity))
          (by positivity)) hαinv (by positivity) (by positivity)
      _ = _ := monomial_step (32 * U) (Cn ^ 3) (d ^ 3) Cα q 42
  have hJ₁ : 32 * U * (p.n : ℝ) ^ 2 * d ^ 2 / α ≤
      (32 * U * Cn ^ 2 * d ^ 2 * Cα) * q ^ 29 := by
    rw [div_eq_mul_one_div]
    calc
      _ ≤ 32 * U * (Cn ^ 2 * q ^ 28) * d ^ 2 * (Cα * q) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₂ (by positivity))
          (by positivity)) hαinv (by positivity) (by positivity)
      _ = _ := monomial_step (32 * U) (Cn ^ 2) (d ^ 2) Cα q 28
  refine ⟨hη, hn, ?_, ?_⟩
  · rw [hN_formula]
    simp only [Nat.cast_max, Nat.cast_one, max_le_iff]
    have ha : 0 ≤ 32 * U * Cn * d := by positivity
    have hb : 0 ≤ Cη := by positivity
    have hc : 0 ≤ 32 * U * Cn ^ 3 * d ^ 3 * Cα := by positivity
    have hCN : 1 ≤ CN := by dsimp only [CN]; linarith only [ha, hb, hc]
    refine ⟨(hqone 43).trans (le_mul_of_one_le_left (pow_nonneg hq_nonneg _) hCN), ?_, ?_, ?_⟩
    · exact (ceil_le_add_one (by positivity)).trans
        (scaled_add_one hN₁ (hqone 43) (by dsimp only [CN]; linarith only [hb, hc]))
    · exact (ceil_le_add_one (by positivity)).trans
        (scaled_add_one hN₂ (hqone 43) (by dsimp only [CN]; linarith only [ha, hc]))
    · exact (ceil_le_add_one (by positivity)).trans
        (scaled_add_one hN₃ (hqone 43) (by dsimp only [CN]; linarith only [ha, hb]))
  · rw [hJ_formula]
    simp only [Nat.cast_max, Nat.cast_one, max_le_iff]
    have hc : 0 ≤ 32 * U * Cn ^ 2 * d ^ 2 * Cα := by positivity
    have hCJ : 1 ≤ CJ := by dsimp only [CJ]; linarith only [hc]
    exact ⟨(hqone 29).trans (le_mul_of_one_le_left (pow_nonneg hq_nonneg _) hCJ),
      (ceil_le_add_one (by positivity)).trans
        (scaled_add_one hJ₁ (hqone 29) (by dsimp only [CJ]; linarith only))⟩


/-- The explicit parameters used by the LP have degrees 2, 14, 43 and 29 in
`(A0 + 8) / ε`, with constants depending only on the alphabets and `M0`. -/
theorem mkBernsteinLPParams_polynomial {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ Cη Cn CN CJ : ℝ, 0 < Cη ∧ 0 < Cn ∧ 0 < CN ∧ 0 < CJ ∧
      ∀ {A0 ε : ℝ} (hA0 : 0 ≤ A0) (hε : 0 < ε) (hε₁ : ε ≤ 1),
        let p := mkBernsteinLPParams hk hl hd hε hε₁ hM0 hA0
        let q := (A0 + 8) / ε
        1 / p.η ≤ Cη * q ^ 2 ∧ (p.n : ℝ) ≤ Cn * q ^ 14 ∧
          (p.N : ℝ) ≤ CN * q ^ 43 ∧ (p.J : ℝ) ≤ CJ * q ^ 29 := by
  obtain ⟨Cη, Cn, CN, CJ, hη, hn, hN, hJ, h⟩ := meshFormulas_polynomial hk hl hd M0 hM0
  exact ⟨Cη, Cn, CN, CJ, hη, hn, hN, hJ, fun hA0 hε hε₁ =>
    h hA0 hε hε₁ (mkBernsteinLPParams hk hl hd hε hε₁ hM0 hA0) ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Polynomial bounds on the actual numbers of columns and rows; box bounds are included. -/
theorem mkBernsteinLPParams_size_bound {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A0 ε : ℝ} (hA0 : 0 ≤ A0) (hε : 0 < ε) (hε₁ : ε ≤ 1),
      let p := mkBernsteinLPParams hk hl hd hε hε₁ hM0 hA0
      let d := (k - 1) + (l - 1)
      let S := C * ((A0 + 8) / ε) ^ 43
      (p.n : ℝ) + 1 ≤ S ∧ (p.N : ℝ) + 1 ≤ S ∧ 2 * (p.J : ℝ) + 1 ≤ S ∧
      (bernsteinLPNumVars p : ℝ) ≤ S ^ d ∧
      (bernsteinLPNumRows p : ℝ) ≤ 2 * S ^ d + S ^ d * (1 + 2 * (d : ℝ) * S ^ (d - 1)) := by
  obtain ⟨_, Cn, CN, CJ, _, hCn, hCN, hCJ, hparameters⟩ :=
    mkBernsteinLPParams_polynomial hk hl hd M0 hM0
  let C := 1 + Cn + CN + 2 * CJ
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCn, hCN, hCJ]
  refine ⟨C, hC, ?_⟩
  intro A0 ε hA0 hε hε₁
  let p := mkBernsteinLPParams hk hl hd hε hε₁ hM0 hA0
  let d := (k - 1) + (l - 1)
  let q := (A0 + 8) / ε
  let S := C * q ^ 43
  have hq : 1 ≤ q := (le_div_iff₀ hε).mpr (by linarith only [hA0, hε₁])
  have hq43 : 1 ≤ q ^ 43 := one_le_pow₀ hq
  obtain ⟨_, hn, hN, hJ⟩ := hparameters hA0 hε hε₁
  have hn' : (p.n : ℝ) + 1 ≤ S :=
    scaled_add_one (hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) hCn.le))
      hq43 (by dsimp only [C]; linarith only [hCN, hCJ])
  have hN' : (p.N : ℝ) + 1 ≤ S := scaled_add_one hN hq43
    (by dsimp only [C]; linarith only [hCn, hCJ])
  have hJ' : 2 * (p.J : ℝ) + 1 ≤ S := by
    refine scaled_add_one (A := 2 * CJ) ?_ hq43 (by dsimp only [C]; linarith only [hCn, hCN])
    calc
      _ ≤ 2 * (CJ * q ^ 29) := by gcongr
      _ = (2 * CJ) * q ^ 29 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity)
  change (p.n : ℝ) + 1 ≤ S ∧ (p.N : ℝ) + 1 ≤ S ∧ 2 * (p.J : ℝ) + 1 ≤ S ∧
    (bernsteinLPNumVars p : ℝ) ≤ S ^ d ∧
    (bernsteinLPNumRows p : ℝ) ≤ 2 * S ^ d + S ^ d * (1 + 2 * (d : ℝ) * S ^ (d - 1))
  have hvars : (bernsteinLPNumVars p : ℝ) ≤ S ^ d := by
    rw [bernsteinLPNumVars_eq]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hn' _
  refine ⟨hn', hN', hJ', hvars, ?_⟩
  have hrows : (bernsteinLPNumRows p : ℝ) ≤ 2 * (bernsteinLPNumVars p : ℝ) +
      ((p.N : ℝ) + 1) ^ d * (1 + 2 * (d : ℝ) * (2 * (p.J : ℝ) + 1) ^ (d - 1)) := by
    exact_mod_cast bernsteinLPNumRows_le p
  refine hrows.trans ?_
  gcongr

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
