import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeShellBounds
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellCoordinates
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellCounting
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellRadial

/-! Finite shell partitions, rectangle mass, and logarithmic factors for the cone estimate. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The saddle rectangle mass times its cap power is at least the
pair-energy exponential times an explicit polynomial prefactor. -/
theorem gaussian_shell_saddle_mass_times_cap {n : ℕ} (hn : 1 ≤ n)
    {P x : ℝ} (hP : 0 < P) (hx : 0 ≤ x) (hx₂ : x ≤ 2) :
    let b := Real.sqrt P
    let β := Real.sqrt (1 + P / 4)
    let y := b * (1 - x / 2)
    let H := 1 + P / 4 * (x * (2 - x))
    let r := Real.sqrt H
    let s := Real.sqrt (n : ℝ)
    let A := Icc (s * y - s⁻¹) (s * y)
    let B : Set (Ioi (0 : ℝ)) := {u | s * r ≤ u.val ∧ u.val ≤ s * (r + 1 / (n : ℝ))}
    let ν := gaussianPolarRadiusMeasure n
    let μ := (gaussianReal (s * b) 1).prod ((ν univ)⁻¹ • ν)
    let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b - 1 / 2) *
      (Real.exp (-β - 1 / 2) / (5 * β))
    C / ((n : ℝ) * s) * Real.exp (-(n : ℝ) * P * x / 4) ≤
      μ.real (A ×ˢ B) * (1 / H) ^ (((n : ℝ) - 1) / 2) := by
  intro b β y H r s A B ν μ C
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hNr : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hs : 0 < s := Real.sqrt_pos.mpr hNr
  have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hy : 0 ≤ y := mul_nonneg hb (by linarith only [hx₂])
  have hyb : y ≤ b := mul_le_of_le_one_right hb (by linarith only [hx])
  have hSlo : 0 ≤ x * (2 - x) := mul_nonneg hx (sub_nonneg.mpr hx₂)
  have hShi : x * (2 - x) ≤ 1 := by nlinarith only [sq_nonneg (x - 1)]
  have hHlo : 1 ≤ H := le_add_of_nonneg_right (mul_nonneg (by positivity) hSlo)
  have hHhi : H ≤ 1 + P / 4 := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hShi (show 0 ≤ P / 4 by positivity)]
  have hr : 1 ≤ r := by simpa only [r, Real.sqrt_one] using Real.sqrt_le_sqrt hHlo
  have hrβ : r ≤ β := Real.sqrt_le_sqrt hHhi
  have hRsq : r ^ 2 = H := Real.sq_sqrt (zero_le_one.trans hHlo)
  let E := Real.exp (-(n : ℝ) * (b - y) ^ 2 / 2)
  let F := Real.exp (-(n : ℝ) * (H - 1 - Real.log H) / 2)
  let C₁ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b - 1 / 2) / s
  let C₂ := Real.exp (-β - 1 / 2) / (5 * β * (n : ℝ))
  have hAx : C₁ * E ≤ (gaussianReal (s * b) 1).real A := by
    have h := gaussian_axial_rectangle_lower hnR hy hyb
    change (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(n : ℝ) * (b - y) ^ 2 / 2 - b - 1 / 2) / s ≤ _ at h
    rw [show -(n : ℝ) * (b - y) ^ 2 / 2 - b - 1 / 2 =
      (-b - 1 / 2) + (-(n : ℝ) * (b - y) ^ 2 / 2) by ring, Real.exp_add] at h
    convert h using 1
    unfold C₁ E
    ring
  have hRad : C₂ * F ≤ ((ν univ)⁻¹ • ν).real B := by
    have h := gaussian_polar_radius_window_lower hn hr hrβ
    simpa only [C₂, F, ν, B, s, hRsq] using h
  have hPair : C₁ * E * (C₂ * F) ≤ μ.real (A ×ˢ B) := by
    change C₁ * E * (C₂ * F) ≤
      ((gaussianReal (s * b) 1).prod ((ν univ)⁻¹ • ν)).real (A ×ˢ B)
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_le_mul hAx hRad (by positivity) measureReal_nonneg
  let T := (1 / H) ^ (((n : ℝ) - 1) / 2)
  have hT : 0 ≤ T := Real.rpow_nonneg (one_div_nonneg.mpr (zero_le_one.trans hHlo)) _
  have hSaddle : Real.exp (-(n : ℝ) * P * x / 4) ≤ E * F * T :=
    gaussian_shell_saddle_product_le (n := n) hP hx hx₂
  have hCeq : C / ((n : ℝ) * s) = C₁ * C₂ := by
    unfold C C₁ C₂
    field_simp [hs.ne', hNr.ne', hβ.ne'] <;> ring
  change C / ((n : ℝ) * s) * Real.exp (-(n : ℝ) * P * x / 4) ≤ μ.real (A ×ˢ B) * T
  rw [hCeq]
  calc
    _ ≤ C₁ * C₂ * (E * F * T) := mul_le_mul_of_nonneg_left hSaddle (by positivity)
    _ = (C₁ * E * (C₂ * F)) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hPair hT

/-- A nonempty grid shell admits an actual member as its lower anchor,
so the anchor inherits the compact-range and truncation bounds. -/
theorem gaussian_shell_grid_anchor {ι : Type*} (n : ℕ) (hn : 1 ≤ n)
    (S : Finset ι) (x : ι → ℝ) (k : ℕ)
    (hS : (S.filter (fun i => ⌊(n : ℝ) * x i⌋₊ = k)).Nonempty)
    (hNonneg : ∀ i ∈ S, 0 ≤ x i) :
    ∃ i ∈ S, ⌊(n : ℝ) * x i⌋₊ = k ∧
      ∀ j ∈ S, ⌊(n : ℝ) * x j⌋₊ = k → x i ≤ x j ∧ x j - x i < 1 / (n : ℝ) := by
  obtain ⟨i, hi, hMin⟩ := (S.filter (fun i => ⌊(n : ℝ) * x i⌋₊ = k)).exists_min_image x hS
  obtain ⟨hiS, hiK⟩ := Finset.mem_filter.mp hi
  refine ⟨i, hiS, hiK, fun j hjS hjK => ⟨hMin j (Finset.mem_filter.mpr ⟨hjS, hjK⟩), ?_⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact shell_floor_band hnR (hNonneg i hiS) (hiK.trans hjK.symm)

/-- A uniform bound on each shell gives a linear multiplicative factor
for the total energy. The shell grid is in the interval `[0, 2]`. -/
theorem gaussian_shell_grid_sum_le {ι : Type*} (n : ℕ) (S : Finset ι)
    (x w : ι → ℝ) (hx : ∀ i ∈ S, x i ≤ 2) {C : ℝ}
    (hBound : ∀ k ≤ 2 * n, ∑ i ∈ S.filter (fun i => ⌊(n : ℝ) * x i⌋₊ = k), w i ≤ C) :
    ∑ i ∈ S, w i ≤ ((2 * n + 1 : ℕ) : ℝ) * C := by
  let g (i : ι) := ⌊(n : ℝ) * x i⌋₊
  let T := Finset.range (2 * n + 1)
  have hMap (i : ι) (hi : i ∈ S) : g i ∈ T := by
    apply Finset.mem_range.mpr
    have hFloor : g i ≤ 2 * n := by
      apply Nat.floor_le_of_le
      have h := mul_le_mul_of_nonneg_left (hx i hi) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      push_cast
      linarith only [h]
    omega
  calc
    _ = ∑ k ∈ T, ∑ i ∈ S.filter (fun i => g i = k), w i :=
      (Finset.sum_fiberwise_of_maps_to hMap w).symm
    _ ≤ ∑ _ ∈ T, C := Finset.sum_le_sum (fun k hk => hBound k (by
      have h := Finset.mem_range.mp hk
      omega))
    _ = _ := by simp [T]

/-- The finite shell count yields the positive part of the exponential
penalty, with a constant depending only on the overlap regularizer. -/
theorem cone_shell_count_penalty_le {n : ℕ} {R lam τ m : ℝ} (hτ : 0 < τ)
    (hlam : τ ≤ lam) (hm : m ≤ Real.exp ((n : ℝ) * R)) :
    1 + m * lam ^ (((n : ℝ) - 1) / 2) ≤
      (1 + Real.exp (-(Real.log τ) / 2)) *
        Real.exp ((n : ℝ) * max 0 (R + Real.log lam / 2)) := by
  have hlam' : 0 < lam := hτ.trans_le hlam
  have hScale : Real.exp (-(Real.log lam / 2)) ≤ Real.exp (-(Real.log τ) / 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right (Real.log_le_log hτ hlam) (by norm_num))
  rw [max_comm 0 (R + Real.log lam / 2)]
  exact (shell_overlap_multiplier_le (Nat.cast_nonneg n) hlam' hm).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hScale) (Real.exp_pos _).le)

/-- A logarithmic exponent loss becomes a fixed polynomial prefactor. -/
theorem cone_near_optimal_energy_le {n d : ℕ} {F Ftilde K : ℝ}
    (hK : K ≤ (d : ℝ))
    (hLoss : F - Ftilde ≤ K * Real.log ((n : ℝ) + 1) / (n : ℝ))
    (hn : 1 ≤ n) :
    Real.exp (-(n : ℝ) * Ftilde) ≤ ((n : ℝ) + 1) ^ d * Real.exp (-(n : ℝ) * F) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hBase : 0 < (n : ℝ) + 1 := by positivity
  have hLog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hScaled := (le_div_iff₀ hn').mp hLoss
  have hBound := mul_le_mul_of_nonneg_right hK hLog
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hBase, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hScaled, hBound, mul_comm (Real.log ((n : ℝ) + 1)) (d : ℝ)]


/-- Convert the rectangle mass and the conditional cap estimates to a
uniform energy bound for a single shell. -/
theorem gaussian_shell_energy_from_rectangle {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {R w W p m base lam τ c₀ c₁ c₂ q₁ q₂ : ℝ}
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hm : 0 ≤ m) (hb : 0 < base)
    (hτ : 0 < τ) (hlam : τ ≤ lam) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂) (hq₂ : 0 ≤ q₂)
    (hCard : (L : ℝ) - 1 ≤ Real.exp ((n : ℝ) * R))
    (hRectangle : c₀ / ((n : ℝ) * Real.sqrt n) * w ≤
      m * base ^ (((n : ℝ) - 1) / 2))
    (hCap : c₁ / (n : ℝ) * base ^ (((n : ℝ) - 1) / 2) ≤ q₁)
    (hLens : q₂ ≤ c₂ * (lam * base) ^ (((n : ℝ) - 1) / 2))
    (hError : m * ((L : ℝ) * q₁ / (1 + ((L : ℝ) - 1) * q₂ / q₁)) ≤ p)
    (hEnergy : W ≤ (L : ℝ) * w) :
    W ≤ ((1 + c₂ / c₁) * (1 + Real.exp (-(Real.log τ) / 2)) / (c₀ * c₁)) *
      (n : ℝ) ^ 4 * p * Real.exp ((n : ℝ) * max 0 (R + Real.log lam / 2)) := by
  let N : ℝ := n
  let t := (N - 1) / 2
  let Φ := Real.exp (N * max 0 (R + Real.log lam / 2))
  let C := N ^ 3 / (c₀ * c₁)
  let B := 1 + c₂ / c₁
  let D := 1 + Real.exp (-(Real.log τ) / 2)
  have hnR : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hnR
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsN : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left hN.le]
    exact le_self_pow₀ hnR (by norm_num : (2 : ℕ) ≠ 0)
  have hq₁ : 0 < q₁ := (mul_pos (div_pos hc₁ hN) (Real.rpow_pos_of_pos hb _)).trans_le hCap
  have hTerm : w ≤ C * (m * q₁) := by
    have hScale : N * Real.sqrt N ≤ N ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hsN hN.le
    have hWeak : c₀ / N ^ 2 * w ≤ m * base ^ t :=
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hc₀.le (mul_pos hN hs) hScale) hw).trans hRectangle
    have hMul := mul_le_mul_of_nonneg_left hWeak (div_nonneg hc₁.le hN.le)
    have hPre : c₀ * c₁ / N ^ 3 * w ≤ m * q₁ := by
      calc
        _ = (c₁ / N) * (c₀ / N ^ 2 * w) := by field_simp [hN.ne'] <;> ring
        _ ≤ (c₁ / N) * (m * base ^ t) := hMul
        _ = m * (c₁ / N * base ^ t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCap hm
    have hC : 0 < C := div_pos (pow_pos hN _) (mul_pos hc₀ hc₁)
    rw [mul_comm C (m * q₁)]
    apply (div_le_iff₀ hC).mp
    change w / (N ^ 3 / (c₀ * c₁)) ≤ m * q₁
    rw [show w / (N ^ 3 / (c₀ * c₁)) = c₀ * c₁ / N ^ 3 * w by
      field_simp [hN.ne', hc₀.ne', hc₁.ne'] <;> ring]
    exact hPre
  have hShell := shell_energy_le_of_count hL hq₁ hq₂ (show 0 ≤ C by positivity)
    hError hTerm hEnergy
  have hRatio : q₂ / q₁ ≤ c₂ / c₁ * N * lam ^ t :=
    gaussian_shell_cap_ratio_le hN hc₁ hb (hτ.trans_le hlam) hq₂ hCap hLens
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg hc₂ hc₁.le)
  have hN₁ : 1 ≤ B * N := one_le_mul_of_one_le_of_one_le hB hnR
  have hPower : 0 ≤ lam ^ t := Real.rpow_nonneg (hτ.le.trans hlam) _
  have hNonempty : 0 ≤ (L : ℝ) - 1 := sub_nonneg.mpr hL'
  have hCount : 1 + ((L : ℝ) - 1) * q₂ / q₁ ≤ B * N * (1 + ((L : ℝ) - 1) * lam ^ t) := by
    rw [mul_div_assoc, mul_add, mul_one]
    apply add_le_add hN₁
    calc
      _ ≤ ((L : ℝ) - 1) * (c₂ / c₁ * N * lam ^ t) := mul_le_mul_of_nonneg_left hRatio hNonempty
      _ = (c₂ / c₁) * N * (((L : ℝ) - 1) * lam ^ t) := by ring
      _ ≤ B * N * (((L : ℝ) - 1) * lam ^ t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hN.le)
          (mul_nonneg hNonempty hPower)
  have hMultiplier : 1 + ((L : ℝ) - 1) * lam ^ t ≤ D * Φ :=
    cone_shell_count_penalty_le hτ hlam hCard
  have hBound : 1 + ((L : ℝ) - 1) * q₂ / q₁ ≤ B * N * (D * Φ) :=
    hCount.trans (mul_le_mul_of_nonneg_left hMultiplier (zero_le_one.trans hN₁))
  calc
    _ ≤ C * p * (B * N * (D * Φ)) :=
      hShell.trans (mul_le_mul_of_nonneg_left hBound (by positivity))
    _ = _ := by unfold C B D Φ; ring


/-- Restore the distant and antipodal competitors after bounding the shells
in the compact angular range. The exact message count is used for the
distant tail. -/
theorem gaussian_cone_row_le_of_shells {n L : ℕ} {R P F Ft C : ℝ}
    (v : Fin L → Fin (n + 1) → ℝ) (hv : ∀ i, OnUnitSphere (v i))
    (hL : L ≤ Mn n R) (hP : 0 < P) (hFt : Ft ≤ F)
    (hSep : ∀ i j, i ≠ j → innerProd (v i) (v j) ≤ 1 - 4 * Ft / P)
    (i : Fin L)
    (hShell : let E (j : Fin L) := P / 4 * (1 - innerProd (v i) (v j))
      let S := (Finset.univ.erase i).filter
        (fun j => E j < F + R ∧ -1 + (4 * Ft / P) / 4 ≤ innerProd (v i) (v j))
      (∑ j ∈ S, Real.exp (-(n : ℝ) * E j)) ≤ C) :
    (∑ j ∈ Finset.univ.erase i, Real.exp (-(n : ℝ) * (P / 4 * (1 - innerProd (v i) (v j))))) ≤
      2 * Real.exp (-(n : ℝ) * Ft) + C := by
  classical
  let d := 4 * Ft / P
  let E (j : Fin L) := P / 4 * (1 - innerProd (v i) (v j))
  let w (j : Fin L) := Real.exp (-(n : ℝ) * E j)
  let T := Finset.univ.erase i
  let B := T.filter (fun j => E j < F + R)
  let A := B.filter (fun j => innerProd (v i) (v j) < -1 + d / 4)
  let D := T.filter (fun j => ¬ E j < F + R)
  let S := B.filter (fun j => ¬ innerProd (v i) (v j) < -1 + d / 4)
  have hT : T.card ≤ Mn n R - 1 := by
    simp only [T, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hD : ∑ j ∈ D, w j ≤ Real.exp (-(n : ℝ) * F) := by
    apply gaussian_distant_shell_sum_le D ((Finset.card_filter_le _ _).trans hT) E
    intro j hj
    exact le_of_not_gt (Finset.mem_filter.mp hj).2
  have hA : Finset.card A ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    by_contra hJK
    have hJ := (Finset.mem_filter.mp hj).2
    have hK := (Finset.mem_filter.mp hk).2
    exact (not_lt_of_ge (hSep j k hJK)) (gaussian_antipodal_chord_cap (hv i) (hv j) (hv k) hJ hK)
  have hWeight (j : Fin L) (hj : j ∈ A) : w j ≤ Real.exp (-(n : ℝ) * Ft) := by
    have hjB := (Finset.mem_filter.mp hj).1
    have hjT := (Finset.mem_filter.mp hjB).1
    have hij : i ≠ j := (Finset.mem_erase.mp hjT).1.symm
    have hE : Ft ≤ E j := by
      have hI := hSep i j hij
      have hd : P / 4 * d = Ft := by unfold d; field_simp [hP.ne'] <;> ring
      rw [← hd]
      exact mul_le_mul_of_nonneg_left (by linarith only [hI]) (by positivity)
    unfold w
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr (Nat.cast_nonneg n)))
  have hAnti : ∑ j ∈ A, w j ≤ Real.exp (-(n : ℝ) * Ft) := by
    exact (Finset.sum_le_card_nsmul A w _ hWeight).trans
      (by rw [nsmul_eq_mul]; exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hA))
  have hS : ∑ j ∈ S, w j ≤ C := by
    simpa only [S, B, T, w, E, d, Finset.filter_filter, not_lt, and_comm] using hShell
  have hSplit₁ : (∑ j ∈ B, w j) + ∑ j ∈ D, w j = ∑ j ∈ T, w j :=
    Finset.sum_filter_add_sum_filter_not T (fun j => E j < F + R) w
  have hSplit₂ : (∑ j ∈ A, w j) + ∑ j ∈ S, w j = ∑ j ∈ B, w j :=
    Finset.sum_filter_add_sum_filter_not B (fun j => innerProd (v i) (v j) < -1 + d / 4) w
  have hDistBound : Real.exp (-(n : ℝ) * F) ≤ Real.exp (-(n : ℝ) * Ft) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hFt (neg_nonpos.mpr (Nat.cast_nonneg n)))
  change ∑ j ∈ T, w j ≤ _
  rw [← hSplit₁, ← hSplit₂]
  linarith only [hD.trans hDistBound, hAnti, hS]


/-- Coordinate shortening changes the lifted pair energy by a constant
depending only on rate and power. -/
theorem gaussian_cone_shortening_energy_le {R P : ℝ} (hR : 0 < R) (hP : 0 < P)
    {n L : ℕ} (hn : 2 * Nat.ceil (Real.log 8 / R) + 2 ≤ n)
    (hL : (Mn n R + 1) / 2 ≤ L) (hL' : L ≤ Mn n R)
    (x : Fin L → Fin (n + 1) → ℝ)
    (hx : ∀ i, sqNorm (x i) = (n : ℝ) * P) :
    let k := Nat.ceil (Real.log 8 / R)
    Smin (n - k) (Mn (n - k) R) P ≤
      (2 * Real.exp ((k : ℝ) * R + (14 * (k : ℝ) + 10) * P / 8)) * pairEnergy x := by
  intro k
  obtain ⟨_, _, _, _, _, _, _, hMin, hEnergy⟩ := lemma2_spherical_shortening hR hP hn hL x hx
  have hn' : 2 * k + 2 ≤ n := hn
  have hk : k ≤ n := by omega
  have hMexp : Real.exp (((n - k : ℕ) : ℝ) * R) ≤ (Mn (n - k) R : ℝ) := Nat.le_ceil _
  have hExpo : 1 ≤ Real.exp ((n : ℝ) * R) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hR.le)
  have hLeft : (L : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
    have h₁ : (L : ℝ) ≤ (Mn n R : ℝ) := by exact_mod_cast hL'
    have h₂ : (Mn n R : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith only [h₁, h₂, hExpo]
  have hRatio : (L : ℝ) / (Mn (n - k) R : ℝ) ≤ 2 * Real.exp ((k : ℝ) * R) := calc
    _ ≤ 2 * Real.exp ((n : ℝ) * R) / Real.exp (((n - k : ℕ) : ℝ) * R) :=
      (div_le_div_of_nonneg_right hLeft ((Real.exp_pos _).le.trans hMexp)).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hMexp)
    _ = _ := by
      rw [mul_div_assoc, ← Real.exp_sub, Nat.cast_sub hk]
      congr 2
      ring
  have hNonneg : 0 ≤ pairEnergy x := by unfold pairEnergy; positivity
  have hTransfer :=
    (hMin.trans hEnergy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hRatio (Real.exp_pos _).le) hNonneg)
  simpa only [Real.exp_add, mul_assoc] using hTransfer


/-- Absorb the logarithmic loss of the lifted code and its polynomial
shell factors before applying shortening and taking logarithms. -/
theorem gaussian_cone_finite_step_of_lifted_energy {R P Ft K gap C : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hGap : 0 ≤ gap) (hC : 0 ≤ C)
    {n L D : ℕ} (hn : 2 * Nat.ceil (Real.log 8 / R) + 2 ≤ n)
    (hL : (Mn n R + 1) / 2 ≤ L) (hL' : L ≤ Mn n R)
    (hK : K ≤ (D : ℝ)) (hD : 5 ≤ D)
    (hLoss : Fn n R P - Ft ≤ K * Real.log ((n : ℝ) + 1) / (n : ℝ))
    (x : Fin L → Fin (n + 1) → ℝ) (hx : ∀ i, sqNorm (x i) = (n : ℝ) * P)
    (hLifted : pairEnergy x ≤ 2 * Real.exp (-(n : ℝ) * Ft) +
      C * (n : ℝ) ^ 5 * Real.exp (-(n : ℝ) * (Fn n R P - gap))) :
    let k := Nat.ceil (Real.log 8 / R)
    let B := 2 * Real.exp ((k : ℝ) * R + (14 * (k : ℝ) + 10) * P / 8)
    Smin (n - k) (Mn (n - k) R) P ≤
      (B * (2 + C)) * ((n : ℝ) + 1) ^ D * Real.exp (-(n : ℝ) * (Fn n R P - gap)) := by
  intro k B
  let φ := Real.exp (-(n : ℝ) * (Fn n R P - gap))
  let A := ((n : ℝ) + 1) ^ D
  have hn₁ : 1 ≤ n := by omega
  have hF : Real.exp (-(n : ℝ) * Fn n R P) ≤ φ :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_self _ hGap) (neg_nonpos.mpr (Nat.cast_nonneg n)))
  have hNear : Real.exp (-(n : ℝ) * Ft) ≤ A * φ :=
    (cone_near_optimal_energy_le hK hLoss hn₁).trans
      (mul_le_mul_of_nonneg_left hF (by positivity))
  have hPoly : (n : ℝ) ^ 5 ≤ A :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 5).trans
      (pow_le_pow_right₀ (by linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) hD)
  have hLifted' : pairEnergy x ≤ (2 + C) * A * φ := by
    apply hLifted.trans
    calc
      _ ≤ 2 * (A * φ) + C * A * φ :=
        add_le_add (mul_le_mul_of_nonneg_left hNear (by norm_num))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly hC) (Real.exp_pos _).le)
      _ = _ := by ring
  have hShort : Smin (n - k) (Mn (n - k) R) P ≤ B * pairEnergy x :=
    gaussian_cone_shortening_energy_le hR hP hn hL hL' x hx
  calc
    _ ≤ B * ((2 + C) * A * φ) := hShort.trans (mul_le_mul_of_nonneg_left hLifted' (by positivity))
    _ = _ := by ring


/-- Normalize an energy sphere and express pair distances through the
unit-sphere inner products. -/
theorem gaussian_normalize_spherical_pair {m L : ℕ} (x : Fin L → Fin m → ℝ) {E : ℝ}
    (hE : 0 < E) (hPower : ∀ i, sqNorm (x i) = E) :
    let v (i : Fin L) (j : Fin m) := x i j / Real.sqrt E
    (∀ i, OnUnitSphere (v i)) ∧
      ∀ i j, sqDist (x i) (x j) = 2 * E * (1 - innerProd (v i) (v j)) := by
  intro v
  have hSq := Real.sq_sqrt hE.le
  constructor
  · intro i
    change sqNorm (v i) = 1
    unfold sqNorm v
    simp_rw [div_pow, ← Finset.sum_div, hSq]
    change sqNorm (x i) / E = 1
    rw [hPower i, div_self hE.ne']
  · intro i j
    have hInner : innerProd (v i) (v j) = innerProd (x i) (x j) / E := by
      unfold innerProd v
      simp_rw [div_mul_div_comm, ← Finset.sum_div, ← pow_two, hSq]
    rw [sqDist_eq_expand, hPower i, hPower j, hInner]
    field_simp [hE.ne'] <;> ring

/-- A common bound on the off-diagonal rows bounds the average energy. -/
theorem gaussian_pairEnergy_le_of_rows {m L : ℕ} (hL : 1 ≤ L) (x : Fin L → Fin m → ℝ)
    {C : ℝ} (hRow : ∀ i, (∑ j ∈ Finset.univ.erase i,
      Real.exp (-sqDist (x i) (x j) / 8)) ≤ C) :
    pairEnergy x ≤ C := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  unfold pairEnergy
  calc
    _ ≤ (1 / (L : ℝ)) * ∑ _ : Fin L, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hRow i)) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hL'.ne']

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
