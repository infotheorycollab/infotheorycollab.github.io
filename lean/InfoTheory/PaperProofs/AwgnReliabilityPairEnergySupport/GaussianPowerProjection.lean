import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianExpurgation
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GeomAndShortening

/-! Fixed-dimensional projection of a power-ball code, retaining at least
half its messages with pairwise distances preserved after one rescaling. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

theorem awgn_project_half_with_distance {n k L : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {P D : ℝ} (hP : 0 ≤ P) (hD : 0 < D) (hLoss : 8 * (k : ℝ) * P < D)
    (x : Fin L → Fin n → ℝ) (hPower : ∀ i, sqNorm (x i) ≤ (n : ℝ) * P)
    (hDist : ∀ i j, i ≠ j → D ≤ sqDist (x i) (x j)) :
    let scaleFactor := 1 - 8 * (k : ℝ) * P / D
    ∃ (L' : ℕ) (e : Fin L' ↪ Fin L) (y : Fin L' → Fin (n - k) → ℝ),
      (L + 1) / 2 ≤ L' ∧
      (∀ i, sqNorm (y i) ≤ (n : ℝ) * P / scaleFactor) ∧
      ∀ i j, sqDist (x (e i)) (x (e j)) ≤ sqDist (y i) (y j) := by
  let scaleFactor := 1 - 8 * (k : ℝ) * P / D
  have hFactor : 0 < scaleFactor := sub_pos.mpr ((div_lt_one hD).mpr hLoss)
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨S, hS, hAvg⟩ := exists_coord_subset_average_energy hk hn x
  let f (i : Fin L) := ∑ j ∈ S, (x i j) ^ 2
  have hBudget : ∑ i, f i ≤ (L : ℝ) * ((k : ℝ) * P) := by
    refine hAvg.trans ?_
    have hSum : ∑ i, sqNorm (x i) ≤ (L : ℝ) * ((n : ℝ) * P) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) => hPower i)
    apply (div_le_iff₀ hnPos).mpr
    nlinarith [mul_le_mul_of_nonneg_right hSum (Nat.cast_nonneg k)]
  obtain ⟨L', e, hL', he⟩ := exists_half_indices_le_twice_average f
    (fun _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity) hBudget
  let Sc := Finset.univ \ S
  have hSc : Sc.card = n - k := by
    unfold Sc
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
  let g : Fin (n - k) ≃ Sc := (Sc.equivFinOfCardEq hSc).symm
  let z (i : Fin L') (c : Fin (n - k)) := x (e i) (g c).1
  let y (i : Fin L') (c : Fin (n - k)) := z i c / Real.sqrt scaleFactor
  have hScale : (Real.sqrt scaleFactor) ^ 2 = scaleFactor := Real.sq_sqrt hFactor.le
  refine ⟨L', e, y, hL', ?_, ?_⟩
  · intro i
    have hNormSplit : sqNorm (z i) + f (e i) = sqNorm (x (e i)) := by
      have hReindex : sqNorm (z i) = ∑ c ∈ Sc, (x (e i) c) ^ 2 := by
        unfold sqNorm z
        rw [← Finset.sum_attach Sc (fun c => (x (e i) c) ^ 2)]
        exact Equiv.sum_comp g (fun c : Sc => (x (e i) c.1) ^ 2)
      rw [hReindex, show f (e i) = ∑ c ∈ S, (x (e i) c) ^ 2 from rfl,
        ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ S)]
      rfl
    have hSmall : sqNorm (z i) ≤ (n : ℝ) * P := by
      have hf : 0 ≤ f (e i) := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith [hNormSplit, hPower (e i)]
    have hNorm : sqNorm (y i) = sqNorm (z i) / scaleFactor := by
      unfold sqNorm y
      simp_rw [div_pow, ← Finset.sum_div, hScale]
    rw [hNorm]
    exact div_le_div_of_nonneg_right hSmall hFactor.le
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [sqDist_self, le_refl]
    let gLoss := ∑ c ∈ S, (x (e i) c - x (e j) c) ^ 2
    have hDistSplit : sqDist (z i) (z j) + gLoss = sqDist (x (e i)) (x (e j)) := by
      have hReindex : sqDist (z i) (z j) = ∑ c ∈ Sc, (x (e i) c - x (e j) c) ^ 2 := by
        unfold sqDist z
        rw [← Finset.sum_attach Sc (fun c => (x (e i) c - x (e j) c) ^ 2)]
        exact Equiv.sum_comp g (fun c : Sc => (x (e i) c.1 - x (e j) c.1) ^ 2)
      rw [hReindex, show gLoss = ∑ c ∈ S, (x (e i) c - x (e j) c) ^ 2 from rfl,
        ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ S)]
      rfl
    have hLoss₁ : gLoss ≤ 2 * (f (e i) + f (e j)) := by
      unfold gLoss f
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => by nlinarith [sq_nonneg (x (e i) c + x (e j) c)]
    have hLoss₂ : gLoss ≤ 8 * (k : ℝ) * P := by
      linarith [hLoss₁, he i, he j]
    have hMult : 8 * (k : ℝ) * P ≤ (1 - scaleFactor) * sqDist (x (e i)) (x (e j)) := by
      have hFac : 1 - scaleFactor = 8 * (k : ℝ) * P / D := by dsimp [scaleFactor]; ring
      rw [hFac]
      calc
        _ = (8 * (k : ℝ) * P / D) * D := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hDist _ _ (e.injective.ne hij)) (by positivity)
    have hRescale : sqDist (y i) (y j) = sqDist (z i) (z j) / scaleFactor := by
      unfold sqDist y
      simp_rw [← sub_div, div_pow, ← Finset.sum_div, hScale]
    rw [hRescale]
    exact (le_div_iff₀ hFactor).mpr (by nlinarith [hDistSplit, hLoss₂.trans hMult])

/-- A fixed blocklength shift of at least (log(16)/R) compensates for
three losses of at most half the messages, with the ceiling message count. -/
theorem awgn_shifted_count_le_of_three_halves {n k L₁ L₂ L₃ : ℕ} {R : ℝ}
    (hR : 0 < R) (hk : k ≤ n) (hkR : Real.log 16 ≤ (k : ℝ) * R)
    (h₁ : (Mn n R + 1) / 2 ≤ L₁) (h₂ : (L₁ + 1) / 2 ≤ L₂)
    (h₃ : (L₂ + 1) / 2 ≤ L₃) :
    Mn (n - k) R ≤ L₃ := by
  have hSize : (Mn n R : ℝ) ≤ 8 * (L₃ : ℝ) := by
    exact_mod_cast (show Mn n R ≤ 8 * L₃ by omega)
  have hMn : Real.exp ((n : ℝ) * R) ≤ (Mn n R : ℝ) := Nat.le_ceil _
  have hMshort : (Mn (n - k) R : ℝ) <
      Real.exp (((n - k : ℕ) : ℝ) * R) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hExpK : 16 ≤ Real.exp ((k : ℝ) * R) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16)]
    exact Real.exp_le_exp.mpr hkR
  have hSplit : Real.exp ((n : ℝ) * R) =
      Real.exp (((n - k : ℕ) : ℝ) * R) * Real.exp ((k : ℝ) * R) := by
    rw [← Real.exp_add, ← add_mul, Nat.cast_sub hk, sub_add_cancel]
  have hExpShort : 1 ≤ Real.exp (((n - k : ℕ) : ℝ) * R) := Real.one_le_exp (by positivity)
  have hDouble : 2 * Real.exp (((n - k : ℕ) : ℝ) * R) ≤ (L₃ : ℝ) := by
    have hBound := mul_le_mul_of_nonneg_left hExpK (Real.exp_pos (((n - k : ℕ) : ℝ) * R)).le
    rw [hSplit] at hMn
    linarith
  exact_mod_cast (show (Mn (n - k) R : ℝ) ≤ L₃ by linarith)

/-- For a fixed shortening length, the rescaled projected code fits inside
every strictly higher power bound once the separation grows linearly with
blocklength. -/
theorem awgn_eventual_projection_power_window (k : ℕ) {P₁ P₂ η : ℝ}
    (hP₁ : 0 < P₁) (hP : P₁ < P₂) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧ k ≤ n ∧
      ∀ a : ℝ, (n : ℝ) * η ≤ a ^ 2 →
        8 * (k : ℝ) * P₁ < 4 * a ^ 2 ∧
        (n : ℝ) * P₁ / (1 - 8 * (k : ℝ) * P₁ / (4 * a ^ 2)) <
          ((n - k : ℕ) : ℝ) * P₂ := by
  have hP₂ := hP₁.trans hP
  let q := Real.sqrt (P₁ / P₂)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hP₁ hP₂)
  have hq₁ : q < 1 := by
    dsimp [q]
    have h := Real.sqrt_lt_sqrt (div_nonneg hP₁.le hP₂.le) ((div_lt_one hP₂).mpr hP)
    simpa only [Real.sqrt_one] using h
  have hq₀ : 0 < 1 - q := sub_pos.mpr hq₁
  have hqEq : q ^ 2 * P₂ = P₁ := by
    dsimp [q]
    rw [Real.sq_sqrt (div_nonneg hP₁.le hP₂.le), div_mul_cancel₀ _ hP₂.ne']
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((k : ℝ) / (1 - q))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * (k : ℝ) * P₁) / ((1 - q) * η))
  let N := max (k + 1) (max N₁ N₂)
  refine ⟨N, fun n hn => ?_⟩
  have hk : k + 1 ≤ n := (le_max_left (k + 1) (max N₁ N₂)).trans hn
  have hn₁ : (N₁ : ℝ) ≤ n := by exact_mod_cast ((le_max_left N₁ N₂).trans (le_max_right _ _) |>.trans hn)
  have hn₂ : (N₂ : ℝ) ≤ n := by exact_mod_cast ((le_max_right N₁ N₂).trans (le_max_right _ _) |>.trans hn)
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨by omega, by omega, fun a ha => ?_⟩
  let d := 4 * a ^ 2
  let scaleFactor := 1 - 8 * (k : ℝ) * P₁ / d
  have hd : 0 < d := by dsimp [d]; linarith [mul_pos hnPos hη]
  have hLarge₁ := (div_lt_iff₀ hq₀).mp (hN₁.trans_le hn₁)
  have hLarge₂ := (div_lt_iff₀ (mul_pos hq₀ hη)).mp (hN₂.trans_le hn₂)
  have hPmul : (2 : ℝ) * k * P₁ < (1 - q) * a ^ 2 := by
    nlinarith only [hLarge₂, mul_le_mul_of_nonneg_left ha hq₀.le]
  have hLambda : q < scaleFactor := by
    dsimp [scaleFactor, d]
    have hDiv : 8 * (k : ℝ) * P₁ / (4 * a ^ 2) < 1 - q :=
      (div_lt_iff₀ hd).mpr (by nlinarith only [hPmul])
    linarith
  have hFactor : 0 < scaleFactor := hq.trans hLambda
  have hLoss : 8 * (k : ℝ) * P₁ < d := by
    have hDiv : 8 * (k : ℝ) * P₁ / d < 1 := by dsimp [scaleFactor] at hFactor; linarith
    exact (div_lt_one hd).mp hDiv
  refine ⟨hLoss, (div_lt_iff₀ hFactor).mpr ?_⟩
  have hShort : (n : ℝ) * q < ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    linarith only [hLarge₁]
  calc
    (n : ℝ) * P₁ = ((n : ℝ) * q) * P₂ * q := by rw [← hqEq]; ring
    _ < ((n - k : ℕ) : ℝ) * P₂ * q :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hShort hP₂) hq
    _ ≤ _ := mul_le_mul_of_nonneg_left hLambda.le (by positivity)

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
