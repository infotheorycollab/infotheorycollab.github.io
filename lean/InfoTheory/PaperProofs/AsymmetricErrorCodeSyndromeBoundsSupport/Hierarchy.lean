import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.InverseCor
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Scalar

/-!
# Theorem 3(1) and 3(3): the `|2K|` bound and the 2-torsion hierarchy
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {a : ι → G} {U : Finset ι}

theorem mu_eq_zero_of_not_mem {s : G} (hs : s ∉ genSet a U) : mu a U s = 0 := by
  unfold mu
  have : fiber a U s = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxU, hxs⟩ := mem_fiber.1 hx
    exact hs (hxs ▸ syn_mem_genSet x hxU)
  rw [this, card_empty, Nat.cast_zero, zero_div]

theorem doubleCard_pos : 0 < doubleCard a U := by
  unfold doubleCard
  exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_genSet.2 (zero_mem _))⟩

/-- `|K|^{-1} ≤ (1 + |2K|^{-1})/(n^2 - 3n + 2)` (from Lemma 2(2)). -/
theorem inv_card_K_le (hadm : Admissible a U) (hn : 3 ≤ U.card) :
    ((genSet a U).card : ℝ)⁻¹ ≤
      (1 + (doubleCard a U : ℝ)⁻¹) / ((U.card : ℝ) ^ 2 - 3 * U.card + 2) := by
  obtain ⟨h1, h2⟩ := lemma2_group_order hadm
  set n : ℝ := (U.card : ℝ) with hndef
  have hn' : (3 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hD : (0 : ℝ) < doubleCard a U := by exact_mod_cast doubleCard_pos
  have hK : (0 : ℝ) < (genSet a U).card := by
    exact_mod_cast card_pos.2 ⟨0, mem_genSet.2 (zero_mem _)⟩
  have h1' : n * (n - 1) + 2 ≤ (genSet a U).card + torsCard a U + 2 * n := by
    have : ((U.card * (U.card - 1) + 2 : ℕ) : ℝ) ≤
        (((genSet a U).card + torsCard a U + 2 * U.card : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ U.card)] at this
    linarith
  have h2' : ((genSet a U).card : ℝ) = torsCard a U * doubleCard a U := by exact_mod_cast h2
  have hT : (torsCard a U : ℝ) = (genSet a U).card * (doubleCard a U : ℝ)⁻¹ := by
    rw [h2']; field_simp
  have hden : 0 < n ^ 2 - 3 * n + 2 := by nlinarith
  rw [inv_le_comm₀ hK (by positivity), inv_div, div_le_iff₀ (by positivity)]
  rw [hT] at h1'
  nlinarith

/-- `exp(-(16 ln n)/4) = n^{-4}`. -/
theorem exp_t_eq (n : ℕ) (hn : 0 < n) : Real.exp (-(16 * log n) / 4) = ((n : ℝ) ^ 4)⁻¹ := by
  rw [show -(16 * log n) / 4 = -((4 : ℕ) * log n) by push_cast; ring, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]

/-- `L(a) ≤ (2N + 4n)/N^2`. -/
theorem L_le_general (hadm : Admissible a U) :
    energy a U / Nr U ^ 2 ≤
      (2 * U.card * (U.card - 1) + 4 * U.card) / ((U.card : ℝ) ^ 2 * (U.card - 1) ^ 2) := by
  obtain ⟨hE, hP⟩ := lemma2_energy hadm
  have hI := invCount_le_arcs hadm
  have hc := card_arcs U
  have hnat : energy a U ≤ 2 * (U.card * (U.card - 1)) + 4 * U.card := by omega
  have hr : (energy a U : ℝ) ≤ 2 * U.card * (U.card - 1) + 4 * U.card := by
    rcases Nat.eq_zero_or_pos U.card with h0 | hpos
    · rw [h0] at hnat ⊢; simp at hnat; simp [hnat]
    have : ((energy a U : ℕ) : ℝ) ≤ ((2 * (U.card * (U.card - 1)) + 4 * U.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ U.card)] at this
    linarith
  have hN : Nr U ^ 2 = (U.card : ℝ) ^ 2 * (U.card - 1) ^ 2 := by unfold Nr; ring
  rw [hN]
  exact div_le_div_of_nonneg_right hr (by positivity)

/-- **Theorem 3(1).** For `n ≥ 10^4` and admissible `a` generating `K`,
`P_*(a) ≤ max{(1 + 3100 ln n/n)/n^2, (1 + |2K|^{-1})/(n^2 - 3n + 2) + n^{-4}}`. -/
theorem thm3_twoK (hadm : Admissible a U) (hn : 10 ^ 4 ≤ U.card) (s : G) :
    mu a U s ≤ max ((1 + 3100 * log U.card / U.card) / (U.card : ℝ) ^ 2)
      ((1 + (doubleCard a U : ℝ)⁻¹) / ((U.card : ℝ) ^ 2 - 3 * U.card + 2) +
        ((U.card : ℝ) ^ 4)⁻¹) := by
  obtain ⟨hx0, hx2, hlem⟩ := lemma4_explicit U.card hn
  set n : ℝ := (U.card : ℝ) with hndef
  have hn' : (10 : ℝ) ^ 4 ≤ n := by rw [hndef]; exact_mod_cast hn
  set t := 16 * log n
  have hn1 : 0 < n - 1 := by linarith
  have ht : 0 < t := by
    have : 0 < 32 * t := by
      have := mul_pos hx0 hn1
      rwa [div_mul_cancel₀ _ hn1.ne'] at this
    linarith
  have htn : t < (n - 1) / 32 := by
    have : 32 * t ≤ (n - 1) / 2 := by
      rw [div_le_iff₀ hn1] at hx2; linarith
    linarith
  have he : Real.exp (-t / 4) = (n ^ 4)⁻¹ := exp_t_eq U.card (by omega)
  by_cases hcase : ∃ s0, ((1 - 32 * t / (n - 1)) ^ 2)⁻¹ / 2 * (energy a U / Nr U ^ 2) +
      Real.exp (-t / 4) < mu a U s0
  · apply le_max_of_le_right
    by_cases hs : s ∈ genSet a U
    · have h := thm2_inverse hadm t ht htn hcase s hs
      rw [he] at h
      have := (abs_le.1 h).2
      have hK := inv_card_K_le hadm (by omega)
      rw [one_div] at this
      linarith
    · rw [mu_eq_zero_of_not_mem hs]
      have : (0 : ℝ) ≤ (1 + (doubleCard a U : ℝ)⁻¹) / (n ^ 2 - 3 * n + 2) := by
        apply div_nonneg (by positivity); nlinarith
      positivity
  · push Not at hcase
    apply le_max_of_le_left
    refine (hcase s).trans ?_
    rw [he]
    have hLg := L_le_general hadm
    rw [← hndef] at hLg
    have hβ0 : 0 ≤ ((1 - 32 * t / (n - 1)) ^ 2)⁻¹ / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hLg hβ0
    linarith [hlem]

/-- `|2K| = 1` iff every element of `K` has order dividing `2`. -/
theorem doubleCard_eq_one_iff : doubleCard a U = 1 ↔ ∀ g ∈ genSet a U, 2 • g = 0 := by
  unfold doubleCard
  rw [card_eq_one]
  constructor
  · rintro ⟨b, hb⟩ g hg
    have h1 : 2 • g ∈ (genSet a U).image (fun g => 2 • g) := mem_image_of_mem _ hg
    have h0 : 2 • (0 : G) ∈ (genSet a U).image (fun g => 2 • g) :=
      mem_image_of_mem _ (mem_genSet.2 (zero_mem _))
    rw [hb, mem_singleton] at h1 h0
    rw [h1, ← h0, nsmul_zero]
  · intro h
    refine ⟨0, ?_⟩
    ext x
    simp only [mem_image, mem_singleton]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact h g hg
    · rintro rfl; exact ⟨0, mem_genSet.2 (zero_mem _), nsmul_zero 2⟩

/-- **Theorem 3(3).** For every `ε > 0` there is `N₀` such that every admissible tuple of length
`n ≥ N₀` with `n^2 P_*(a) ≥ 1 + ε` satisfies `ε |2K| ≤ 1`, i.e. `|2K| ≤ ⌊1/ε⌋`. In particular
`ε > 1/2` forces `2K = 0` (every element of `K` has order dividing `2`) and `ε > 1/3` forces
`|2K| ≤ 2`. -/
theorem thm3_hierarchy (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a : ι → G) (U : Finset ι), N0 ≤ U.card → Admissible a U →
      (∃ s, (1 + ε) / (U.card : ℝ) ^ 2 ≤ mu a U s) →
      (doubleCard a U : ℝ) * ε ≤ 1 ∧ doubleCard a U ≤ ⌊1 / ε⌋₊ ∧
      (1 / 2 < ε → ∀ g ∈ genSet a U, 2 • g = 0) ∧ (1 / 3 < ε → doubleCard a U ≤ 2) := by
  -- the integer threshold and the gap
  set D0 : ℕ := ⌊1 / ε⌋₊ + 1
  have hD0 : 1 / ε < D0 := by simp only [D0]; push_cast; exact Nat.lt_floor_add_one _
  have hγ : 0 < ε - 1 / (D0 : ℝ) := by
    have hD0pos : (0 : ℝ) < D0 := by positivity
    rw [sub_pos, div_lt_iff₀ hD0pos]
    rw [div_lt_iff₀ hε] at hD0; linarith
  set γ := ε - 1 / (D0 : ℝ)
  -- `N₀` large enough
  set B : ℝ := max (10 ^ 4) (max ((6200 / ε) ^ 2 + 1) (6 * (1 + ε) / γ + 100))
  refine ⟨⌈B⌉₊ + 1, ?_⟩
  intro ι G _ _ _ _ a U hN hadm hP
  obtain ⟨s, hs⟩ := hP
  set n : ℝ := (U.card : ℝ) with hndef
  have hnB : B < n := by
    have : ((⌈B⌉₊ + 1 : ℕ) : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hN
    push_cast at this; linarith [Nat.le_ceil B]
  have hn4 : (10 : ℝ) ^ 4 < n := lt_of_le_of_lt (le_max_left _ _) hnB
  have hB2 : (6200 / ε) ^ 2 + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : 6 * (1 + ε) / γ + 100 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hnε : (6200 / ε) ^ 2 < n := by linarith
  have hnγ : 6 * (1 + ε) / γ + 100 < n := by linarith
  have hnat : 10 ^ 4 ≤ U.card := by
    have : ((10 ^ 4 : ℕ) : ℝ) ≤ ((U.card : ℕ) : ℝ) := by rw [← hndef]; push_cast; linarith
    exact Nat.cast_le.1 this
  have hn0 : 0 < n := by linarith
  have hmain := thm3_twoK hadm hnat s
  rw [← hndef] at hmain
  -- the first branch is below `(1+ε)/n^2`
  have hlog : 3100 * log n / n < ε := by
    have hsq : log n ≤ 2 * Real.sqrt n := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn0)
      have h2 : log n = 2 * log (Real.sqrt n) := by
        rw [← Real.log_rpow (Real.sqrt_pos.2 hn0)]
        congr 1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hn0.le]
      linarith
    have hsqrt : 6200 / ε < Real.sqrt n := by
      rw [show 6200 / ε = Real.sqrt ((6200 / ε) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt (by positivity) hnε
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    rw [div_lt_iff₀ hn0]
    have hspos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have : 6200 < ε * Real.sqrt n := by rwa [div_lt_iff₀ hε, mul_comm] at hsqrt
    nlinarith
  have hfirst : (1 + 3100 * log n / n) / n ^ 2 < (1 + ε) / n ^ 2 := by
    apply div_lt_div_of_pos_right _ (by positivity); linarith
  have hsecond : (1 + ε) / n ^ 2 ≤
      (1 + (doubleCard a U : ℝ)⁻¹) / (n ^ 2 - 3 * n + 2) + (n ^ 4)⁻¹ := by
    rcases le_max_iff.1 (hs.trans hmain) with h | h
    · linarith
    · exact h
  -- conclude `|2K| < D0`
  have hD : doubleCard a U < D0 := by
    by_contra hcon
    push Not at hcon
    have hDr : (D0 : ℝ) ≤ doubleCard a U := by exact_mod_cast hcon
    have hD0pos : (0 : ℝ) < D0 := by positivity
    have hinv : (doubleCard a U : ℝ)⁻¹ ≤ 1 / (D0 : ℝ) := by
      rw [one_div]; exact inv_anti₀ hD0pos hDr
    have hden : 0 < n ^ 2 - 3 * n + 2 := by nlinarith
    -- `(1+ε)/n^2 ≤ (1 + ε - γ)/(n^2-3n+2) + n^{-4}` is impossible for large `n`
    have h1 : (1 + ε) / n ^ 2 ≤ (1 + ε - γ) / (n ^ 2 - 3 * n + 2) + (n ^ 4)⁻¹ := by
      refine hsecond.trans ?_
      gcongr
      simp only [γ]; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e1 : ((1 + ε - γ) / (n ^ 2 - 3 * n + 2) + (n ^ 4)⁻¹) * n ^ 2 =
        (1 + ε - γ) * n ^ 2 / (n ^ 2 - 3 * n + 2) + (n ^ 2)⁻¹ := by
      field_simp
    rw [e1] at h1
    have hγ1 : γ ≤ ε := by
      have : 0 < 1 / (D0 : ℝ) := by positivity
      simp only [γ]; linarith
    have hratio : (1 + ε - γ) * n ^ 2 / (n ^ 2 - 3 * n + 2) ≤ 1 + ε - γ / 2 := by
      rw [div_le_iff₀ hden]
      -- `(1+ε-γ) (3n - 2) ≤ (γ/2) (n^2 - 3n + 2)` for `n ≥ 100/γ + 100`
      have hγn : 6 * (1 + ε) < γ * n := by
        have : 6 * (1 + ε) / γ < n := by linarith
        rw [div_lt_iff₀ hγ] at this; linarith
      have k1 : (1 + ε - γ / 2) * (3 * n - 2) ≤ (1 + ε) * (3 * n) := by nlinarith
      have k2 : n * (6 * (1 + ε)) < n * (γ * n) := mul_lt_mul_of_pos_left hγn hn0
      nlinarith [k1, k2]
    have hn2 : (n ^ 2)⁻¹ < γ / 2 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have : 2 / γ < n := by
        have : 2 / γ ≤ 6 * (1 + ε) / γ := div_le_div_of_nonneg_right (by linarith) hγ.le
        linarith
      rw [inv_div]; nlinarith
    linarith
  have hDle : doubleCard a U ≤ ⌊1 / ε⌋₊ := by omega
  have hDε : (doubleCard a U : ℝ) * ε ≤ 1 := by
    have : (doubleCard a U : ℝ) ≤ 1 / ε :=
      le_trans (by exact_mod_cast hDle) (Nat.floor_le (by positivity))
    rwa [le_div_iff₀ hε] at this
  have hDpos : (1 : ℝ) ≤ doubleCard a U := by exact_mod_cast doubleCard_pos
  refine ⟨hDε, hDle, fun h2 => ?_, fun h3 => ?_⟩
  · apply doubleCard_eq_one_iff.1
    have : (doubleCard a U : ℝ) < 2 := by nlinarith
    have : doubleCard a U < 2 := by exact_mod_cast this
    have := doubleCard_pos (a := a) (U := U)
    omega
  · have : (doubleCard a U : ℝ) < 3 := by nlinarith
    have : doubleCard a U < 3 := by exact_mod_cast this
    omega

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
