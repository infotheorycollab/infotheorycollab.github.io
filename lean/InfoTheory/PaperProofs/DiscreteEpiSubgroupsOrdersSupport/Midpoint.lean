import InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport.RectangleMidpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lemma 2: Rectangle-Peeling Midpoint Inequality and L-Chain Partition

Lifts the integer rectangle-midpoint theorem from `RectangleMidpoint.lean` to the real
trapezoid integral `B_{a,b}(k) = ∫ v in 0..a, min k (a + b - 2 v)` and proves the
L-chain peeling bound `|{(x, y) ∈ A × B : x + y ∈ K}| ≤ D_{a,b}(|K|)` for finite subsets
`A, B, K ⊂ ℤ` with `|A| ≤ |B|`.
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open scoped BigOperators
open InfoTheory.Solutions.DiscreteEntropyPowerInequalitySupport

/-- Continuous trapezoid mass `B_{a,b}(k) = ∫₀ᵃ min(k, a + b - 2v) dv`. -/
noncomputable def rectangleTrapezoidIntegral (a b : ℕ) (k : ℤ) : ℝ :=
  ∫ v in (0 : ℝ)..(a : ℝ), min (k : ℝ) ((a : ℝ) + (b : ℝ) - 2 * v)

private lemma hasDerivAt_half_posPart_sq (k u : ℝ) :
    HasDerivAt (fun x : ℝ => (max (x - k) 0) ^ 2 / 2) (max (u - k) 0) u := by
  rcases lt_trichotomy u k with hlt | rfl | hgt
  · have hev : (fun x : ℝ => (max (x - k) 0) ^ 2 / 2) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      have hle : x - k ≤ 0 := by linarith
      simp [max_eq_right hle]
    have h0 : max (u - k) 0 = 0 := max_eq_right (by linarith)
    rw [h0]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [sub_self, max_self, sq, zero_div, sub_zero, smul_eq_mul, mul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * c)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show u + h - u = h by ring]
    have hnonneg : 0 ≤ (max h 0 * max h 0) / 2 := by positivity
    rw [abs_of_nonneg hnonneg]
    have hle : max h 0 ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0]; exact abs_nonneg h
      · rw [max_eq_left h0, abs_of_nonneg h0]
    have hsq : max h 0 * max h 0 ≤ |h| * |h| :=
      mul_le_mul hle hle (le_max_right h 0) (abs_nonneg h)
    nlinarith [abs_nonneg h]
  · have hev : (fun x : ℝ => (max (x - k) 0) ^ 2 / 2) =ᶠ[nhds u] fun x => (x - k) ^ 2 / 2 := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      have hge : 0 ≤ x - k := by linarith
      simp [max_eq_left hge]
    have hpos : max (u - k) 0 = u - k := max_eq_left (by linarith)
    rw [hpos]
    have hd : HasDerivAt (fun x : ℝ => (x - k) ^ 2 / 2) (u - k) u := by
      have h1 : HasDerivAt (fun x : ℝ => x - k) 1 u := (hasDerivAt_id u).sub_const k
      have h2 := HasDerivAt.mul h1 h1
      have h3 := HasDerivAt.div_const h2 2
      convert h3 using 1
      · funext x; simp only [Pi.mul_apply]; ring
      · ring
    exact hd.congr_of_eventuallyEq hev

/-- Exact closed form `4 B_{a,b}(k) = 4 a b - (a + b - k)_+² + (b - a - k)_+² = rectangleMassFour a b k`. -/
theorem four_mul_rectangleTrapezoidIntegral_eq (a b : ℕ) (k : ℤ) :
    4 * rectangleTrapezoidIntegral a b k = (rectangleMassFour a b k : ℝ) := by
  unfold rectangleTrapezoidIntegral
  -- Substitute `u = a + b - 2 v`, so `v = 0 ↦ a + b` and `v = a ↦ b - a`
  have hcomp : ∫ v in (0 : ℝ)..(a : ℝ), min (k : ℝ) ((a : ℝ) + (b : ℝ) - 2 * v) =
      (1 / 2 : ℝ) * ∫ u in ((b : ℝ) - (a : ℝ))..((a : ℝ) + (b : ℝ)), min (k : ℝ) u := by
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => min (k : ℝ) ((a : ℝ) + (b : ℝ) - x)) (a := (0 : ℝ)) (b := (a : ℝ))
      (c := (2 : ℝ)) (by norm_num)
    simp only [mul_zero, smul_eq_mul] at h1
    have h2 := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => min (k : ℝ) u) ((a : ℝ) + (b : ℝ)) (a := (0 : ℝ)) (b := 2 * (a : ℝ))
    have heq1 : (a : ℝ) + (b : ℝ) - 2 * (a : ℝ) = (b : ℝ) - (a : ℝ) := by ring
    have heq2 : (a : ℝ) + (b : ℝ) - 0 = (a : ℝ) + (b : ℝ) := by ring
    rw [heq1, heq2] at h2
    rw [h2] at h1
    linarith
  rw [hcomp]
  -- Evaluate `∫ u in (b - a)..(a + b), min k u` using `min k u = u - max (u - k) 0`
  have hmin : ∀ u : ℝ, min (k : ℝ) u = u - max (u - (k : ℝ)) 0 := by
    intro u
    rcases le_total (k : ℝ) u with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  simp_rw [hmin]
  have hint1 : IntervalIntegrable (fun u : ℝ => u) MeasureTheory.volume ((b : ℝ) - (a : ℝ)) ((a : ℝ) + (b : ℝ)) :=
    continuous_id.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ => max (u - (k : ℝ)) 0) MeasureTheory.volume
      ((b : ℝ) - (a : ℝ)) ((a : ℝ) + (b : ℝ)) :=
    ((continuous_id.sub continuous_const).max continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hI1 : ∫ u in ((b : ℝ) - (a : ℝ))..((a : ℝ) + (b : ℝ)), u = 2 * (a : ℝ) * (b : ℝ) := by
    have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
      have h2 := HasDerivAt.div_const (HasDerivAt.mul h1 h1) 2
      convert h2 using 1
      · funext x; simp only [Pi.mul_apply]; ring
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hint1]
    ring
  have hI2 : ∫ u in ((b : ℝ) - (a : ℝ))..((a : ℝ) + (b : ℝ)), max (u - (k : ℝ)) 0 =
      (max ((a : ℝ) + (b : ℝ) - (k : ℝ)) 0) ^ 2 / 2 -
        (max ((b : ℝ) - (a : ℝ) - (k : ℝ)) 0) ^ 2 / 2 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_half_posPart_sq (k : ℝ) u) hint2
  rw [hI1, hI2]
  unfold rectangleMassFour
  have hposCast : ∀ t : ℤ, ((max t 0 ^ 2 : ℤ) : ℝ) = (max (t : ℝ) 0) ^ 2 := by
    intro t
    push_cast
    rfl
  change 4 * ((1 / 2 : ℝ) * (2 * (a : ℝ) * (b : ℝ) -
      ((max ((a : ℝ) + (b : ℝ) - (k : ℝ)) 0) ^ 2 / 2 -
        (max ((b : ℝ) - (a : ℝ) - (k : ℝ)) 0) ^ 2 / 2))) =
    ((4 * (a : ℤ) * (b : ℤ) - max ((a : ℤ) + (b : ℤ) - k) 0 ^ 2 +
      max ((b : ℤ) - (a : ℤ) - k) 0 ^ 2 : ℤ) : ℝ)
  push_cast
  ring

/-- **Lemma 2 (Rectangle-Peeling Midpoint Inequality)**:
    For integers `0 ≤ a ≤ b` and `k ∈ ℤ`:
    1. `4 B_{a,b}(k) = 4 a b - (a + b - k)_+² + (b - a - k)_+²`,
    2. `4 D_{a,b}(k) - 4 B_{a,b}(k) = 𝟏{a+b-k > 0, b-a-k ≤ 0, a+b-k odd} ∈ {0, 1}`,
    3. `D_{a,b}(k) ≤ B_{a,b}(k + 1)`. -/
theorem rectangle_peeling_midpoint (a b : ℕ) (k : ℤ) (hab : a ≤ b) :
    4 * rectangleTrapezoidIntegral a b k = (rectangleMassFour a b k : ℝ) ∧
    4 * (rectangleMidpointSum a b k : ℝ) - 4 * rectangleTrapezoidIntegral a b k =
      (if 0 < (a : ℤ) + b - k ∧ (b : ℤ) - a - k ≤ 0 ∧ ((a : ℤ) + b - k) % 2 = 1 then (1 : ℝ) else 0) ∧
    (rectangleMidpointSum a b k : ℝ) ≤ rectangleTrapezoidIntegral a b (k + 1) := by
  refine ⟨four_mul_rectangleTrapezoidIntegral_eq a b k, ?_, ?_⟩
  · rw [four_mul_rectangleTrapezoidIntegral_eq]
    have herr := rectangleMidpointError a b k hab
    have hcast : ((4 * rectangleMidpointSum a b k - rectangleMassFour a b k : ℤ) : ℝ) =
        ((if 0 < (a : ℤ) + b - k ∧ (b : ℤ) - a - k ≤ 0 ∧ ((a : ℤ) + b - k) % 2 = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) herr
    push_cast at hcast
    split_ifs at hcast ⊢ <;> linarith
  · have hle := rectangleMidpoint_le_massFour_succ a b k hab
    have hcast : ((4 * rectangleMidpointSum a b k : ℤ) : ℝ) ≤ ((rectangleMassFour a b (k + 1) : ℤ) : ℝ) :=
      Int.cast_le.mpr hle
    rw [← four_mul_rectangleTrapezoidIntegral_eq a b (k + 1)] at hcast
    push_cast at hcast
    linarith

/-- **L-Chain Peeling Bound**: For any finite sets `A, B, K ⊂ ℤ` with `|A| ≤ |B|`,
    the number of pairs `(x, y) ∈ A × B` with `x + y ∈ K` is at most `D_{|A|, |B|}(|K|)`. -/
theorem lchain_peeling_card_le (A B K : Finset ℤ) (hab : A.card ≤ B.card) :
    (((A ×ˢ B).filter (fun p => p.1 + p.2 ∈ K)).card : ℤ) ≤
      rectangleMidpointSum A.card B.card (K.card : ℤ) := by
  generalize ha : A.card = a
  generalize hb : B.card = b
  rw [ha, hb] at hab
  induction a generalizing A B b with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp ha
    simp [hA, rectangleMidpointSum]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ := A.min' hAne
      let y₁ := B.max' hBne
      have hx₀ : x₀ ∈ A := Finset.min'_mem A hAne
      have hy₁ : y₁ ∈ B := Finset.max'_mem B hBne
      let A' := A.erase x₀
      let B' := B.erase y₁
      have hA'card : A'.card = a := by rw [Finset.card_erase_of_mem hx₀, ha]; omega
      have hB'card : B'.card = b := by rw [Finset.card_erase_of_mem hy₁, hb]; omega
      let L : Finset (ℤ × ℤ) := ({x₀} ×ˢ B) ∪ (A' ×ˢ {y₁})
      have hdisj_AB : Disjoint (A' ×ˢ B') L := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, A', B', Finset.mem_erase] at h1
        simp only [L, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h2
        rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact h1.1.1 rfl
        · exact h1.2.1 rfl
      have hunion : A ×ˢ B = (A' ×ˢ B') ∪ L := by
        ext ⟨x, y⟩
        simp only [Finset.mem_product, Finset.mem_union, L, A', B', Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hy⟩
          by_cases hxeq : x = x₀
          · exact Or.inr (Or.inl ⟨hxeq, hy⟩)
          · by_cases hyeq : y = y₁
            · exact Or.inr (Or.inr ⟨⟨hxeq, hx⟩, hyeq⟩)
            · exact Or.inl ⟨⟨hxeq, hx⟩, ⟨hyeq, hy⟩⟩
        · rintro (⟨⟨_, hx⟩, ⟨_, hy⟩⟩ | ⟨rfl, hy⟩ | ⟨⟨_, hx⟩, rfl⟩)
          · exact ⟨hx, hy⟩
          · exact ⟨hx₀, hy⟩
          · exact ⟨hx, hy₁⟩
      have hLcard : L.card = a + b + 1 := by
        have hdisjL : Disjoint ({x₀} ×ˢ B) (A' ×ˢ {y₁}) := by
          rw [Finset.disjoint_left]
          intro ⟨x, y⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_singleton, A', Finset.mem_erase] at h1 h2
          exact h2.1.1 h1.1
        rw [Finset.card_union_of_disjoint hdisjL, Finset.card_product, Finset.card_product,
            Finset.card_singleton, Finset.card_singleton, hb, hA'card]
        omega
      -- The sum map `(x, y) ↦ x + y` is injective on `L`
      have hLinj : Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2) (L : Set (ℤ × ℤ)) := by
        intro ⟨x, y⟩ h1 ⟨x', y'⟩ h2 hsum
        simp only [Finset.mem_coe, L, Finset.mem_union, Finset.mem_product,
          Finset.mem_singleton, A', Finset.mem_erase] at h1 h2
        rcases h1 with ⟨rfl, hy⟩ | ⟨⟨hxne, hx⟩, rfl⟩ <;>
        rcases h2 with ⟨rfl, hy'⟩ | ⟨⟨hx'ne, hx'⟩, rfl⟩
        · have : y = y' := by linarith
          subst this; rfl
        · have hx0_lt : x₀ < x' := lt_of_le_of_ne (Finset.min'_le A x' hx') (Ne.symm hx'ne)
          have hy_le : y ≤ y₁ := Finset.le_max' B y hy
          linarith
        · have hx0_lt : x₀ < x := lt_of_le_of_ne (Finset.min'_le A x hx) (Ne.symm hxne)
          have hy'_le : y' ≤ y₁ := Finset.le_max' B y' hy'
          linarith
        · have : x = x' := by linarith
          subst this; rfl
      -- Therefore `|(L.filter (sum ∈ K))| ≤ min |K| |L|`
      have hLfilt : ((L.filter (fun p => p.1 + p.2 ∈ K)).card : ℤ) ≤
          min (K.card : ℤ) ((a : ℤ) + (b : ℤ) + 1) := by
        have h1 : (L.filter (fun p => p.1 + p.2 ∈ K)).card ≤ L.card := Finset.card_filter_le _ _
        have h2 : (L.filter (fun p => p.1 + p.2 ∈ K)).card ≤ K.card := by
          have himg : (L.filter (fun p => p.1 + p.2 ∈ K)).image (fun p => p.1 + p.2) ⊆ K := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
            exact (Finset.mem_filter.mp hp).2
          have hsub : ((L.filter (fun p => p.1 + p.2 ∈ K) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ (L : Set (ℤ × ℤ)) := by
            intro p hp
            exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
          have hcard := Finset.card_image_of_injOn (hLinj.mono hsub)
          rw [← hcard]
          exact Finset.card_le_card himg
        rw [le_min_iff]
        refine ⟨by exact_mod_cast h2, ?_⟩
        have h1' : (L.filter (fun p => p.1 + p.2 ∈ K)).card ≤ a + b + 1 := hLcard ▸ h1
        exact_mod_cast h1'
      -- Combine with induction hypothesis on `A' × B'`
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj_AB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hih := ih A' B' hA'card b (by omega) hB'card
      have hstep : rectangleMidpointSum (a + 1) (b + 1) (K.card : ℤ) =
          rectangleMidpointSum a b (K.card : ℤ) + min (K.card : ℤ) ((a : ℤ) + (b : ℤ) + 1) := by
        unfold rectangleMidpointSum
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; ring
        · congr 1; ring
      rw [hstep]
      push_cast
      linarith

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
