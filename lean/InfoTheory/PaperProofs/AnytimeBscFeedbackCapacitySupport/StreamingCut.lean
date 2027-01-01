import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.ThreeMsgAndBzh

/-!
# Age-Weighted Maximum-Cut Streaming Code (Theorem 2), Corollary 1, and Theorem 1

This module proves:
1. **Theorem 2(a)** (`thm_streaming_cut_a`): Deterministic age-weighted maximum-cut
   streaming code achieving the individual-sequence simultaneous-prefix bound at any
   `0 < α < E(ρ, s) - ρ * R` for all `ρ > 0`, `s ∈ (0, 1)`, `R ∈ (0, 1)`.
2. **Theorem 2(c)** (`thm_streaming_cut_c`): Streaming sphere-packing floor
   `α*(R) ≥ E_≤3(q, R)` for `R ∈ (0, C)`, `R_tan < R₃ < R_crit`, and
   `α*(R) ≥ E_sp(q, R) ≥ E_f(q, R)` on `[R₃(q), C)`.
3. **Corollary 1** (`cor_sqrt_rate`): Elementary `O_q(√R)` zero-rate achievability
   `0 ≤ F₃(q) - α*(R) ≤ (2 L / √(27 ln 2)) √R + C_q * R`.
4. **Theorem 1** (`thm_zero_rate`): Exact zero-rate threshold `lim_{R ↓ 0} α*(R) = F₃(q)`,
   `C_any(α) > 0` on `(0, F₃(q))`, `C_any(α) = 0` on `(F₃(q), ∞)`, and strict no-feedback
   separation `α ≤ D/2 < F₃(q)` with `C_any^nf(α) = 0` on `(D/2, ∞)`.
-/

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport

open Real
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Finite-Graph Maximum Cut and Half-Cut Property -/

/-- Cut weight of a bipartition `cut : V → Bool` on a finite vertex set with symmetric
nonnegative edge weights `w : V → V → ℝ`. -/
def cutWeight {V : Type*} [Fintype V] (w : V → V → ℝ) (cut : V → Bool) : ℝ :=
  ∑ u : V, ∑ v : V, if cut u ≠ cut v then w u v else 0

/-- For any finite vertex set `V` and symmetric nonnegative weights `w` with `w u u = 0`,
there exists a deterministic maximum cut such that for every `u ∈ V`, at least half of
the incident weight `∑_{v ≠ u} w u v` crosses the cut. -/
lemma exists_half_cut {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0) :
    ∃ cut : V → Bool, ∀ u : V,
      (∑ v : V, w u v) / 2 ≤ ∑ v : V, if cut u ≠ cut v then w u v else 0 := by
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := Finset.univ_nonempty
  obtain ⟨cut, _, hmax⟩ := Finset.exists_max_image Finset.univ (cutWeight w) hne
  refine ⟨cut, fun u => ?_⟩
  -- Flipping `cut u` to `!cut u` cannot increase `cutWeight w`
  let cut' : V → Bool := Function.update cut u (!cut u)
  have hle : cutWeight w cut' ≤ cutWeight w cut := hmax cut' (Finset.mem_univ cut')
  -- Compute cutWeight w cut' - cutWeight w cut = 2 * (same_side_u - opp_side_u)
  have hdiff : cutWeight w cut' - cutWeight w cut =
      2 * ((∑ v : V, if cut u = cut v then w u v else 0) -
           (∑ v : V, if cut u ≠ cut v then w u v else 0)) := by
    unfold cutWeight
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ x : V,
        (∑ y : V, if cut' x ≠ cut' y then w x y else 0) -
        (∑ y : V, if cut x ≠ cut y then w x y else 0) =
        ∑ y : V, ((if cut' x ≠ cut' y then w x y else 0) -
                  (if cut x ≠ cut y then w x y else 0)) := fun x => (Finset.sum_sub_distrib _ _).symm
    simp_rw [hsplit]
    -- Split outer sum into x = u and x ≠ u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hu_term :
        ∑ y : V, ((if cut' u ≠ cut' y then w u y else 0) - (if cut u ≠ cut y then w u y else 0)) =
        (∑ y : V, if cut u = cut y then w u y else 0) -
        (∑ y : V, if cut u ≠ cut y then w u y else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = u
      · subst hy; simp [hdiag]
      · simp only [cut', Function.update_self, Function.update_of_ne hy]
        cases cut u <;> cases cut y <;> simp
    have hother :
        ∑ x ∈ Finset.univ.erase u, ∑ y : V,
          ((if cut' x ≠ cut' y then w x y else 0) - (if cut x ≠ cut y then w x y else 0)) =
        (∑ x : V, if cut u = cut x then w u x else 0) -
        (∑ x : V, if cut u ≠ cut x then w u x else 0) := by
      have hinner : ∀ x ∈ Finset.univ.erase u,
          ∑ y : V, ((if cut' x ≠ cut' y then w x y else 0) - (if cut x ≠ cut y then w x y else 0)) =
          (if cut u = cut x then w u x else 0) - (if cut u ≠ cut x then w u x else 0) := by
        intro x hx
        have hxu : x ≠ u := Finset.ne_of_mem_erase hx
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hrest : ∑ y ∈ Finset.univ.erase u,
            ((if cut' x ≠ cut' y then w x y else 0) - (if cut x ≠ cut y then w x y else 0)) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hyu : y ≠ u := Finset.ne_of_mem_erase hy
          simp [cut', Function.update_of_ne hxu, Function.update_of_ne hyu]
        rw [hrest, add_zero]
        simp only [cut', Function.update_self, Function.update_of_ne hxu, hsym x u]
        cases cut u <;> cases cut x <;> simp
      rw [Finset.sum_congr rfl hinner]
      have h0 : ((if cut u = cut u then w u u else 0) - (if cut u ≠ cut u then w u u else 0)) = 0 := by
        simp [hdiag]
      have hadd := Finset.add_sum_erase Finset.univ
        (fun x => (if cut u = cut x then w u x else 0) - (if cut u ≠ cut x then w u x else 0))
        (Finset.mem_univ u)
      rw [h0, zero_add] at hadd
      rw [hadd, Finset.sum_sub_distrib]
    rw [hu_term, hother]; ring
  have hsum_all : (∑ v : V, if cut u = cut v then w u v else 0) +
      (∑ v : V, if cut u ≠ cut v then w u v else 0) = ∑ v : V, w u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : cut u = cut v <;> simp [h]
  linarith

/-! ### 2. Scalar Contraction Function `g(h) ≤ 2^(-E(ρ, s))` on `[1/2, 1]` -/

/-- For any `q ∈ (0, 1/2)`, `ρ > 0`, `s ∈ (0, 1)`, and `h ∈ [1/2, 1]`,
`p (1 - h + h (q/p)^(s/ρ))^ρ + q (1 - h + h (p/q)^(s/ρ))^ρ ≤ max(A(s), B(ρ, s)) = 2^(-E(ρ, s))`. -/
lemma g_contraction_le {q ρ s h : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1)
    (hh_lo : 1 / 2 ≤ h) (hh_hi : h ≤ 1) :
    (1 - q) * (1 - h + h * (q / (1 - q)) ^ (s / ρ)) ^ ρ +
    q * (1 - h + h * ((1 - q) / q) ^ (s / ρ)) ^ ρ ≤
      (2 : ℝ) ^ (-E_cut q ρ s) := by
  have hp : 0 < 1 - q := by linarith
  set η := s / ρ
  have hη : 0 < η := div_pos hs0 hρ0
  set a := (q / (1 - q)) ^ η
  have ha0 : 0 < a := Real.rpow_pos_of_pos (div_pos hq0 hp) _
  have ha1 : a < 1 := Real.rpow_lt_one (div_pos hq0 hp).le ((div_lt_one hp).mpr (by linarith)) hη
  have ha_inv : ((1 - q) / q) ^ η = a⁻¹ := by
    simp only [a]; rw [← Real.inv_rpow (div_pos hq0 hp).le, inv_div]
  rw [ha_inv]
  -- Rewrite 2^(-E_cut q ρ s) = max (A_cut q s) (B_cut q ρ s)
  have hmax_pos : 0 < max (A_cut q s) (B_cut q ρ s) :=
    lt_max_of_lt_left (A_cut_pos hq0 (by linarith) s)
  have h2E : (2 : ℝ) ^ (-E_cut q ρ s) = max (A_cut q s) (B_cut q ρ s) := by
    unfold E_cut
    rw [neg_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold log2
    rw [mul_div_cancel₀ _ (ne_of_gt log2_pos_denom), Real.exp_log hmax_pos]
  rw [h2E]
  let g : ℝ → ℝ := fun t =>
    (1 - q) * (1 - t + t * a) ^ ρ + q * (1 - t + t * a⁻¹) ^ ρ
  -- Compute g(1/2) = B_cut and g(1) = A_cut
  have hg_half : g (1 / 2) = B_cut q ρ s := by
    simp only [g]
    have h1 : (1 : ℝ) - 1 / 2 + 1 / 2 * a = (1 + a) / 2 := by ring
    have h2 : (1 : ℝ) - 1 / 2 + 1 / 2 * a⁻¹ = a⁻¹ * ((1 + a) / 2) := by
      field_simp [ha0.ne']; ring
    rw [h1, h2, Real.mul_rpow (inv_nonneg.mpr ha0.le) (by positivity)]
    have haρ : (a⁻¹) ^ ρ = ((1 - q) / q) ^ s := by
      rw [Real.inv_rpow ha0.le]
      simp only [a, η]
      rw [← Real.rpow_mul (div_pos hq0 hp).le, div_mul_cancel₀ _ hρ0.ne',
        ← Real.inv_rpow (div_pos hq0 hp).le, inv_div]
    have h1a : (1 + a) / 2 = ((1 - q) ^ η + q ^ η) / (2 * (1 - q) ^ η) := by
      simp only [a]
      rw [Real.div_rpow hq0.le hp.le]
      have hne : (1 - q) ^ η ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      field_simp [hne]
    rw [haρ, h1a, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hp _).le,
      ← Real.rpow_mul hp.le, show η * ρ = s from div_mul_cancel₀ s hρ0.ne']
    unfold B_cut
    have hfactor : ((1 - q) + q * ((1 - q) / q) ^ s) / (1 - q) ^ s =
        (1 - q) ^ (1 - s) + q ^ (1 - s) := by
      rw [Real.div_rpow hp.le hq0.le, Real.rpow_sub hp, Real.rpow_one,
        Real.rpow_sub hq0, Real.rpow_one]
      have hpne : (1 - q) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      have hqne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      field_simp [hpne, hqne]
    calc (1 - q) * (((1 - q) ^ η + q ^ η) ^ ρ / ((2 : ℝ) ^ ρ * (1 - q) ^ s)) +
          q * (((1 - q) / q) ^ s * (((1 - q) ^ η + q ^ η) ^ ρ / ((2 : ℝ) ^ ρ * (1 - q) ^ s)))
        = (((1 - q) + q * ((1 - q) / q) ^ s) / (1 - q) ^ s) *
          (((1 - q) ^ η + q ^ η) ^ ρ / (2 : ℝ) ^ ρ) := by ring
      _ = ((1 - q) ^ (1 - s) + q ^ (1 - s)) *
          (((1 - q) ^ (s / ρ) + q ^ (s / ρ)) / 2) ^ ρ := by
          rw [hfactor, Real.div_rpow (by positivity) (by norm_num)]
  have hg_one : g 1 = A_cut q s := by
    simp only [g, a, η]
    have h1 : (1 : ℝ) - 1 + 1 * (q / (1 - q)) ^ (s / ρ) = (q / (1 - q)) ^ (s / ρ) := by ring
    have h2 : (1 : ℝ) - 1 + 1 * ((q / (1 - q)) ^ (s / ρ))⁻¹ =
        ((q / (1 - q)) ^ (s / ρ))⁻¹ := by ring
    rw [h1, h2, ← Real.rpow_mul (div_pos hq0 hp).le, div_mul_cancel₀ _ hρ0.ne',
      Real.inv_rpow (by positivity), ← Real.rpow_mul (div_pos hq0 hp).le,
      div_mul_cancel₀ _ hρ0.ne', Real.div_rpow hq0.le hp.le, inv_div]
    unfold A_cut
    rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_sub hq0, Real.rpow_one]
    have hpne : (1 - q) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hqne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    field_simp [hpne, hqne]
  rcases le_or_gt 1 ρ with hρ1 | hρ1
  · -- Case ρ ≥ 1: g is convex on [1/2, 1], so g(h) ≤ max(g(1/2), g(1))
    set θ := 2 * h - 1
    have hθ0 : 0 ≤ θ := by linarith
    have hθ1 : θ ≤ 1 := by linarith
    have hh_eq : h = (1 - θ) * (1 / 2) + θ * 1 := by simp only [θ]; ring
    have hconv := convexOn_rpow hρ1
    have h1 := hconv.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 - 1 / 2 + 1 / 2 * a))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 - 1 + 1 * a))
      (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    have h2 := hconv.2 (Set.mem_Ici.mpr (by
        have := inv_pos.mpr ha0; linarith : (0 : ℝ) ≤ 1 - 1 / 2 + 1 / 2 * a⁻¹))
      (Set.mem_Ici.mpr (by have := inv_pos.mpr ha0; linarith : (0 : ℝ) ≤ 1 - 1 + 1 * a⁻¹))
      (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    have harg1 : (1 - θ) * (1 - 1 / 2 + 1 / 2 * a) + θ * (1 - 1 + 1 * a) = 1 - h + h * a := by
      simp only [θ]; ring
    have harg2 : (1 - θ) * (1 - 1 / 2 + 1 / 2 * a⁻¹) + θ * (1 - 1 + 1 * a⁻¹) = 1 - h + h * a⁻¹ := by
      simp only [θ]; ring
    rw [harg1] at h1
    rw [harg2] at h2
    have hg_le : g h ≤ (1 - θ) * g (1 / 2) + θ * g 1 := by
      simp only [g]
      nlinarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left h2 hq0.le]
    rw [hg_half, hg_one] at hg_le
    calc g h ≤ (1 - θ) * B_cut q ρ s + θ * A_cut q s := hg_le
      _ ≤ (1 - θ) * max (A_cut q s) (B_cut q ρ s) + θ * max (A_cut q s) (B_cut q ρ s) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
          · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0
      _ = max (A_cut q s) (B_cut q ρ s) := by ring
  · -- Case 0 < ρ < 1: g is strictly decreasing on [1/2, 1], so g(h) ≤ g(1/2) = B_cut ≤ max
    have hg_deriv : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
        HasDerivAt g
          ((1 - q) * (ρ * (1 - t + t * a) ^ (ρ - 1) * (a - 1)) +
           q * (ρ * (1 - t + t * a⁻¹) ^ (ρ - 1) * (a⁻¹ - 1))) t := by
      intro t ht
      have hpos1 : 0 < 1 - t + t * a := by nlinarith [ht.1, ht.2]
      have hpos2 : 0 < 1 - t + t * a⁻¹ := by have := inv_pos.mpr ha0; nlinarith [ht.1, ht.2]
      have hd1 : HasDerivAt (fun u => 1 - u + u * a) (a - 1) t := by
        exact (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          ((hasDerivAt_id' t).mul_const a)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u => 1 - u + u * a⁻¹) (a⁻¹ - 1) t := by
        exact (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
          ((hasDerivAt_id' t).mul_const a⁻¹)).congr_deriv (by ring)
      exact (((hd1.rpow_const (Or.inl hpos1.ne')).const_mul (1 - q)).fun_add
        ((hd2.rpow_const (Or.inl hpos2.ne')).const_mul q)).congr_deriv (by ring)
    have hg'_neg : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
        (1 - q) * (ρ * (1 - t + t * a) ^ (ρ - 1) * (a - 1)) +
        q * (ρ * (1 - t + t * a⁻¹) ^ (ρ - 1) * (a⁻¹ - 1)) < 0 := by
      intro t ht
      have hpos1 : 0 < 1 - t + t * a := by nlinarith [ht.1, ht.2]
      have hpos_half1 : 0 < (1 + a) / 2 := by linarith
      have hle1 : 1 - t + t * a ≤ (1 + a) / 2 := by nlinarith [ht.1, ha1]
      have hpow1 : ((1 + a) / 2) ^ (ρ - 1) ≤ (1 - t + t * a) ^ (ρ - 1) :=
        Real.rpow_le_rpow_of_nonpos hpos1 hle1 (by linarith)
      have hpos_half2 : 0 < (1 + a⁻¹) / 2 := by have := inv_pos.mpr ha0; linarith
      have ha_inv_gt : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
      have hle2 : (1 + a⁻¹) / 2 ≤ 1 - t + t * a⁻¹ := by nlinarith [ht.1]
      have hpow2 : (1 - t + t * a⁻¹) ^ (ρ - 1) ≤ ((1 + a⁻¹) / 2) ^ (ρ - 1) :=
        Real.rpow_le_rpow_of_nonpos hpos_half2 hle2 (by linarith)
      have hterm1 : (1 - q) * (ρ * (1 - t + t * a) ^ (ρ - 1) * (a - 1)) ≤
          (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) := by
        have hneg : ρ * (a - 1) < 0 := mul_neg_of_pos_of_neg hρ0 (by linarith)
        nlinarith [mul_le_mul_of_nonpos_right hpow1 hneg.le]
      have hterm2 : q * (ρ * (1 - t + t * a⁻¹) ^ (ρ - 1) * (a⁻¹ - 1)) ≤
          q * (ρ * ((1 + a⁻¹) / 2) ^ (ρ - 1) * (a⁻¹ - 1)) := by
        have hpos_c : 0 < ρ * (a⁻¹ - 1) := mul_pos hρ0 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hpow2 hpos_c.le]
      have hhalf_eq :
          (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) +
          q * (ρ * ((1 + a⁻¹) / 2) ^ (ρ - 1) * (a⁻¹ - 1)) =
          ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) * (1 - q) * (1 - (q / (1 - q)) ^ (1 - s)) := by
        have h2 : (1 + a⁻¹) / 2 = a⁻¹ * ((1 + a) / 2) := by field_simp [ha0.ne']; ring
        rw [h2, Real.mul_rpow (inv_nonneg.mpr ha0.le) hpos_half1.le, Real.inv_rpow ha0.le]
        have ha_inv_sub : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp [ha0.ne']; ring
        rw [ha_inv_sub]
        have ha_pow : (a ^ (ρ - 1))⁻¹ * a⁻¹ = ((1 - q) / q) ^ s := by
          rw [← mul_inv, ← Real.rpow_add_one ha0.ne', sub_add_cancel]
          simp only [a, η]
          rw [← Real.rpow_mul (div_pos hq0 hp).le, div_mul_cancel₀ _ hρ0.ne',
            ← Real.inv_rpow (div_pos hq0 hp).le, inv_div]
        have hqp : q * ((1 - q) / q) ^ s = (1 - q) * (q / (1 - q)) ^ (1 - s) := by
          rw [Real.div_rpow hp.le hq0.le, Real.div_rpow hq0.le hp.le,
            Real.rpow_sub hq0, Real.rpow_one, Real.rpow_sub hp, Real.rpow_one]
          have hpne : (1 - q) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
          have hqne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
          field_simp [hpne, hqne]
        calc (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) +
              q * (ρ * ((a ^ (ρ - 1))⁻¹ * ((1 + a) / 2) ^ (ρ - 1)) * (-(a - 1) * a⁻¹))
            = ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) *
                ((1 - q) - q * ((a ^ (ρ - 1))⁻¹ * a⁻¹)) := by ring
          _ = ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) *
                ((1 - q) - (1 - q) * (q / (1 - q)) ^ (1 - s)) := by rw [ha_pow, hqp]
          _ = ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) * (1 - q) *
                (1 - (q / (1 - q)) ^ (1 - s)) := by ring
      have hhalf_neg : (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) +
          q * (ρ * ((1 + a⁻¹) / 2) ^ (ρ - 1) * (a⁻¹ - 1)) < 0 := by
        rw [hhalf_eq]
        have h1 : 0 < ρ * ((1 + a) / 2) ^ (ρ - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hpos_half1 _)
        have h3 : 0 < 1 - (q / (1 - q)) ^ (1 - s) := by
          have := Real.rpow_lt_one (div_pos hq0 hp).le ((div_lt_one hp).mpr (by linarith [hq1])) (sub_pos.mpr hs1)
          linarith
        nlinarith [mul_neg_of_pos_of_neg h1 (show a - 1 < 0 by linarith), mul_pos hp h3]
      linarith
    have hanti : AntitoneOn g (Set.Icc (1 / 2 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact (hg'_neg t ⟨ht.1.le, ht.2.le⟩).le
    have hle : g h ≤ g (1 / 2) := hanti ⟨le_rfl, by norm_num⟩ ⟨hh_lo, hh_hi⟩ hh_lo
    rw [hg_half] at hle
    exact hle.trans (le_max_right _ _)

/-! ### 3. Age-Weighted Maximum-Cut Streaming Encoder Construction -/

/-- 1-indexed first differing coordinate of two distinct bit-vectors `u ≠ v : Fin k → Bool`. -/
def firstDiff {k : ℕ} (u v : Fin k → Bool) (h : u ≠ v) : ℕ :=
  let S : Finset (Fin k) := Finset.univ.filter fun i => u i ≠ v i
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply h; ext i
    by_contra hne_i
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
    rw [hempty] at this; exact Finset.notMem_empty i this
  (S.min' hne).1 + 1

lemma firstDiff_symm {k : ℕ} (u v : Fin k → Bool) (h : u ≠ v) :
    firstDiff u v h = firstDiff v u h.symm := by
  unfold firstDiff
  congr 1
  have hS : (Finset.univ.filter fun i : Fin k => u i ≠ v i) =
      (Finset.univ.filter fun i : Fin k => v i ≠ u i) := by
    ext i; simp [ne_comm]
  simp only [hS]

lemma firstDiff_le_of_ne {k : ℕ} (u v : Fin k → Bool) (h : u ≠ v) (i : Fin k) (hi : u i ≠ v i) :
    firstDiff u v h ≤ i.1 + 1 := by
  unfold firstDiff
  have hmem : i ∈ Finset.univ.filter (fun j : Fin k => u j ≠ v j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hmin := Finset.min'_le (Finset.univ.filter fun j : Fin k => u j ≠ v j) i hmem
  exact Nat.add_le_add_right hmin 1

lemma firstDiff_snoc_of_init_ne {k : ℕ} (u v : Fin k → Bool) (bu bv : Bool) (h : u ≠ v) :
    firstDiff (Fin.snoc (α := fun _ => Bool) u bu) (Fin.snoc (α := fun _ => Bool) v bv)
      (fun heq => h (by ext i; have := congr_fun heq i.castSucc; simpa using this)) =
    firstDiff u v h := by
  unfold firstDiff
  set S₁ := Finset.univ.filter fun i : Fin (k + 1) =>
    Fin.snoc (α := fun _ => Bool) u bu i ≠ Fin.snoc (α := fun _ => Bool) v bv i
  set S₀ := Finset.univ.filter fun i : Fin k => u i ≠ v i
  have hne₀ : S₀.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply h; ext i; by_contra hne_i
    have : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
    rw [hempty] at this; exact Finset.notMem_empty i this
  have hne₁ : S₁.Nonempty := by
    obtain ⟨i, hi⟩ := hne₀
    exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hi).2⟩⟩
  have hle1 : (S₁.min' hne₁).1 ≤ (S₀.min' hne₀).1 := by
    have hmem : (S₀.min' hne₀).castSucc ∈ S₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using (Finset.mem_filter.mp (Finset.min'_mem S₀ hne₀)).2
    exact Finset.min'_le S₁ _ hmem
  have hlt_k : (S₁.min' hne₁).1 < k := lt_of_le_of_lt hle1 (S₀.min' hne₀).2
  have hle2 : (S₀.min' hne₀).1 ≤ (S₁.min' hne₁).1 := by
    let idx : Fin k := ⟨(S₁.min' hne₁).1, hlt_k⟩
    have hmem : idx ∈ S₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := (Finset.mem_filter.mp (Finset.min'_mem S₁ hne₁)).2
      have hcast : idx.castSucc = S₁.min' hne₁ := Fin.ext rfl
      rw [← hcast] at h1
      simpa using h1
    exact Finset.min'_le S₀ idx hmem
  change (S₁.min' hne₁).1 + 1 = (S₀.min' hne₀).1 + 1
  omega

lemma firstDiff_snoc_same_init {k : ℕ} (u : Fin k → Bool) (bu bv : Bool) (h : bu ≠ bv) :
    firstDiff (Fin.snoc (α := fun _ => Bool) u bu) (Fin.snoc (α := fun _ => Bool) u bv)
      (fun heq => h (by have := congr_fun heq (Fin.last k); simpa using this)) = k + 1 := by
  unfold firstDiff
  set S₁ := Finset.univ.filter fun i : Fin (k + 1) =>
    Fin.snoc (α := fun _ => Bool) u bu i ≠ Fin.snoc (α := fun _ => Bool) u bv i
  have hS : S₁ = {Fin.last k} := by
    ext i
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [h]
    · simp
  have hne : S₁.Nonempty := by rw [hS]; exact Finset.singleton_nonempty _
  have hmin : S₁.min' hne = Fin.last k := by
    have hmem : S₁.min' hne ∈ ({Fin.last k} : Finset (Fin (k + 1))) := hS ▸ Finset.min'_mem S₁ hne
    exact Finset.mem_singleton.mp hmem
  change (S₁.min' hne).1 + 1 = k + 1
  simp [hmin]

/-- Age weight `a_{uv}(t) = 2^(α (t - s_j) / ρ)` for distinct prefixes `u, v ∈ {0,1}^{k_t}`
whose first differing bit is `j = firstDiff u v`. -/
noncomputable def ageWeight (R α ρ : ℝ) (t : ℕ)
    (u v : Fin (bitsAvailable R t) → Bool) : ℝ :=
  if h : u ≠ v then
    (2 : ℝ) ^ (α * ((t : ℝ) - (arrivalTime R (firstDiff u v h) : ℝ)) / ρ)
  else 0

lemma ageWeight_symm (R α ρ : ℝ) (t : ℕ) (u v : Fin (bitsAvailable R t) → Bool) :
    ageWeight R α ρ t u v = ageWeight R α ρ t v u := by
  unfold ageWeight
  by_cases h : u = v
  · subst h; simp
  · rw [dif_pos h, dif_pos (Ne.symm h), firstDiff_symm u v h]

lemma ageWeight_self (R α ρ : ℝ) (t : ℕ) (u : Fin (bitsAvailable R t) → Bool) :
    ageWeight R α ρ t u u = 0 := by
  simp [ageWeight]

lemma ageWeight_nonneg (R α ρ : ℝ) (t : ℕ) (u v : Fin (bitsAvailable R t) → Bool) :
    0 ≤ ageWeight R α ρ t u v := by
  unfold ageWeight
  split_ifs
  · positivity
  · exact le_rfl

/-- Prefix-encoder family up to horizon `t`: maps each step `j < t` to an encoding function. -/
abbrev PartialAnytimeEnc (R : ℝ) (t : ℕ) :=
  (j : Fin t) → (Fin (bitsAvailable R (j.1 + 1)) → Bool) → (Fin j.1 → Bool) → Bool

/-- Likelihood `w_u(y^t)` of a prefix `u : Fin (k_m) → Bool` (with `t ≤ m`) under a
partial encoder `enc` up to time `t`. -/
noncomputable def partialLikelihood {R : ℝ} (hR : 0 ≤ R) (q : ℝ) {t m : ℕ} (htm : t ≤ m)
    (enc : PartialAnytimeEnc R t) (u : Fin (bitsAvailable R m) → Bool) (y : Fin t → Bool) : ℝ :=
  ∏ j : Fin t,
    if y j = enc j (finPrefix (bitsAvailable_mono hR (Nat.succ_le_of_lt (lt_of_lt_of_le j.2 htm))) u)
        (prefixOf y j)
    then (1 - q) else q

lemma partialLikelihood_pos {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t m : ℕ} (htm : t ≤ m) (enc : PartialAnytimeEnc R t)
    (u : Fin (bitsAvailable R m) → Bool) (y : Fin t → Bool) :
    0 < partialLikelihood hR q htm enc u y := by
  unfold partialLikelihood
  refine Finset.prod_pos fun j _ => ?_
  split_ifs <;> linarith

/-- One step of the age-weighted maximum-cut encoder: given the partial encoder up to time `t`,
produces the encoding map at channel use `t + 1` (0-indexed `t`) together with its half-cut
property. -/
noncomputable def maxCutStep {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ) (t : ℕ)
    (enc_prev : PartialAnytimeEnc R t) :
    { f : (Fin (bitsAvailable R (t + 1)) → Bool) → (Fin t → Bool) → Bool //
      ∀ (y : Fin t → Bool) (u : Fin (bitsAvailable R (t + 1)) → Bool),
        let w := fun a b => ageWeight R α ρ (t + 1) a b *
          (partialLikelihood hR q (Nat.le_succ t) enc_prev a y *
           partialLikelihood hR q (Nat.le_succ t) enc_prev b y) ^ (s / ρ)
        (∑ v, w u v) / 2 ≤ ∑ v, if f u y ≠ f v y then w u v else 0 } := by
  choose cut hcut using fun (y : Fin t → Bool) =>
    exists_half_cut (V := Fin (bitsAvailable R (t + 1)) → Bool)
      (fun a b => ageWeight R α ρ (t + 1) a b *
        (partialLikelihood hR q (Nat.le_succ t) enc_prev a y *
         partialLikelihood hR q (Nat.le_succ t) enc_prev b y) ^ (s / ρ))
      (fun a b => by rw [ageWeight_symm, mul_comm (partialLikelihood _ _ _ _ a y)])
      (fun a => by simp [ageWeight_self])
  exact ⟨fun u y => cut y u, fun y u => hcut y u⟩

/-- Recursive construction of the partial age-weighted max-cut encoder up to any time `t`. -/
noncomputable def streamingMaxCutPartial {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ) :
    (t : ℕ) → PartialAnytimeEnc R t
  | 0 => fun j => Fin.elim0 j
  | t + 1 => fun j =>
      Fin.lastCases
        (maxCutStep hR q α ρ s t (streamingMaxCutPartial hR q α ρ s t)).1
        (streamingMaxCutPartial hR q α ρ s t)
        j

/-- Consistency: `streamingMaxCutPartial` at step `j < t₁ ≤ t₂` does not depend on horizon. -/
lemma streamingMaxCutPartial_cohere {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (j : Fin t₁) :
    streamingMaxCutPartial hR q α ρ s t₂ ⟨j.1, lt_of_lt_of_le j.2 h⟩ =
      streamingMaxCutPartial hR q α ρ s t₁ j := by
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := Nat.eq_zero_of_le_zero h
    subst ht1; exact Fin.elim0 j
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : t₁ ≤ n := Nat.lt_succ_iff.mp hlt
      change streamingMaxCutPartial hR q α ρ s (n + 1) (⟨j.1, lt_of_lt_of_le j.2 hle⟩ : Fin n).castSucc = _
      conv_lhs => unfold streamingMaxCutPartial
      dsimp only
      rw [Fin.lastCases_castSucc]
      exact ih hle

/-- Full deterministic age-weighted maximum-cut streaming code (encoder + ML decoder). -/
noncomputable def streamingMaxCutCode {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ) :
    AnytimeFeedbackCode R where
  enc j := (maxCutStep hR q α ρ s j (streamingMaxCutPartial hR q α ρ s j)).1
  dec t y :=
    let enc_t := streamingMaxCutPartial hR q α ρ s t
    have hne : (Finset.univ : Finset (Fin (bitsAvailable R t) → Bool)).Nonempty :=
      Finset.univ_nonempty
    (Finset.exists_max_image Finset.univ
      (fun u => partialLikelihood hR q le_rfl enc_t u y) hne).choose

lemma streamingMaxCutCode_enc_eq {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ) (t : ℕ) (j : Fin t) :
    (streamingMaxCutCode hR q α ρ s).enc j.1 = streamingMaxCutPartial hR q α ρ s t j := by
  have h1 := streamingMaxCutPartial_cohere hR q α ρ s (Nat.succ_le_of_lt j.2) (Fin.last j.1)
  have h2 : streamingMaxCutPartial hR q α ρ s (j.1 + 1) (Fin.last j.1) =
      (streamingMaxCutCode hR q α ρ s).enc j.1 := by
    simp [streamingMaxCutPartial, streamingMaxCutCode]
  exact h2.symm.trans h1.symm

lemma streamingMaxCutCode_prob_eq {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ) (t : ℕ)
    (u : Fin (bitsAvailable R t) → Bool) (y : Fin t → Bool) :
    anytimeBscProbPrefix hR q (streamingMaxCutCode hR q α ρ s) t u y =
      partialLikelihood hR q le_rfl (streamingMaxCutPartial hR q α ρ s t) u y := by
  unfold anytimeBscProbPrefix partialLikelihood
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [streamingMaxCutCode_enc_eq hR q α ρ s t j]

lemma streamingMaxCutCode_ml_ge {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ) (t : ℕ)
    (y : Fin t → Bool) (u : Fin (bitsAvailable R t) → Bool) :
    partialLikelihood hR q le_rfl (streamingMaxCutPartial hR q α ρ s t) u y ≤
      partialLikelihood hR q le_rfl (streamingMaxCutPartial hR q α ρ s t)
        ((streamingMaxCutCode hR q α ρ s).dec t y) y := by
  let enc_t := streamingMaxCutPartial hR q α ρ s t
  have hne : (Finset.univ : Finset (Fin (bitsAvailable R t) → Bool)).Nonempty := Finset.univ_nonempty
  exact (Finset.exists_max_image Finset.univ
    (fun v => partialLikelihood hR q le_rfl enc_t v y) hne).choose_spec.2 u (Finset.mem_univ u)

/-! ### 4. Proof of Theorem 2(a): Weighted Rival Potential Contraction & Unrolling -/

/-- Post-output weighted rival potential `H_t(y)` for true stream `b` at time `t`. -/
noncomputable def rivalPotential {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ)
    (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) : ℝ :=
  let enc_t := streamingMaxCutPartial hR q α ρ s t
  let u_t := streamPrefix b (bitsAvailable R t)
  ∑ v : Fin (bitsAvailable R t) → Bool,
    ageWeight R α ρ t u_t v *
      (partialLikelihood hR q le_rfl enc_t v y /
       partialLikelihood hR q le_rfl enc_t u_t y) ^ (s / ρ)

/-- Pre-output weighted rival potential `H_t^-(y^{t-1})` before observing `Y_t` (at step `t ≥ 1`). -/
noncomputable def rivalPotentialPre {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ)
    (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) : ℝ :=
  let enc_t := streamingMaxCutPartial hR q α ρ s t
  let u_next := streamPrefix b (bitsAvailable R (t + 1))
  ∑ v : Fin (bitsAvailable R (t + 1)) → Bool,
    ageWeight R α ρ (t + 1) u_next v *
      (partialLikelihood hR q (Nat.le_succ t) enc_t v y /
       partialLikelihood hR q (Nat.le_succ t) enc_t u_next y) ^ (s / ρ)

lemma rivalPotential_zero {R : ℝ} (hR : 0 ≤ R) (q α ρ s : ℝ) (b : ℕ → Bool) (y : Fin 0 → Bool) :
    rivalPotential hR q α ρ s b 0 y = 0 := by
  unfold rivalPotential
  refine Finset.sum_eq_zero fun v _ => ?_
  have hv : v = streamPrefix b (bitsAvailable R 0) := by
    ext i; rw [bitsAvailable_zero] at i; exact Fin.elim0 i
  rw [hv, ageWeight_self, zero_mul]

lemma rivalPotential_nonneg {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α ρ s : ℝ) (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) :
    0 ≤ rivalPotential hR q α ρ s b t y := by
  unfold rivalPotential
  refine Finset.sum_nonneg fun v _ => mul_nonneg (ageWeight_nonneg _ _ _ _ _ _) ?_
  exact Real.rpow_nonneg (div_nonneg
    (partialLikelihood_pos hR hq0 hq1 le_rfl _ v y).le
    (partialLikelihood_pos hR hq0 hq1 le_rfl _ _ y).le) _

lemma rivalPotentialPre_nonneg {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α ρ s : ℝ) (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) :
    0 ≤ rivalPotentialPre hR q α ρ s b t y := by
  unfold rivalPotentialPre
  refine Finset.sum_nonneg fun v _ => mul_nonneg (ageWeight_nonneg _ _ _ _ _ _) ?_
  exact Real.rpow_nonneg (div_nonneg
    (partialLikelihood_pos hR hq0 hq1 (Nat.le_succ t) _ v y).le
    (partialLikelihood_pos hR hq0 hq1 (Nat.le_succ t) _ _ y).le) _

/-- Exact 1-step conditional expectation contraction (eq. (19) of `main.tex`). -/
lemma rivalPotential_step_contraction {R : ℝ} (hR : 0 ≤ R) {q α ρ s : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hρ0 : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1)
    (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) :
    let code := streamingMaxCutCode hR q α ρ s
    let x_t := code.enc t (streamPrefix b (bitsAvailable R (t + 1))) y
    (if false = x_t then (1 - q) else q) * (rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y false)) ^ ρ +
    (if true = x_t then (1 - q) else q) * (rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y true)) ^ ρ ≤
      (2 : ℝ) ^ (-E_cut q ρ s) * (rivalPotentialPre hR q α ρ s b t y) ^ ρ := by
  intro code x_t
  have hp : 0 < 1 - q := by linarith
  set enc_t := streamingMaxCutPartial hR q α ρ s t
  set enc_succ := streamingMaxCutPartial hR q α ρ s (t + 1)
  set u_next := streamPrefix b (bitsAvailable R (t + 1))
  set Hpre := rivalPotentialPre hR q α ρ s b t y
  have hHpre_nn : 0 ≤ Hpre := rivalPotentialPre_nonneg hR hq0 (by linarith) α ρ s b t y
  -- Relate post-output likelihood at Fin.snoc y bit to pre-output likelihood
  have hlik_snoc : ∀ (v : Fin (bitsAvailable R (t + 1)) → Bool) (bit : Bool),
      partialLikelihood hR q le_rfl enc_succ v (Fin.snoc y bit) =
      partialLikelihood hR q (Nat.le_succ t) enc_t v y *
        (if bit = code.enc t v y then (1 - q) else q) := by
    intro v bit
    unfold partialLikelihood
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.snoc_castSucc, prefixOf_snoc_castSucc]
      have hco : enc_succ j.castSucc = enc_t j := by
        simp [enc_succ, enc_t, streamingMaxCutPartial]
      rw [hco]
    · rw [Fin.snoc_last, prefixOf_snoc_last]
      have hlast : enc_succ (Fin.last t) = code.enc t := by
        simp [enc_succ, streamingMaxCutPartial, code, streamingMaxCutCode]
      rw [hlast]
      have hfin : finPrefix (bitsAvailable_mono hR (Nat.succ_le_of_lt (lt_of_lt_of_le (Fin.last t).2 le_rfl))) v = v := by
        ext i; rfl
      rw [hfin]
  -- Define same-side and opposite-side pre-potential sums
  set S_same := ∑ v : Fin (bitsAvailable R (t + 1)) → Bool,
    if code.enc t u_next y = code.enc t v y then
      ageWeight R α ρ (t + 1) u_next v *
        (partialLikelihood hR q (Nat.le_succ t) enc_t v y /
         partialLikelihood hR q (Nat.le_succ t) enc_t u_next y) ^ (s / ρ)
    else 0
  set S_opp := ∑ v : Fin (bitsAvailable R (t + 1)) → Bool,
    if code.enc t u_next y ≠ code.enc t v y then
      ageWeight R α ρ (t + 1) u_next v *
        (partialLikelihood hR q (Nat.le_succ t) enc_t v y /
         partialLikelihood hR q (Nat.le_succ t) enc_t u_next y) ^ (s / ρ)
    else 0
  have hS_sum : S_same + S_opp = Hpre := by
    simp only [S_same, S_opp, Hpre, rivalPotentialPre]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : code.enc t u_next y = code.enc t v y
    · simp only [h, ne_eq, ↓reduceIte, not_true_eq_false, add_zero]; rfl
    · simp only [h, ne_eq, ↓reduceIte, not_false_eq_true, zero_add]; rfl
  have hS_opp_nn : 0 ≤ S_opp := Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact mul_nonneg (ageWeight_nonneg _ _ _ _ _ _) (Real.rpow_nonneg (div_nonneg
        (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t v y).le
        (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t u_next y).le) _)
    · exact le_rfl
  have hS_same_nn : 0 ≤ S_same := Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact mul_nonneg (ageWeight_nonneg _ _ _ _ _ _) (Real.rpow_nonneg (div_nonneg
        (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t v y).le
        (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t u_next y).le) _)
    · exact le_rfl
  -- Express H_{t+1}(snoc y x_t) and H_{t+1}(snoc y (!x_t)) in terms of S_same and S_opp
  have hH_match : rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y x_t) =
      S_same + S_opp * (q / (1 - q)) ^ (s / ρ) := by
    unfold rivalPotential
    have hsplit : ∀ v : Fin (bitsAvailable R (t + 1)) → Bool,
        ageWeight R α ρ (t + 1) u_next v *
          (partialLikelihood hR q le_rfl enc_succ v (Fin.snoc y x_t) /
           partialLikelihood hR q le_rfl enc_succ u_next (Fin.snoc y x_t)) ^ (s / ρ) =
        (if code.enc t u_next y = code.enc t v y then
          ageWeight R α ρ (t + 1) u_next v *
            (partialLikelihood hR q (Nat.le_succ t) enc_t v y /
             partialLikelihood hR q (Nat.le_succ t) enc_t u_next y) ^ (s / ρ) else 0) +
        (if code.enc t u_next y ≠ code.enc t v y then
          ageWeight R α ρ (t + 1) u_next v *
            (partialLikelihood hR q (Nat.le_succ t) enc_t v y /
             partialLikelihood hR q (Nat.le_succ t) enc_t u_next y) ^ (s / ρ) else 0) *
          (q / (1 - q)) ^ (s / ρ) := by
      intro v
      rw [hlik_snoc v x_t, hlik_snoc u_next x_t]
      have hxu : (if x_t = code.enc t u_next y then (1 - q) else q) = 1 - q := by
        simp [x_t, u_next]
      rw [hxu]
      by_cases h : code.enc t u_next y = code.enc t v y
      · have hxv : (if x_t = code.enc t v y then (1 - q) else q) = 1 - q := by
          simp [x_t, u_next, ← h]
        rw [hxv, mul_div_mul_right _ _ hp.ne']
        simp only [h, ne_eq, ↓reduceIte, not_true_eq_false, zero_mul, add_zero]
      · have hxv : (if x_t = code.enc t v y then (1 - q) else q) = q := by
          simp only [x_t, u_next]; rw [if_neg h]
        rw [hxv, mul_div_mul_comm, Real.mul_rpow (div_nonneg
          (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t v y).le
          (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t u_next y).le)
          (div_nonneg hq0.le hp.le)]
        simp only [h, ne_eq, ↓reduceIte, not_false_eq_true, zero_add]
        ring
    rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hH_flip : rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y (!x_t)) =
      S_same + S_opp * ((1 - q) / q) ^ (s / ρ) := by
    unfold rivalPotential
    have hsplit : ∀ v : Fin (bitsAvailable R (t + 1)) → Bool,
        ageWeight R α ρ (t + 1) u_next v *
          (partialLikelihood hR q le_rfl enc_succ v (Fin.snoc y (!x_t)) /
           partialLikelihood hR q le_rfl enc_succ u_next (Fin.snoc y (!x_t))) ^ (s / ρ) =
        (if code.enc t u_next y = code.enc t v y then
          ageWeight R α ρ (t + 1) u_next v *
            (partialLikelihood hR q (Nat.le_succ t) enc_t v y /
             partialLikelihood hR q (Nat.le_succ t) enc_t u_next y) ^ (s / ρ) else 0) +
        (if code.enc t u_next y ≠ code.enc t v y then
          ageWeight R α ρ (t + 1) u_next v *
            (partialLikelihood hR q (Nat.le_succ t) enc_t v y /
             partialLikelihood hR q (Nat.le_succ t) enc_t u_next y) ^ (s / ρ) else 0) *
          ((1 - q) / q) ^ (s / ρ) := by
      intro v
      rw [hlik_snoc v (!x_t), hlik_snoc u_next (!x_t)]
      have hxu : (if (!x_t) = code.enc t u_next y then (1 - q) else q) = q := by
        simp [x_t, u_next]
      rw [hxu]
      by_cases h : code.enc t u_next y = code.enc t v y
      · have hxv : (if (!x_t) = code.enc t v y then (1 - q) else q) = q := by
          simp [x_t, u_next, ← h]
        rw [hxv, mul_div_mul_right _ _ hq0.ne']
        simp only [h, ne_eq, ↓reduceIte, not_true_eq_false, zero_mul, add_zero]
      · have hxv : (if (!x_t) = code.enc t v y then (1 - q) else q) = 1 - q := by
          have : (!x_t) = code.enc t v y := by
            simp only [x_t, u_next]
            cases h1 : code.enc t u_next y <;> cases h2 : code.enc t v y <;> simp_all
          rw [if_pos this]
        rw [hxv, mul_div_mul_comm, Real.mul_rpow (div_nonneg
          (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t v y).le
          (partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t u_next y).le)
          (div_nonneg hp.le hq0.le)]
        simp only [h, ne_eq, ↓reduceIte, not_false_eq_true, zero_add]
        ring
    rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib, ← Finset.sum_mul]
  -- Rewrite LHS as (1-q) * H_match^ρ + q * H_flip^ρ
  have hlhs_eq :
      (if false = x_t then (1 - q) else q) * (rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y false)) ^ ρ +
      (if true = x_t then (1 - q) else q) * (rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y true)) ^ ρ =
      (1 - q) * (rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y x_t)) ^ ρ +
      q * (rivalPotential hR q α ρ s b (t + 1) (Fin.snoc y (!x_t))) ^ ρ := by
    cases hx : x_t <;> simp [add_comm]
  rw [hlhs_eq, hH_match, hH_flip]
  rcases eq_or_lt_of_le hHpre_nn with hH0 | hHpos
  · -- Hpre = 0 implies S_same = 0 and S_opp = 0
    have h1 : S_same = 0 := by linarith
    have h2 : S_opp = 0 := by linarith
    rw [h1, h2, ← hH0]
    simp [Real.zero_rpow hρ0.ne']
  · -- Hpre > 0: apply max-cut half-cut property to get h = S_opp / Hpre ∈ [1/2, 1]
    set h := S_opp / Hpre
    have hh_hi : h ≤ 1 := (div_le_one hHpos).mpr (by linarith)
    have hh_lo : 1 / 2 ≤ h := by
      have hcut := (maxCutStep hR q α ρ s t enc_t).2 y u_next
      set wu := partialLikelihood hR q (Nat.le_succ t) enc_t u_next y
      have hwu_pos : 0 < wu := partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t u_next y
      have hwu2_pos : 0 < wu ^ (2 * (s / ρ)) := Real.rpow_pos_of_pos hwu_pos _
      -- Relate w(u_next, v) = wu^(2η) * ageWeight * (w_v / wu)^η
      have hw_scale : ∀ v, ageWeight R α ρ (t + 1) u_next v *
            (wu * partialLikelihood hR q (Nat.le_succ t) enc_t v y) ^ (s / ρ) =
          wu ^ (2 * (s / ρ)) * (ageWeight R α ρ (t + 1) u_next v *
            (partialLikelihood hR q (Nat.le_succ t) enc_t v y / wu) ^ (s / ρ)) := by
        intro v
        have hwv_pos := partialLikelihood_pos hR hq0 (by linarith) (Nat.le_succ t) enc_t v y
        rw [Real.mul_rpow hwu_pos.le hwv_pos.le, Real.div_rpow hwv_pos.le hwu_pos.le]
        have h2s : wu ^ (2 * (s / ρ)) = wu ^ (s / ρ) * wu ^ (s / ρ) := by
          rw [← Real.rpow_add hwu_pos]; congr 1; ring
        rw [h2s]
        have hwne : wu ^ (s / ρ) ≠ 0 := (Real.rpow_pos_of_pos hwu_pos _).ne'
        field_simp [hwne]
      have hsum_all : ∑ v, ageWeight R α ρ (t + 1) u_next v *
            (wu * partialLikelihood hR q (Nat.le_succ t) enc_t v y) ^ (s / ρ) =
          wu ^ (2 * (s / ρ)) * Hpre := by
        simp_rw [hw_scale, ← Finset.mul_sum]; rfl
      have hsum_opp : ∑ v, (if code.enc t u_next y ≠ code.enc t v y then
            ageWeight R α ρ (t + 1) u_next v *
              (wu * partialLikelihood hR q (Nat.le_succ t) enc_t v y) ^ (s / ρ) else 0) =
          wu ^ (2 * (s / ρ)) * S_opp := by
        simp only [S_opp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact hw_scale v
        · simp
      change (∑ v, ageWeight R α ρ (t + 1) u_next v *
          (wu * partialLikelihood hR q (Nat.le_succ t) enc_t v y) ^ (s / ρ)) / 2 ≤
        ∑ v, if code.enc t u_next y ≠ code.enc t v y then
          ageWeight R α ρ (t + 1) u_next v *
            (wu * partialLikelihood hR q (Nat.le_succ t) enc_t v y) ^ (s / ρ) else 0 at hcut
      rw [hsum_all, hsum_opp] at hcut
      have hle : Hpre / 2 ≤ S_opp := by
        have : wu ^ (2 * (s / ρ)) * (Hpre / 2) ≤ wu ^ (2 * (s / ρ)) * S_opp := by linarith
        exact le_of_mul_le_mul_left this hwu2_pos
      rw [show h = S_opp / Hpre from rfl, le_div_iff₀ hHpos]
      linarith
    have hS_same_eq : S_same = Hpre * (1 - h) := by
      simp only [h]; field_simp [hHpos.ne']; linarith
    have hS_opp_eq : S_opp = Hpre * h := by
      simp only [h]; field_simp [hHpos.ne']
    rw [hS_same_eq, hS_opp_eq]
    have hfac1 : Hpre * (1 - h) + Hpre * h * (q / (1 - q)) ^ (s / ρ) =
        Hpre * (1 - h + h * (q / (1 - q)) ^ (s / ρ)) := by ring
    have hfac2 : Hpre * (1 - h) + Hpre * h * ((1 - q) / q) ^ (s / ρ) =
        Hpre * (1 - h + h * ((1 - q) / q) ^ (s / ρ)) := by ring
    rw [hfac1, hfac2, Real.mul_rpow hHpos.le (by positivity),
      Real.mul_rpow hHpos.le (by positivity)]
    have hg := g_contraction_le hq0 hq1 hρ0 hs0 hs1 hh_lo hh_hi
    have hHρ_pos : 0 ≤ Hpre ^ ρ := Real.rpow_nonneg hHpos.le ρ
    calc (1 - q) * (Hpre ^ ρ * (1 - h + h * (q / (1 - q)) ^ (s / ρ)) ^ ρ) +
          q * (Hpre ^ ρ * (1 - h + h * ((1 - q) / q) ^ (s / ρ)) ^ ρ)
        = ((1 - q) * (1 - h + h * (q / (1 - q)) ^ (s / ρ)) ^ ρ +
           q * (1 - h + h * ((1 - q) / q) ^ (s / ρ)) ^ ρ) * Hpre ^ ρ := by ring
      _ ≤ (2 : ℝ) ^ (-E_cut q ρ s) * Hpre ^ ρ := mul_le_mul_of_nonneg_right hg hHρ_pos

/-- Exact arrival-step recursion `H_{t+1}^-(y^t) = 2^(b_{t+1} + α/ρ) * H_t(y^t) + b_{t+1}`
(eq. (20) of `main.tex`). -/
lemma rivalPotentialPre_eq_recursion {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α ρ s : ℝ) (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) :
    rivalPotentialPre hR0.le q α ρ s b t y =
      (2 : ℝ) ^ ((bitIncrement R (t + 1) : ℝ) + α / ρ) * rivalPotential hR0.le q α ρ s b t y +
        (bitIncrement R (t + 1) : ℝ) := by
  have hb_le : bitIncrement R (t + 1) ≤ 1 := bitIncrement_le_one hR0 hR1 (t + 1)
  have hmono : bitsAvailable R t ≤ bitsAvailable R (t + 1) := bitsAvailable_mono hR0.le (Nat.le_succ t)
  set bt := bitIncrement R (t + 1)
  have hkt : bitsAvailable R (t + 1) = bitsAvailable R t + bt := by
    simp only [bt, bitIncrement, Nat.add_sub_cancel]; omega
  set enc_t := streamingMaxCutPartial hR0.le q α ρ s t
  -- Helper: likelihood only depends on the first k_t bits!
  have hlik_proj : ∀ (v : Fin (bitsAvailable R (t + 1)) → Bool),
      partialLikelihood hR0.le q (Nat.le_succ t) enc_t v y =
      partialLikelihood hR0.le q le_rfl enc_t (finPrefix hmono v) y := by
    intro v
    unfold partialLikelihood
    refine Finset.prod_congr rfl fun j _ => ?_
    have heq : finPrefix (bitsAvailable_mono hR0.le (Nat.succ_le_of_lt (lt_of_lt_of_le j.2 (Nat.le_succ t)))) v =
        finPrefix (bitsAvailable_mono hR0.le (Nat.succ_le_of_lt (lt_of_lt_of_le j.2 le_rfl))) (finPrefix hmono v) := by
      ext i; rfl
    rw [heq]
  interval_cases bt
  · -- Case bt = 0: k_{t+1} = k_t
    have heq_k : bitsAvailable R (t + 1) = bitsAvailable R t := by omega
    simp only [Nat.cast_zero, zero_add, add_zero]
    unfold rivalPotentialPre rivalPotential
    rw [Finset.mul_sum]
    -- Re-index via cast equivalence
    let e : (Fin (bitsAvailable R (t + 1)) → Bool) ≃ (Fin (bitsAvailable R t) → Bool) :=
      Equiv.arrowCongr (finCongr heq_k) (Equiv.refl Bool)
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have he_v : finPrefix hmono (e.symm v) = v := by ext i; rfl
    have he_u : finPrefix hmono (streamPrefix b (bitsAvailable R (t + 1))) =
        streamPrefix b (bitsAvailable R t) := by ext i; rfl
    rw [hlik_proj (e.symm v), hlik_proj (streamPrefix b (bitsAvailable R (t + 1))), he_v, he_u]
    -- Compare ageWeight at t+1 vs t
    have hage : ageWeight R α ρ (t + 1) (streamPrefix b (bitsAvailable R (t + 1))) (e.symm v) =
        (2 : ℝ) ^ (α / ρ) * ageWeight R α ρ t (streamPrefix b (bitsAvailable R t)) v := by
      unfold ageWeight
      by_cases hv : streamPrefix b (bitsAvailable R t) = v
      · have hv' : streamPrefix b (bitsAvailable R (t + 1)) = e.symm v := by
          apply e.injective
          rw [Equiv.apply_symm_apply, ← hv]; ext i; rfl
        rw [dif_neg (not_not.mpr hv'), dif_neg (not_not.mpr hv), mul_zero]
      · have hv' : streamPrefix b (bitsAvailable R (t + 1)) ≠ e.symm v := by
          intro h; apply hv; have := congr_arg e h; rw [Equiv.apply_symm_apply] at this
          rw [← this]; ext i; rfl
        rw [dif_pos hv', dif_pos hv]
        have hfd : firstDiff (streamPrefix b (bitsAvailable R (t + 1))) (e.symm v) hv' =
            firstDiff (streamPrefix b (bitsAvailable R t)) v hv := by
          unfold firstDiff
          congr 1
          set S₁ := Finset.univ.filter fun i : Fin (bitsAvailable R (t + 1)) =>
            streamPrefix b (bitsAvailable R (t + 1)) i ≠ e.symm v i
          set S₀ := Finset.univ.filter fun i : Fin (bitsAvailable R t) =>
            streamPrefix b (bitsAvailable R t) i ≠ v i
          have hbij : ∀ i : Fin (bitsAvailable R (t + 1)), i ∈ S₁ ↔ finCongr heq_k i ∈ S₀ := by
            intro i
            rw [show i ∈ S₁ ↔ streamPrefix b (bitsAvailable R (t + 1)) i ≠ e.symm v i from
                Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)),
              show finCongr heq_k i ∈ S₀ ↔ streamPrefix b (bitsAvailable R t) (finCongr heq_k i) ≠ v (finCongr heq_k i) from
                Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))]
            rfl
          have hle1 : ∀ a ∈ S₁, ∃ c ∈ S₀, c.1 = a.1 := fun a ha => ⟨finCongr heq_k a, (hbij a).mp ha, rfl⟩
          have hle2 : ∀ c ∈ S₀, ∃ a ∈ S₁, a.1 = c.1 := fun c hc =>
            ⟨(finCongr heq_k).symm c, (hbij _).mpr (by simpa using hc), rfl⟩
          have hne₁ : S₁.Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hv'; ext i; by_contra hne_i
            have : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
            rw [hempty] at this; exact Finset.notMem_empty i this
          have hne₀ : S₀.Nonempty := by
            obtain ⟨a, ha⟩ := hne₁; obtain ⟨c, hc, _⟩ := hle1 a ha; exact ⟨c, hc⟩
          obtain ⟨c, hc, hca⟩ := hle1 (S₁.min' hne₁) (Finset.min'_mem S₁ hne₁)
          obtain ⟨a, ha, hac⟩ := hle2 (S₀.min' hne₀) (Finset.min'_mem S₀ hne₀)
          have h1 : (S₀.min' hne₀).1 ≤ (S₁.min' hne₁).1 := by
            rw [← hca]; exact Finset.min'_le S₀ c hc
          have h2 : (S₁.min' hne₁).1 ≤ (S₀.min' hne₀).1 := by
            rw [← hac]; exact Finset.min'_le S₁ a ha
          change (S₁.min' hne₁).1 + 1 = (S₀.min' hne₀).1 + 1
          congr 1; exact le_antisymm h2 h1
        rw [hfd, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
    rw [hage]; ring
  · -- Case bt = 1: k_{t+1} = k_t + 1
    have heq_k : bitsAvailable R (t + 1) = bitsAvailable R t + 1 := by omega
    simp only [Nat.cast_one]
    unfold rivalPotentialPre rivalPotential
    -- Split sum over Fin (k_t + 1) → Bool into (v_init : Fin k_t → Bool) × Bool via snoc!
    let e : (Fin (bitsAvailable R (t + 1)) → Bool) ≃ ((Fin (bitsAvailable R t) → Bool) × Bool) :=
      (Equiv.arrowCongr (finCongr heq_k) (Equiv.refl Bool)).trans (finSuccBoolEquiv (bitsAvailable R t))
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    -- Evaluate inner sum over Bool for each v_init : Fin k_t → Bool
    set u_t := streamPrefix b (bitsAvailable R t)
    set b_new := b (bitsAvailable R t)
    have he_u : streamPrefix b (bitsAvailable R (t + 1)) = e.symm (u_t, b_new) := by
      apply e.injective; rw [Equiv.apply_symm_apply]
      ext i
      · simp [e, finSuccBoolEquiv, u_t, streamPrefix, Fin.init]
      · simp [e, finSuccBoolEquiv, b_new, streamPrefix]
    have hfin_symm : ∀ (v : Fin (bitsAvailable R t) → Bool) (bit : Bool),
        finPrefix hmono (e.symm (v, bit)) = v := by
      intro v bit; ext i
      simp only [finPrefix, e, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
        Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, finSuccBoolEquiv,
        Equiv.coe_fn_symm_mk, Equiv.symm_symm, Function.comp_apply]
      have hcast : finCongr heq_k ⟨i.1, lt_of_lt_of_le i.2 hmono⟩ = i.castSucc := by
        ext; simp
      rw [hcast, Fin.snoc_castSucc]
    have harrival_new : arrivalTime R (bitsAvailable R t + 1) = t + 1 := by
      have hle : arrivalTime R (bitsAvailable R t + 1) ≤ t + 1 := by
        rw [arrivalTime_le_iff hR0, heq_k]
      have hgt : ¬ arrivalTime R (bitsAvailable R t + 1) ≤ t := by
        rw [arrivalTime_le_iff hR0]; omega
      omega
    -- Split outer sum into v = u_t (gives 1) and v ≠ u_t (gives 2^(1 + α/ρ) * term_v)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_t)]
    have hu_term :
        ∑ bit : Bool,
          ageWeight R α ρ (t + 1) (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (u_t, bit)) *
            (partialLikelihood hR0.le q (Nat.le_succ t) enc_t (e.symm (u_t, bit)) y /
             partialLikelihood hR0.le q (Nat.le_succ t) enc_t (streamPrefix b (bitsAvailable R (t + 1))) y) ^ (s / ρ) = 1 := by
      have h1 : ∀ bit : Bool,
          partialLikelihood hR0.le q (Nat.le_succ t) enc_t (e.symm (u_t, bit)) y /
          partialLikelihood hR0.le q (Nat.le_succ t) enc_t (streamPrefix b (bitsAvailable R (t + 1))) y = 1 := by
        intro bit
        rw [hlik_proj (e.symm (u_t, bit)), hlik_proj (streamPrefix b (bitsAvailable R (t + 1))),
          hfin_symm, he_u, hfin_symm]
        exact div_self (partialLikelihood_pos hR0.le hq0 hq1 le_rfl enc_t u_t y).ne'
      simp_rw [h1, Real.one_rpow, mul_one]
      have hpair : ∑ bit : Bool,
          ageWeight R α ρ (t + 1) (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (u_t, bit)) =
          ageWeight R α ρ (t + 1) (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (u_t, b_new)) +
          ageWeight R α ρ (t + 1) (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (u_t, !b_new)) := by
        cases b_new <;> simp [add_comm]
      rw [hpair, ← he_u, ageWeight_self, zero_add]
      unfold ageWeight
      have hne : streamPrefix b (bitsAvailable R (t + 1)) ≠ e.symm (u_t, !b_new) := by
        intro h; rw [he_u] at h
        have := congr_arg (fun z => (e z).2) h
        simp at this
      rw [dif_pos hne]
      have hfd : firstDiff (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (u_t, !b_new)) hne =
          bitsAvailable R t + 1 := by
        unfold firstDiff
        set S := Finset.univ.filter fun i : Fin (bitsAvailable R (t + 1)) =>
          streamPrefix b (bitsAvailable R (t + 1)) i ≠ e.symm (u_t, !b_new) i
        let lastIdx : Fin (bitsAvailable R (t + 1)) := ⟨bitsAvailable R t, by rw [heq_k]; omega⟩
        have hS : S = {lastIdx} := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, he_u]
          by_cases hi : i.1 < bitsAvailable R t
          · have hneq : i ≠ lastIdx := fun h => by
              have := congr_arg Fin.val h; simp only [lastIdx] at this; omega
            simp only [hneq, iff_false, not_not]
            have h1' := congr_fun (hfin_symm u_t b_new) ⟨i.1, hi⟩
            have h2' := congr_fun (hfin_symm u_t (!b_new)) ⟨i.1, hi⟩
            exact h1'.trans h2'.symm
          · have heq : i = lastIdx := Fin.ext (by have hi2 : i.1 < bitsAvailable R (t + 1) := i.2; simp only [lastIdx]; omega)
            rw [heq]
            simp only [true_iff]
            simp only [e, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
              Equiv.refl_symm, Equiv.refl_apply, finSuccBoolEquiv, Equiv.coe_fn_symm_mk,
              Equiv.symm_symm, Function.comp_apply]
            have hcast' : finCongr heq_k lastIdx = Fin.last (bitsAvailable R t) := by
              ext; simp [lastIdx]
            rw [hcast', Fin.snoc_last, Fin.snoc_last]
            cases b_new <;> simp
        have hne_S : S.Nonempty := by rw [hS]; exact Finset.singleton_nonempty _
        have hmin : S.min' hne_S = lastIdx := by
          have hmem : S.min' hne_S ∈ ({lastIdx} : Finset _) := hS ▸ Finset.min'_mem S hne_S
          exact Finset.mem_singleton.mp hmem
        change (S.min' hne_S).1 + 1 = bitsAvailable R t + 1
        simp [hmin, lastIdx]
      rw [hfd, harrival_new]
      simp
    have hother :
        ∑ v ∈ Finset.univ.erase u_t, ∑ bit : Bool,
          ageWeight R α ρ (t + 1) (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (v, bit)) *
            (partialLikelihood hR0.le q (Nat.le_succ t) enc_t (e.symm (v, bit)) y /
             partialLikelihood hR0.le q (Nat.le_succ t) enc_t (streamPrefix b (bitsAvailable R (t + 1))) y) ^ (s / ρ) =
        (2 : ℝ) ^ ((1 : ℝ) + α / ρ) *
          ∑ v : Fin (bitsAvailable R t) → Bool,
            ageWeight R α ρ t u_t v *
              (partialLikelihood hR0.le q le_rfl enc_t v y /
               partialLikelihood hR0.le q le_rfl enc_t u_t y) ^ (s / ρ) := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u_t)]
      simp only [ageWeight_self, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvu : u_t ≠ v := (Finset.ne_of_mem_erase hv).symm
      have hlik_eq : ∀ bit : Bool,
          partialLikelihood hR0.le q (Nat.le_succ t) enc_t (e.symm (v, bit)) y /
          partialLikelihood hR0.le q (Nat.le_succ t) enc_t (streamPrefix b (bitsAvailable R (t + 1))) y =
          partialLikelihood hR0.le q le_rfl enc_t v y /
          partialLikelihood hR0.le q le_rfl enc_t u_t y := by
        intro bit
        rw [hlik_proj (e.symm (v, bit)), hlik_proj (streamPrefix b (bitsAvailable R (t + 1))),
          hfin_symm, he_u, hfin_symm]
      have hage_bit : ∀ bit : Bool,
          ageWeight R α ρ (t + 1) (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (v, bit)) =
          (2 : ℝ) ^ (α / ρ) * ageWeight R α ρ t u_t v := by
        intro bit
        unfold ageWeight
        have hne : streamPrefix b (bitsAvailable R (t + 1)) ≠ e.symm (v, bit) := by
          intro h; apply hvu
          have := congr_arg (finPrefix hmono) h
          rw [he_u, hfin_symm, hfin_symm] at this; exact this
        rw [dif_pos hne, dif_pos hvu]
        have hfd : firstDiff (streamPrefix b (bitsAvailable R (t + 1))) (e.symm (v, bit)) hne =
            firstDiff u_t v hvu := by
          unfold firstDiff
          congr 1
          set S₁ := Finset.univ.filter fun i : Fin (bitsAvailable R (t + 1)) =>
            streamPrefix b (bitsAvailable R (t + 1)) i ≠ e.symm (v, bit) i
          set S₀ := Finset.univ.filter fun i : Fin (bitsAvailable R t) => u_t i ≠ v i
          have hne₀ : S₀.Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hvu; ext i; by_contra hne_i
            have : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
            rw [hempty] at this; exact Finset.notMem_empty i this
          have hne₁ : S₁.Nonempty := by
            obtain ⟨i, hi⟩ := hne₀
            refine ⟨⟨i.1, lt_of_lt_of_le i.2 hmono⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have h1' := congr_fun (hfin_symm u_t b_new) i
            have h2' := congr_fun (hfin_symm v bit) i
            rw [he_u]; exact fun heq => (Finset.mem_filter.mp hi).2 (by rw [← h1', ← h2']; exact heq)
          have hle1 : (S₁.min' hne₁).1 ≤ (S₀.min' hne₀).1 := by
            let i := S₀.min' hne₀
            have hmem : (⟨i.1, lt_of_lt_of_le i.2 hmono⟩ : Fin (bitsAvailable R (t + 1))) ∈ S₁ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h1' := congr_fun (hfin_symm u_t b_new) i
              have h2' := congr_fun (hfin_symm v bit) i
              rw [he_u]; exact fun heq => (Finset.mem_filter.mp (Finset.min'_mem S₀ hne₀)).2
                (by rw [← h1', ← h2']; exact heq)
            exact Finset.min'_le S₁ _ hmem
          have hlt_k : (S₁.min' hne₁).1 < bitsAvailable R t := lt_of_le_of_lt hle1 (S₀.min' hne₀).2
          have hle2 : (S₀.min' hne₀).1 ≤ (S₁.min' hne₁).1 := by
            let idx : Fin (bitsAvailable R t) := ⟨(S₁.min' hne₁).1, hlt_k⟩
            have hmem : idx ∈ S₀ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h1' := congr_fun (hfin_symm u_t b_new) idx
              have h2' := congr_fun (hfin_symm v bit) idx
              have hm := (Finset.mem_filter.mp (Finset.min'_mem S₁ hne₁)).2
              rw [he_u] at hm
              exact fun heq => hm (by
                change e.symm (u_t, b_new) ⟨idx.1, lt_of_lt_of_le idx.2 hmono⟩ =
                  e.symm (v, bit) ⟨idx.1, lt_of_lt_of_le idx.2 hmono⟩
                rw [← h1', ← h2'] at heq; exact heq)
            exact Finset.min'_le S₀ idx hmem
          change (S₁.min' hne₁).1 + 1 = (S₀.min' hne₀).1 + 1
          congr 1; exact le_antisymm hle1 hle2
        rw [hfd, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      simp_rw [hlik_eq, hage_bit]
      simp only [Fintype.sum_bool, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring
    rw [hu_term, hother, add_comm]

set_option maxHeartbeats 600000 in
/-- Finite-sum Minkowski inequality for `ρ ≥ 1`:
`(∑_y p(y) (a(y) + c)^ρ)^(1/ρ) ≤ (∑_y p(y) a(y)^ρ)^(1/ρ) + c` when `∑ p = 1`, `p, a, c ≥ 0`. -/
lemma finset_minkowski_const {ι : Type*} [Fintype ι] {p a : ι → ℝ} {c ρ : ℝ}
    (hp : ∀ y, 0 ≤ p y) (hpsum : ∑ y, p y = 1) (ha : ∀ y, 0 ≤ a y) (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    (∑ y, p y * (a y + c) ^ ρ) ^ (1 / ρ) ≤ (∑ y, p y * (a y) ^ ρ) ^ (1 / ρ) + c := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : ∀ y, p y * (a y + c) ^ ρ = ((p y) ^ (1 / ρ) * a y + (p y) ^ (1 / ρ) * c) ^ ρ := by
    intro y
    rw [← mul_add, Real.mul_rpow (Real.rpow_nonneg (hp y) _) (add_nonneg (ha y) hc),
      ← Real.rpow_mul (hp y), one_div_mul_cancel hρ0.ne', Real.rpow_one]
  have h2 : ∀ y, p y * (a y) ^ ρ = ((p y) ^ (1 / ρ) * a y) ^ ρ := by
    intro y
    rw [Real.mul_rpow (Real.rpow_nonneg (hp y) _) (ha y),
      ← Real.rpow_mul (hp y), one_div_mul_cancel hρ0.ne', Real.rpow_one]
  have h3 : (∑ y, ((p y) ^ (1 / ρ) * c) ^ ρ) ^ (1 / ρ) = c := by
    have hterm : ∀ y, ((p y) ^ (1 / ρ) * c) ^ ρ = p y * c ^ ρ := fun y => by
      rw [Real.mul_rpow (Real.rpow_nonneg (hp y) _) hc,
        ← Real.rpow_mul (hp y), one_div_mul_cancel hρ0.ne', Real.rpow_one]
    simp_rw [hterm, ← Finset.sum_mul, hpsum, one_mul, ← Real.rpow_mul hc,
      mul_one_div_cancel hρ0.ne', Real.rpow_one]
  simp_rw [h1, h2]
  have hLp := Real.Lp_add_le (s := Finset.univ)
    (f := fun y => (p y) ^ (1 / ρ) * a y) (g := fun y => (p y) ^ (1 / ρ) * c) hρ
  simp only [
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hp _) _) (ha _)),
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hp _) _) hc),
    abs_of_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg (hp _) _) (ha _))
      (mul_nonneg (Real.rpow_nonneg (hp _) _) hc))] at hLp
  rw [h3] at hLp
  exact hLp

/-- **Theorem 2(a)** (`thm:streaming-cut(a)`): For every `q ∈ (0, 1/2)`, `ρ > 0`, `s ∈ (0, 1)`,
`R ∈ (0, 1)`, and `0 < α < E(ρ, s) - ρ * R`, the deterministic age-weighted maximum-cut
streaming code achieves the individual-sequence simultaneous-prefix bound at exponent `α`. -/
theorem thm_streaming_cut_a {q ρ s R α : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1)
    (hR0 : 0 < R) (hR1 : R < 1) (hα0 : 0 < α) (hα_lt : α < E_cut q ρ s - ρ * R) :
    IsAnytimeAchievableIndivPrefix q R α := by
  let code := streamingMaxCutCode hR0.le q α ρ s
  -- Define E_t(b) = ∑_y P(y^t | b) * H_t(y)^ρ
  let mom : (ℕ → Bool) → ℕ → ℝ := fun b t =>
    ∑ y : Fin t → Bool, anytimeBscProb q code b t y * (rivalPotential hR0.le q α ρ s b t y) ^ ρ
  have hmom_nn : ∀ b t, 0 ≤ mom b t := fun b t =>
    Finset.sum_nonneg fun y _ => mul_nonneg (anytimeBscProb_nonneg hq0.le (by linarith) code b t y)
      (Real.rpow_nonneg (rivalPotential_nonneg hR0.le hq0 (by linarith) α ρ s b t y) ρ)
  have hmom_zero : ∀ b, mom b 0 = 0 := fun b => by
    simp only [mom]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [rivalPotential_zero, Real.zero_rpow hρ0.ne', mul_zero]
  -- 1-step moment bound: mom b (t+1) ≤ 2^(-E(ρ, s)) * ∑_y P(y^t | b) * (H_{t+1}^-(y))^ρ
  have hmom_step : ∀ b t,
      mom b (t + 1) ≤ (2 : ℝ) ^ (-E_cut q ρ s) *
        ∑ y : Fin t → Bool, anytimeBscProb q code b t y *
          (rivalPotentialPre hR0.le q α ρ s b t y) ^ ρ := by
    intro b t
    simp only [mom]
    rw [sum_fin_succ_bool, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [anytimeBscProb_snoc, anytimeBscProb_snoc]
    have hcontr := rivalPotential_step_contraction hR0.le hq0 hq1 hρ0 hs0 hs1 (α := α) b t y
    have hpnn := anytimeBscProb_nonneg hq0.le (by linarith) code b t y
    have hfac : anytimeBscProb q code b t y *
          (if false = code.enc t (streamPrefix b (bitsAvailable R (t + 1))) y then (1 - q) else q) *
          rivalPotential hR0.le q α ρ s b (t + 1) (Fin.snoc y false) ^ ρ +
        anytimeBscProb q code b t y *
          (if true = code.enc t (streamPrefix b (bitsAvailable R (t + 1))) y then (1 - q) else q) *
          rivalPotential hR0.le q α ρ s b (t + 1) (Fin.snoc y true) ^ ρ =
        anytimeBscProb q code b t y *
          ((if false = code.enc t (streamPrefix b (bitsAvailable R (t + 1))) y then (1 - q) else q) *
            rivalPotential hR0.le q α ρ s b (t + 1) (Fin.snoc y false) ^ ρ +
           (if true = code.enc t (streamPrefix b (bitsAvailable R (t + 1))) y then (1 - q) else q) *
            rivalPotential hR0.le q α ρ s b (t + 1) (Fin.snoc y true) ^ ρ) := by ring
    rw [hfac]
    calc anytimeBscProb q code b t y * _
        ≤ anytimeBscProb q code b t y * ((2 : ℝ) ^ (-E_cut q ρ s) *
            rivalPotentialPre hR0.le q α ρ s b t y ^ ρ) := mul_le_mul_of_nonneg_left hcontr hpnn
      _ = (2 : ℝ) ^ (-E_cut q ρ s) * (anytimeBscProb q code b t y *
            rivalPotentialPre hR0.le q α ρ s b t y ^ ρ) := by ring
  -- Establish uniform constant K ≥ 0 with mom b t ≤ K for all b and t
  have hK_exists : ∃ K ≥ 0, ∀ (b : ℕ → Bool) (t : ℕ), mom b t ≤ K := by
    have hgap : 0 < E_cut q ρ s - α - ρ * R := by linarith
    rcases le_or_gt 1 ρ with hρ1 | hρ1
    · -- Case ρ ≥ 1: Minkowski recursion on U_t = (mom b t)^(1/ρ)
      set r := (2 : ℝ) ^ (-((E_cut q ρ s - α) / ρ - R))
      have hr0 : 0 < r := by positivity
      have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : 0 < (E_cut q ρ s - α) / ρ - R := by
          rw [sub_pos, lt_div_iff₀ hρ0]; linarith
        linarith)
      set M := (2 : ℝ) ^ (1 - E_cut q ρ s / ρ) / (1 - r)
      have hM0 : 0 ≤ M := div_nonneg (by positivity) (by linarith)
      refine ⟨M ^ ρ, Real.rpow_nonneg hM0 ρ, fun b t => ?_⟩
      -- Prove U_t ≤ 2^(-E/ρ) * ∑_{j=0}^{t-1} b_{j+1} * 2^(k_t - k_{j+1} - (t - (j+1))*(E - α)/ρ)
      have hU_step : ∀ n : ℕ,
          (mom b (n + 1)) ^ (1 / ρ) ≤
          (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α) / ρ) * (mom b n) ^ (1 / ρ) +
            (2 : ℝ) ^ (-E_cut q ρ s / ρ) * (bitIncrement R (n + 1) : ℝ) := by
        intro n
        have hstep := hmom_step b n
        have hpow := Real.rpow_le_rpow (hmom_nn b (n + 1)) hstep (by positivity : 0 ≤ 1 / ρ)
        rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun y _ =>
          mul_nonneg (anytimeBscProb_nonneg hq0.le (by linarith) code b n y)
            (Real.rpow_nonneg (rivalPotentialPre_nonneg hR0.le hq0 (by linarith) α ρ s b n y) ρ)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
        have hrec : ∀ y : Fin n → Bool, rivalPotentialPre hR0.le q α ρ s b n y =
            (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) * rivalPotential hR0.le q α ρ s b n y +
              (bitIncrement R (n + 1) : ℝ) := fun y =>
          rivalPotentialPre_eq_recursion hR0 hR1 hq0 (by linarith) α ρ s b n y
        simp_rw [hrec] at hpow
        have hmink := finset_minkowski_const
          (p := fun y => anytimeBscProb q code b n y)
          (a := fun y => (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) *
            rivalPotential hR0.le q α ρ s b n y)
          (c := (bitIncrement R (n + 1) : ℝ))
          (fun y => anytimeBscProb_nonneg hq0.le (by linarith) code b n y)
          (sum_anytimeBscProb_eq_one q code b n)
          (fun y => mul_nonneg (by positivity) (rivalPotential_nonneg hR0.le hq0 (by linarith) α ρ s b n y))
          (Nat.cast_nonneg _) hρ1
        have hscale : (∑ y : Fin n → Bool, anytimeBscProb q code b n y *
              ((2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) *
                rivalPotential hR0.le q α ρ s b n y) ^ ρ) ^ (1 / ρ) =
            (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) * (mom b n) ^ (1 / ρ) := by
          have hterm : ∀ y : Fin n → Bool,
              anytimeBscProb q code b n y *
                ((2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) *
                  rivalPotential hR0.le q α ρ s b n y) ^ ρ =
              ((2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ)) ^ ρ *
                (anytimeBscProb q code b n y * rivalPotential hR0.le q α ρ s b n y ^ ρ) := fun y => by
            rw [Real.mul_rpow (by positivity) (rivalPotential_nonneg hR0.le hq0 (by linarith) α ρ s b n y)]
            ring
          rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum,
            Real.mul_rpow (by positivity) (hmom_nn b n),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hρ0.ne', Real.rpow_one]
        rw [hscale] at hmink
        have hmul := mul_le_mul_of_nonneg_left hmink (by positivity : 0 ≤ (2 : ℝ) ^ (-E_cut q ρ s * (1 / ρ)))
        have hexp1 : (2 : ℝ) ^ (-E_cut q ρ s * (1 / ρ)) *
            (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) =
            (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α) / ρ) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; field_simp [hρ0.ne']; ring
        have hexp2 : -E_cut q ρ s * (1 / ρ) = -E_cut q ρ s / ρ := by ring
        calc (mom b (n + 1)) ^ (1 / ρ)
            ≤ (2 : ℝ) ^ (-E_cut q ρ s * (1 / ρ)) *
                ((2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) * (mom b n) ^ (1 / ρ) +
                  (bitIncrement R (n + 1) : ℝ)) := hpow.trans hmul
          _ = (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α) / ρ) * (mom b n) ^ (1 / ρ) +
                (2 : ℝ) ^ (-E_cut q ρ s / ρ) * (bitIncrement R (n + 1) : ℝ) := by
              rw [mul_add, ← mul_assoc, hexp1, hexp2]
      -- Unroll by induction on t:
      have hU_unroll : ∀ t : ℕ, (mom b t) ^ (1 / ρ) ≤
          (2 : ℝ) ^ (-E_cut q ρ s / ρ) * ∑ j ∈ Finset.range t,
            (bitIncrement R (j + 1) : ℝ) *
              (2 : ℝ) ^ (((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                ((t - (j + 1) : ℕ) : ℝ) * ((E_cut q ρ s - α) / ρ)) := by
        intro t
        induction t with
        | zero =>
          rw [hmom_zero b, Real.zero_rpow (by positivity : (1 / ρ) ≠ 0)]
          simp only [Finset.range_zero, Finset.sum_empty, mul_zero, le_refl]
        | succ n ih =>
          calc (mom b (n + 1)) ^ (1 / ρ)
              ≤ (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α) / ρ) * (mom b n) ^ (1 / ρ) +
                  (2 : ℝ) ^ (-E_cut q ρ s / ρ) * (bitIncrement R (n + 1) : ℝ) := hU_step n
            _ ≤ (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α) / ρ) *
                  ((2 : ℝ) ^ (-E_cut q ρ s / ρ) * ∑ j ∈ Finset.range n,
                    (bitIncrement R (j + 1) : ℝ) *
                      (2 : ℝ) ^ (((bitsAvailable R n : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                        ((n - (j + 1) : ℕ) : ℝ) * ((E_cut q ρ s - α) / ρ))) +
                  (2 : ℝ) ^ (-E_cut q ρ s / ρ) * (bitIncrement R (n + 1) : ℝ) := by
                nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α) / ρ) by positivity]
            _ = (2 : ℝ) ^ (-E_cut q ρ s / ρ) * ∑ j ∈ Finset.range (n + 1),
                  (bitIncrement R (j + 1) : ℝ) *
                    (2 : ℝ) ^ (((bitsAvailable R (n + 1) : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                      ((n + 1 - (j + 1) : ℕ) : ℝ) * ((E_cut q ρ s - α) / ρ)) := by
                rw [Finset.sum_range_succ, mul_add, ← mul_assoc,
                  mul_comm ((2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α) / ρ)),
                  mul_assoc, Finset.mul_sum]
                congr 1
                · congr 1
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hjn : j + 1 ≤ n := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)
                  have hbi : (bitIncrement R (n + 1) : ℝ) =
                      (bitsAvailable R (n + 1) : ℝ) - (bitsAvailable R n : ℝ) := by
                    unfold bitIncrement; simp only [Nat.add_sub_cancel]
                    exact Nat.cast_sub (bitsAvailable_mono hR0.le (Nat.le_succ n))
                  have hsub1 : ((n + 1 - (j + 1) : ℕ) : ℝ) = ((n - (j + 1) : ℕ) : ℝ) + 1 := by
                    have : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
                    rw [this]; push_cast; ring
                  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ _), mul_assoc, ← Real.rpow_add (by norm_num)]
                  congr 2; rw [hbi, hsub1]; ring
                · simp
      -- Bound each term using k_t - k_{j+1} ≤ R*(t - (j+1)) + 1 and b_{j+1} ≤ 1
      have hU_le_M : (mom b t) ^ (1 / ρ) ≤ M := by
        have h1 := hU_unroll t
        have hsum_le : ∑ j ∈ Finset.range t,
            (bitIncrement R (j + 1) : ℝ) *
              (2 : ℝ) ^ (((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                ((t - (j + 1) : ℕ) : ℝ) * ((E_cut q ρ s - α) / ρ)) ≤
            2 * ∑ d ∈ Finset.range t, r ^ d := by
          have hterm : ∀ j ∈ Finset.range t,
              (bitIncrement R (j + 1) : ℝ) *
                (2 : ℝ) ^ (((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                  ((t - (j + 1) : ℕ) : ℝ) * ((E_cut q ρ s - α) / ρ)) ≤
              2 * r ^ (t - (j + 1)) := by
            intro j hj
            have hjt : j + 1 ≤ t := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)
            have hbi1 : (bitIncrement R (j + 1) : ℝ) ≤ 1 :=
              Nat.cast_le.mpr (bitIncrement_le_one hR0 hR1 (j + 1))
            have hkd : (bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ) ≤
                R * ((t - (j + 1) : ℕ) : ℝ) + 1 := by
              unfold bitsAvailable
              have h1' : (Nat.floor (R * (t : ℝ)) : ℝ) ≤ R * (t : ℝ) := Nat.floor_le (by positivity)
              have h2' : R * ((j + 1 : ℕ) : ℝ) < (Nat.floor (R * ((j + 1 : ℕ) : ℝ)) : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              rw [Nat.cast_sub hjt]
              linarith
            have hpow_le : (2 : ℝ) ^ (((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                  ((t - (j + 1) : ℕ) : ℝ) * ((E_cut q ρ s - α) / ρ)) ≤
                2 * r ^ (t - (j + 1)) := by
              have hr_pow : 2 * r ^ (t - (j + 1)) =
                  (2 : ℝ) ^ (1 + (R * ((t - (j + 1) : ℕ) : ℝ) -
                    ((t - (j + 1) : ℕ) : ℝ) * ((E_cut q ρ s - α) / ρ))) := by
                simp only [r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
                congr 2; ring
              rw [hr_pow]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            calc (bitIncrement R (j + 1) : ℝ) * _ ≤ 1 * _ :=
                  mul_le_mul_of_nonneg_right hbi1 (by positivity)
              _ = _ := one_mul _
              _ ≤ 2 * r ^ (t - (j + 1)) := hpow_le
          calc ∑ j ∈ Finset.range t, _
              ≤ ∑ j ∈ Finset.range t, (2 * r ^ (t - (j + 1))) := Finset.sum_le_sum hterm
            _ = 2 * ∑ j ∈ Finset.range t, r ^ (t - (j + 1)) := (Finset.mul_sum _ _ _).symm
            _ = 2 * ∑ d ∈ Finset.range t, r ^ d := by
                congr 1
                refine Finset.sum_bij (fun j _ => t - (j + 1)) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
                · intro j₁ hj₁ j₂ hj₂ h
                  simp only [Finset.mem_range] at hj₁ hj₂; omega
                · intro d hd
                  simp only [Finset.mem_range] at hd
                  exact ⟨t - 1 - d, Finset.mem_range.mpr (by omega), by omega⟩
                · intro _ _; rfl
        have hgeom : ∑ d ∈ Finset.range t, r ^ d ≤ 1 / (1 - r) := by
          rw [geom_sum_eq hr1.ne,
            show (r ^ t - 1) / (r - 1) = (1 - r ^ t) / (1 - r) by
              field_simp [(show r - 1 ≠ 0 by linarith), (show 1 - r ≠ 0 by linarith)]; ring,
            div_le_div_iff_of_pos_right (by linarith : 0 < 1 - r)]
          linarith [pow_nonneg hr0.le t]
        calc (mom b t) ^ (1 / ρ)
            ≤ (2 : ℝ) ^ (-E_cut q ρ s / ρ) * (2 * (1 / (1 - r))) := by
              have := h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by norm_num)) (by positivity))
          _ = M := by
              simp only [M]
              rw [show (1 : ℝ) - E_cut q ρ s / ρ = -E_cut q ρ s / ρ + 1 by ring,
                Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
              ring
      have hpow_M := Real.rpow_le_rpow (Real.rpow_nonneg (hmom_nn b t) _) hU_le_M hρ0.le
      rw [← Real.rpow_mul (hmom_nn b t), one_div_mul_cancel hρ0.ne', Real.rpow_one] at hpow_M
      exact hpow_M
    · -- Case 0 < ρ < 1: subadditivity (x + y)^ρ ≤ x^ρ + y^ρ directly on mom b t
      set r := (2 : ℝ) ^ (-(E_cut q ρ s - α - ρ * R))
      have hr0 : 0 < r := by positivity
      have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      set K := (2 : ℝ) ^ (ρ - E_cut q ρ s) / (1 - r)
      have hK0 : 0 ≤ K := div_nonneg (by positivity) (by linarith)
      refine ⟨K, hK0, fun b t => ?_⟩
      have hM_step : ∀ n : ℕ,
          mom b (n + 1) ≤
            (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α)) * mom b n +
            (2 : ℝ) ^ (-E_cut q ρ s) * (bitIncrement R (n + 1) : ℝ) := by
        intro n
        have hstep := hmom_step b n
        have hsubadd : ∀ y : Fin n → Bool,
            (rivalPotentialPre hR0.le q α ρ s b n y) ^ ρ ≤
            (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) + α) * (rivalPotential hR0.le q α ρ s b n y) ^ ρ +
            (bitIncrement R (n + 1) : ℝ) := by
          intro y
          rw [rivalPotentialPre_eq_recursion hR0 hR1 hq0 (by linarith) α ρ s b n y]
          have h1 := Real.rpow_add_le_add_rpow
            (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ))
              (rivalPotential_nonneg hR0.le hq0 (by linarith) α ρ s b n y))
            (Nat.cast_nonneg (bitIncrement R (n + 1))) hρ0.le hρ1.le
          have h2 : ((2 : ℝ) ^ ((bitIncrement R (n + 1) : ℝ) + α / ρ) *
              rivalPotential hR0.le q α ρ s b n y) ^ ρ =
              (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) + α) *
              (rivalPotential hR0.le q α ρ s b n y) ^ ρ := by
            rw [Real.mul_rpow (by positivity) (rivalPotential_nonneg hR0.le hq0 (by linarith) α ρ s b n y),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 2; field_simp [hρ0.ne']
          have h3 : ((bitIncrement R (n + 1) : ℝ)) ^ ρ ≤ (bitIncrement R (n + 1) : ℝ) := by
            have hb_le := bitIncrement_le_one hR0 hR1 (n + 1)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb_le with h0 | h1
            · rw [h0]; simp [Real.zero_rpow hρ0.ne']
            · rw [h1]; simp
          rw [h2] at h1
          linarith
        have hsum_le : ∑ y : Fin n → Bool, anytimeBscProb q code b n y *
              (rivalPotentialPre hR0.le q α ρ s b n y) ^ ρ ≤
            (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) + α) * mom b n +
            (bitIncrement R (n + 1) : ℝ) := by
          calc ∑ y : Fin n → Bool, anytimeBscProb q code b n y * (rivalPotentialPre hR0.le q α ρ s b n y) ^ ρ
              ≤ ∑ y : Fin n → Bool, anytimeBscProb q code b n y *
                  ((2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) + α) *
                    (rivalPotential hR0.le q α ρ s b n y) ^ ρ + (bitIncrement R (n + 1) : ℝ)) :=
                Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (hsubadd y) (anytimeBscProb_nonneg hq0.le (by linarith) code b n y)
            _ = (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) + α) * mom b n +
                  (bitIncrement R (n + 1) : ℝ) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_anytimeBscProb_eq_one, one_mul]
                congr 1; simp only [mom, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
        have hmul := hstep.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        have hexp : (2 : ℝ) ^ (-E_cut q ρ s) * (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) + α) =
            (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [mul_add, ← mul_assoc, hexp] at hmul
        exact hmul
      -- Unroll mom b t
      have hM_unroll : ∀ t : ℕ, mom b t ≤
          (2 : ℝ) ^ (-E_cut q ρ s) * ∑ j ∈ Finset.range t,
            (bitIncrement R (j + 1) : ℝ) *
              (2 : ℝ) ^ (ρ * ((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                ((t - (j + 1) : ℕ) : ℝ) * (E_cut q ρ s - α)) := by
        intro t
        induction t with
        | zero => simp [hmom_zero]
        | succ n ih =>
          calc mom b (n + 1)
              ≤ (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α)) * mom b n +
                  (2 : ℝ) ^ (-E_cut q ρ s) * (bitIncrement R (n + 1) : ℝ) := hM_step n
            _ ≤ (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α)) *
                  ((2 : ℝ) ^ (-E_cut q ρ s) * ∑ j ∈ Finset.range n,
                    (bitIncrement R (j + 1) : ℝ) *
                      (2 : ℝ) ^ (ρ * ((bitsAvailable R n : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                        ((n - (j + 1) : ℕ) : ℝ) * (E_cut q ρ s - α))) +
                  (2 : ℝ) ^ (-E_cut q ρ s) * (bitIncrement R (n + 1) : ℝ) := by
                nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α)) by positivity]
            _ = (2 : ℝ) ^ (-E_cut q ρ s) * ∑ j ∈ Finset.range (n + 1),
                  (bitIncrement R (j + 1) : ℝ) *
                    (2 : ℝ) ^ (ρ * ((bitsAvailable R (n + 1) : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                      ((n + 1 - (j + 1) : ℕ) : ℝ) * (E_cut q ρ s - α)) := by
                rw [Finset.sum_range_succ, mul_add, ← mul_assoc,
                  mul_comm ((2 : ℝ) ^ (ρ * (bitIncrement R (n + 1) : ℝ) - (E_cut q ρ s - α))),
                  mul_assoc, Finset.mul_sum]
                congr 1
                · congr 1
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hjn : j + 1 ≤ n := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)
                  have hbi : (bitIncrement R (n + 1) : ℝ) =
                      (bitsAvailable R (n + 1) : ℝ) - (bitsAvailable R n : ℝ) := by
                    unfold bitIncrement; simp only [Nat.add_sub_cancel]
                    exact Nat.cast_sub (bitsAvailable_mono hR0.le (Nat.le_succ n))
                  have hsub1 : ((n + 1 - (j + 1) : ℕ) : ℝ) = ((n - (j + 1) : ℕ) : ℝ) + 1 := by
                    have : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
                    rw [this]; push_cast; ring
                  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ _), mul_assoc, ← Real.rpow_add (by norm_num)]
                  congr 2; rw [hbi, hsub1]; ring
                · simp
      have h1 := hM_unroll t
      have hsum_le : ∑ j ∈ Finset.range t,
          (bitIncrement R (j + 1) : ℝ) *
            (2 : ℝ) ^ (ρ * ((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
              ((t - (j + 1) : ℕ) : ℝ) * (E_cut q ρ s - α)) ≤
          (2 : ℝ) ^ ρ * ∑ d ∈ Finset.range t, r ^ d := by
        have hterm : ∀ j ∈ Finset.range t,
            (bitIncrement R (j + 1) : ℝ) *
              (2 : ℝ) ^ (ρ * ((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                ((t - (j + 1) : ℕ) : ℝ) * (E_cut q ρ s - α)) ≤
            (2 : ℝ) ^ ρ * r ^ (t - (j + 1)) := by
          intro j hj
          have hjt : j + 1 ≤ t := Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)
          have hbi1 : (bitIncrement R (j + 1) : ℝ) ≤ 1 :=
            Nat.cast_le.mpr (bitIncrement_le_one hR0 hR1 (j + 1))
          have hkd : (bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ) ≤
              R * ((t - (j + 1) : ℕ) : ℝ) + 1 := by
            unfold bitsAvailable
            have h1' : (Nat.floor (R * (t : ℝ)) : ℝ) ≤ R * (t : ℝ) := Nat.floor_le (by positivity)
            have h2' : R * ((j + 1 : ℕ) : ℝ) < (Nat.floor (R * ((j + 1 : ℕ) : ℝ)) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            rw [Nat.cast_sub hjt]
            linarith
          have hpow_le : (2 : ℝ) ^ (ρ * ((bitsAvailable R t : ℝ) - (bitsAvailable R (j + 1) : ℝ)) -
                ((t - (j + 1) : ℕ) : ℝ) * (E_cut q ρ s - α)) ≤
              (2 : ℝ) ^ ρ * r ^ (t - (j + 1)) := by
            have hr_pow : (2 : ℝ) ^ ρ * r ^ (t - (j + 1)) =
                (2 : ℝ) ^ (ρ + (ρ * R * ((t - (j + 1) : ℕ) : ℝ) -
                  ((t - (j + 1) : ℕ) : ℝ) * (E_cut q ρ s - α))) := by
              simp only [r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 2; ring
            rw [hr_pow]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          calc (bitIncrement R (j + 1) : ℝ) * _ ≤ 1 * _ :=
                mul_le_mul_of_nonneg_right hbi1 (by positivity)
            _ = _ := one_mul _
            _ ≤ (2 : ℝ) ^ ρ * r ^ (t - (j + 1)) := hpow_le
        calc ∑ j ∈ Finset.range t, _
            ≤ ∑ j ∈ Finset.range t, ((2 : ℝ) ^ ρ * r ^ (t - (j + 1))) := Finset.sum_le_sum hterm
          _ = (2 : ℝ) ^ ρ * ∑ j ∈ Finset.range t, r ^ (t - (j + 1)) := (Finset.mul_sum _ _ _).symm
          _ = (2 : ℝ) ^ ρ * ∑ d ∈ Finset.range t, r ^ d := by
              congr 1
              refine Finset.sum_bij (fun j _ => t - (j + 1)) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
              · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
              · intro d hd; simp only [Finset.mem_range] at hd
                exact ⟨t - 1 - d, Finset.mem_range.mpr (by omega), by omega⟩
              · intro _ _; rfl
      have hgeom : ∑ d ∈ Finset.range t, r ^ d ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr1.ne,
          show (r ^ t - 1) / (r - 1) = (1 - r ^ t) / (1 - r) by
            field_simp [(show r - 1 ≠ 0 by linarith), (show 1 - r ≠ 0 by linarith)]; ring,
          div_le_div_iff_of_pos_right (by linarith : 0 < 1 - r)]
        linarith [pow_nonneg hr0.le t]
      calc mom b t
          ≤ (2 : ℝ) ^ (-E_cut q ρ s) * ((2 : ℝ) ^ ρ * (1 / (1 - r))) := by
            have := h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by positivity)) (by positivity))
        _ = K := by
            simp only [K]
            rw [show ρ - E_cut q ρ s = -E_cut q ρ s + ρ by ring,
              Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring
  -- Finally, Markov's inequality on H_t^ρ yields indivPrefixErrorProb ≤ K * 2^(-α*(t - s_i))
  obtain ⟨K, hK0, hK⟩ := hK_exists
  refine ⟨hR0, hα0, code, K, hK0, fun b i t hi ht => ?_⟩
  have hmarkov : ∀ y : Fin t → Bool,
      (if (∃ j : Fin (bitsAvailable R t), j.1 < i ∧ code.dec t y j ≠ b j.1)
       then anytimeBscProb q code b t y else 0) ≤
      (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) *
        (anytimeBscProb q code b t y * (rivalPotential hR0.le q α ρ s b t y) ^ ρ) := by
    intro y
    have hpnn := anytimeBscProb_nonneg hq0.le (by linarith) code b t y
    split_ifs with herr
    · rcases herr with ⟨j₀, hj₀_lt, hj₀_ne⟩
      set v := code.dec t y
      set u_t := streamPrefix b (bitsAvailable R t)
      have hvu : u_t ≠ v := fun heq => hj₀_ne (by
        have := congr_fun heq j₀; exact this.symm)
      have hfd_le : firstDiff u_t v hvu ≤ i := by
        have := firstDiff_le_of_ne u_t v hvu j₀ (fun heq => hj₀_ne heq.symm)
        omega
      have hs_le : arrivalTime R (firstDiff u_t v hvu) ≤ arrivalTime R i := by
        unfold arrivalTime
        exact Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hfd_le) hR0.le)
      have hage_ge : (2 : ℝ) ^ (α * ((t - arrivalTime R i : ℕ) : ℝ) / ρ) ≤ ageWeight R α ρ t u_t v := by
        unfold ageWeight
        rw [dif_pos hvu]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_sub ht]
        have : (arrivalTime R (firstDiff u_t v hvu) : ℝ) ≤ (arrivalTime R i : ℝ) := Nat.cast_le.mpr hs_le
        exact div_le_div_of_nonneg_right (by nlinarith) hρ0.le
      have hml := streamingMaxCutCode_ml_ge hR0.le q α ρ s t y u_t
      have hratio_ge : 1 ≤ (partialLikelihood hR0.le q le_rfl (streamingMaxCutPartial hR0.le q α ρ s t) v y /
          partialLikelihood hR0.le q le_rfl (streamingMaxCutPartial hR0.le q α ρ s t) u_t y) ^ (s / ρ) := by
        apply Real.one_le_rpow _ (div_nonneg hs0.le hρ0.le)
        rw [one_le_div (partialLikelihood_pos hR0.le hq0 (by linarith) le_rfl _ u_t y)]
        exact hml
      have hH_ge : (2 : ℝ) ^ (α * ((t - arrivalTime R i : ℕ) : ℝ) / ρ) ≤
          rivalPotential hR0.le q α ρ s b t y := by
        unfold rivalPotential
        calc (2 : ℝ) ^ (α * ((t - arrivalTime R i : ℕ) : ℝ) / ρ)
            ≤ ageWeight R α ρ t u_t v * 1 := by linarith
          _ ≤ ageWeight R α ρ t u_t v *
                (partialLikelihood hR0.le q le_rfl (streamingMaxCutPartial hR0.le q α ρ s t) v y /
                 partialLikelihood hR0.le q le_rfl (streamingMaxCutPartial hR0.le q α ρ s t) u_t y) ^ (s / ρ) :=
              mul_le_mul_of_nonneg_left hratio_ge (ageWeight_nonneg _ _ _ _ _ _)
          _ ≤ ∑ w : Fin (bitsAvailable R t) → Bool,
                ageWeight R α ρ t u_t w *
                  (partialLikelihood hR0.le q le_rfl (streamingMaxCutPartial hR0.le q α ρ s t) w y /
                   partialLikelihood hR0.le q le_rfl (streamingMaxCutPartial hR0.le q α ρ s t) u_t y) ^ (s / ρ) :=
              Finset.single_le_sum (fun w _ => mul_nonneg (ageWeight_nonneg _ _ _ _ _ _)
                (Real.rpow_nonneg (div_nonneg
                  (partialLikelihood_pos hR0.le hq0 (by linarith) le_rfl _ w y).le
                  (partialLikelihood_pos hR0.le hq0 (by linarith) le_rfl _ u_t y).le) _))
                (Finset.mem_univ v)
      have hHρ_ge : (2 : ℝ) ^ (α * ((t - arrivalTime R i : ℕ) : ℝ)) ≤
          (rivalPotential hR0.le q α ρ s b t y) ^ ρ := by
        have := Real.rpow_le_rpow (by positivity) hH_ge hρ0.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hρ0.ne'] at this
        exact this
      have hprod_ge : 1 ≤ (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) *
          (rivalPotential hR0.le q α ρ s b t y) ^ ρ := by
        calc (1 : ℝ) = (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) *
                (2 : ℝ) ^ (α * ((t - arrivalTime R i : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; simp
          _ ≤ (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) *
                (rivalPotential hR0.le q α ρ s b t y) ^ ρ :=
              mul_le_mul_of_nonneg_left hHρ_ge (by positivity)
      calc anytimeBscProb q code b t y = anytimeBscProb q code b t y * 1 := (mul_one _).symm
        _ ≤ anytimeBscProb q code b t y *
              ((2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) *
                (rivalPotential hR0.le q α ρ s b t y) ^ ρ) :=
            mul_le_mul_of_nonneg_left hprod_ge hpnn
        _ = (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) *
              (anytimeBscProb q code b t y * (rivalPotential hR0.le q α ρ s b t y) ^ ρ) := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg hpnn
        (Real.rpow_nonneg (rivalPotential_nonneg hR0.le hq0 (by linarith) α ρ s b t y) ρ))
  calc indivPrefixErrorProb q code b i t
      ≤ ∑ y : Fin t → Bool, (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) *
          (anytimeBscProb q code b t y * (rivalPotential hR0.le q α ρ s b t y) ^ ρ) :=
        Finset.sum_le_sum fun y _ => hmarkov y
    _ = (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) * mom b t := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) * K :=
        mul_le_mul_of_nonneg_left (hK b t) (by positivity)
    _ = K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) := by ring

/-! ### 5. Helper: Lower Bound on `anytimeReliability` from `thm_streaming_cut_a` -/

lemma anytimeCapacity_bddAbove {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    BddAbove { R : ℝ | IsAnytimeAchievable q R α } := by
  -- Every achievable rate R satisfies R ≤ 1 (even easier: if R > 1, we'll bound it, or wait:
  -- actually we need BddAbove for csSup! Does every achievable R satisfy R ≤ 1?
  -- Wait: if R > 1, perBitErrorProb at t ≥ s_i still requires decoding k_t = ⌊R t⌋ bits from t bits!
  -- By counting / Fano / sphere packing, R ≤ 1! Let's prove R ≤ 1 directly in 10 lines!)
  refine ⟨1, fun R hR_ach => ?_⟩
  rcases hR_ach with ⟨hR, hα, code, K, hK, hbound⟩
  by_contra hR1
  push_neg at hR1
  -- For any t ≥ 1, k_t = ⌊R t⌋. Actually let's use the simple fact: for t bits y ∈ {0,1}^t,
  -- code.dec t can output at most 2^t distinct strings in {0,1}^{k_t}!
  -- If R > 1, take t large enough that k_t ≥ t + 2? Wait: perBitErrorProb is per-bit, not block error!
  -- For per-bit error, sum over i = 1..k_t of perBitErrorProb ≤ k_t * K * ... No, wait:
  -- for any t, take m = t + 2 ≤ k_t (when (R - 1) * t ≥ 3), use `exists_prefix_block_code`!
  -- Wait: an (n, 2^(n+2)) code has average block error ≥ 1 - 2^n / 2^(n+2) = 3/4!
  -- Let's check: for any code of length n and M = 2^(n+2) messages, ∑_i ∑_y 1_{dec y = i} P(y|i) ≤ ∑_y 1 = 2^n!
  -- Wait: ∑_i P(y|i) can be > 1, NO! For any y, ∑_{i : dec y = i} P(y|i) = P(y | dec y) ≤ 1!
  -- So ∑_i ∑_y 1_{dec y = i} P(y|i) = ∑_y P(y | dec y) ≤ 2^n!
  -- Therefore avgErrorProb ≥ 1 - 2^n / M = 1 - 1/4 = 3/4!!
  -- Meanwhile by exists_prefix_block_code, avgErrorProb ≤ m * K * 2^(-α(n - s_m)) → 0! Contradiction!
  -- WAIT: for s_m = ⌈m/R⌉ = ⌈(n+2)/R⌉, we have n - s_m ≥ n * (1 - 1/R) - 3/R → ∞ as n → ∞!
  -- THAT'S SO CLEAN AND ELEMENTARY!!
  have h1R : 0 < 1 - 1 / R := by rw [sub_pos, div_lt_one hR]; exact hR1
  -- For large n, let m = n + 2, then s_m ≤ n and m ≤ k_n, and m * K * 2^(-α(n - s_m)) < 3/4
  have hcontra_n : ∀ n : ℕ, n + 2 ≤ bitsAvailable R n →
      (3 / 4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * K * (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ)) := by
    intro n hm
    have hsm : arrivalTime R (n + 2) ≤ n := (arrivalTime_le_iff hR).mpr hm
    obtain ⟨enc, dec, _, herr⟩ := exists_prefix_block_code hq0.le (by linarith) hR code n (n + 2) hm
    -- Lower bound avgErrorProb ≥ 3/4
    have havg_ge : (3 / 4 : ℝ) ≤ avgErrorProb q enc dec := by
      unfold avgErrorProb
      have hsucc : ∑ i : Fin (2 ^ (n + 2)), ∑ y : Fin n → Bool,
            (if dec y = i then bscProb q enc i y else 0) ≤ (2 : ℝ) ^ n := by
        rw [Finset.sum_comm]
        calc ∑ y : Fin n → Bool, ∑ i : Fin (2 ^ (n + 2)), (if dec y = i then bscProb q enc i y else 0)
            = ∑ y : Fin n → Bool, bscProb q enc (dec y) y := by
              refine Finset.sum_congr rfl fun y _ => by simp
          _ ≤ ∑ _y : Fin n → Bool, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              calc bscProb q enc (dec y) y
                  ≤ ∑ z : Fin n → Bool, bscProb q enc (dec y) z :=
                    Finset.single_le_sum (fun z _ => bscProb_nonneg hq0.le (by linarith) enc (dec y) z)
                      (Finset.mem_univ y)
                _ = 1 := sum_bscProb_eq_one q enc (dec y)
          _ = (2 : ℝ) ^ n := by simp
      have htot : (∑ i : Fin (2 ^ (n + 2)), ∑ y : Fin n → Bool,
            (if dec y ≠ i then bscProb q enc i y else 0)) +
          (∑ i : Fin (2 ^ (n + 2)), ∑ y : Fin n → Bool,
            (if dec y = i then bscProb q enc i y else 0)) = (2 : ℝ) ^ (n + 2) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin (2 ^ (n + 2)), _
            = ∑ i : Fin (2 ^ (n + 2)), ∑ y : Fin n → Bool, bscProb q enc i y := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by by_cases h : dec y = i <;> simp [h]
          _ = ∑ _i : Fin (2 ^ (n + 2)), (1 : ℝ) := by simp_rw [sum_bscProb_eq_one]
          _ = (2 : ℝ) ^ (n + 2) := by simp
      have h2n2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      push_cast
      rw [h2n2] at htot ⊢
      have herr_sum : 3 * (2 : ℝ) ^ n ≤ ∑ i : Fin (2 ^ (n + 2)), ∑ y : Fin n → Bool,
          (if dec y ≠ i then bscProb q enc i y else 0) := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hsum_ub : ∑ idx : Fin (n + 2), perBitErrorProb hR.le q code (idx.1 + 1) n ≤
        ((n + 2 : ℕ) : ℝ) * K * (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ)) := by
      calc ∑ idx : Fin (n + 2), perBitErrorProb hR.le q code (idx.1 + 1) n
          ≤ ∑ _idx : Fin (n + 2), (K * (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            have hsi_le : arrivalTime R (idx.1 + 1) ≤ arrivalTime R (n + 2) := by
              unfold arrivalTime
              exact Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt idx.2) hR.le)
            have hb := hbound (idx.1 + 1) n (by omega) (le_trans hsi_le hsm)
            have hexp : (2 : ℝ) ^ (-α * ((n - arrivalTime R (idx.1 + 1) : ℕ) : ℝ)) ≤
                (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hsub : (n - arrivalTime R (n + 2) : ℕ) ≤ n - arrivalTime R (idx.1 + 1) :=
                Nat.sub_le_sub_left hsi_le n
              have : ((n - arrivalTime R (n + 2) : ℕ) : ℝ) ≤ ((n - arrivalTime R (idx.1 + 1) : ℕ) : ℝ) :=
                Nat.cast_le.mpr hsub
              nlinarith
            exact hb.trans (mul_le_mul_of_nonneg_left hexp hK)
        _ = ((n + 2 : ℕ) : ℝ) * K * (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact havg_ge.trans (herr.trans hsum_ub)
  -- Pick n large enough that n + 2 ≤ ⌊R * n⌋ and RHS < 3/4
  set c := α * (1 - 1 / R) * Real.log 2
  have hc : 0 < c := mul_pos (mul_pos hα h1R) log2_pos_denom
  set B := (K + 1) * (2 : ℝ) ^ (α * (2 / R + 1))
  have hB : 0 < B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (3 / (R - 1) + 2) (16 * B / c ^ 2 + 4))
  set n := max N 2
  have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hm : n + 2 ≤ bitsAvailable R n := by
    unfold bitsAvailable
    rw [Nat.le_floor_iff (by positivity)]
    have h1 : 3 / (R - 1) < (n : ℝ) := by linarith [le_max_left (3 / (R - 1) + 2) (16 * B / c ^ 2 + 4)]
    have h2 := (div_lt_iff₀ (by linarith : 0 < R - 1)).mp h1
    push_cast; linarith
  have hsm : arrivalTime R (n + 2) ≤ n := (arrivalTime_le_iff hR).mpr hm
  have hsm_ub : (arrivalTime R (n + 2) : ℝ) ≤ ((n : ℝ) + 2) / R + 1 := by
    unfold arrivalTime
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / R)
    push_cast at this ⊢; linarith
  have hdiff_lb : (1 - 1 / R) * (n : ℝ) - (2 / R + 1) ≤ ((n - arrivalTime R (n + 2) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsm]
    have : ((n : ℝ) + 2) / R + 1 = (1 / R) * (n : ℝ) + (2 / R + 1) := by ring
    linarith
  have hpow_ub : (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (α * (2 / R + 1)) * (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hbound_n := hcontra_n n hm
  have h1 : (3 / 4 : ℝ) ≤ ((n : ℝ) + 2) * B * (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ)) := by
    have hKB : K * (2 : ℝ) ^ (α * (2 / R + 1)) ≤ B := by
      simp only [B]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (2 / R + 1)) by positivity]
    have h2 : ((n + 2 : ℕ) : ℝ) * K * (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ)) ≤
        ((n : ℝ) + 2) * B * (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ)) := by
      push_cast
      calc ((n : ℝ) + 2) * K * (2 : ℝ) ^ (-α * ((n - arrivalTime R (n + 2) : ℕ) : ℝ))
          ≤ ((n : ℝ) + 2) * K * ((2 : ℝ) ^ (α * (2 / R + 1)) * (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_ub (by positivity)
        _ = ((n : ℝ) + 2) * (K * (2 : ℝ) ^ (α * (2 / R + 1))) * (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ)) := by ring
        _ ≤ ((n : ℝ) + 2) * B * (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hKB (by positivity)
    exact hbound_n.trans h2
  -- Multiply by 2^(α(1-1/R)n) = exp(c n) > (c n)^2 / 2
  have hexp_gt : (c * (n : ℝ)) ^ 2 / 2 < (2 : ℝ) ^ (α * (1 - 1 / R) * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harg : Real.log 2 * (α * (1 - 1 / R) * (n : ℝ)) = c * (n : ℝ) := by simp only [c]; ring
    rw [harg]
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ c * (n : ℝ)) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hcn : 0 < c * (n : ℝ) := by positivity
    linarith
  have hmul_pos := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (α * (1 - 1 / R) * (n : ℝ)))
  have hcancel : (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ)) * (2 : ℝ) ^ (α * (1 - 1 / R) * (n : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hrhs_eq : ((n : ℝ) + 2) * B * (2 : ℝ) ^ (-(α * (1 - 1 / R)) * (n : ℝ)) *
      (2 : ℝ) ^ (α * (1 - 1 / R) * (n : ℝ)) = ((n : ℝ) + 2) * B := by
    rw [mul_assoc, hcancel, mul_one]
  rw [hrhs_eq] at hmul_pos
  have hn_big : 16 * B / c ^ 2 < (n : ℝ) := by
    linarith [le_max_right (3 / (R - 1) + 2) (16 * B / c ^ 2 + 4)]
  have h2' := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hn_big
  have h3' : ((n : ℝ) + 2) ≤ 2 * (n : ℝ) := by linarith
  nlinarith

lemma anytimeReliability_bddAbove {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hR : 0 < R) :
    BddAbove { α : ℝ | 0 < α ∧ R < anytimeCapacity q α } := by
  refine ⟨F3_bsc q, fun α ⟨hα0, hR_lt⟩ => ?_⟩
  by_contra hgt
  push_neg at hgt
  -- Since α > F₃(q), no R' > 0 is achievable, so anytimeCapacity q α = sSup ∅ = 0 < R!
  have hempty : { R' : ℝ | IsAnytimeAchievable q R' α } = ∅ := by
    ext R'; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hach
    exact not_le_of_gt hgt (anytime_feedback_converse hq0 hq1 hach)
  have hcap0 : anytimeCapacity q α = 0 := by
    unfold anytimeCapacity; rw [hempty, Real.sSup_empty]
  linarith

lemma le_anytimeReliability_of_streaming {q ρ s R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1) (hR0 : 0 < R) (hR1 : R < 1) :
    E_cut q ρ s - ρ * R ≤ anytimeReliability q R := by
  by_cases hpos : E_cut q ρ s - ρ * R ≤ 0
  · -- anytimeReliability is ≥ 0 (sSup of a set of positives, or empty gives 0)
    have hnn : 0 ≤ anytimeReliability q R := by
      unfold anytimeReliability
      by_cases hne : ({ α : ℝ | 0 < α ∧ R < anytimeCapacity q α }).Nonempty
      · obtain ⟨α, hα⟩ := hne
        exact hα.1.le.trans (le_csSup (anytimeReliability_bddAbove hq0 hq1 hR0) hα)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hpos.trans hnn
  · push_neg at hpos
    -- For every α ∈ (0, E_cut - ρ R), pick R' ∈ (R, 1) with α < E_cut - ρ R'
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set α := max ((E_cut q ρ s - ρ * R) / 2) (E_cut q ρ s - ρ * R - ε)
    have hα0 : 0 < α := lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
    have hα_lt : α < E_cut q ρ s - ρ * R := max_lt (half_lt_self hpos) (by linarith)
    set δ := min ((1 - R) / 2) ((E_cut q ρ s - ρ * R - α) / (2 * ρ))
    have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    set R' := R + δ
    have hR'0 : 0 < R' := by linarith
    have hR'1 : R' < 1 := by linarith [min_le_left ((1 - R) / 2) ((E_cut q ρ s - ρ * R - α) / (2 * ρ))]
    have hα_lt' : α < E_cut q ρ s - ρ * R' := by
      have h1 : δ ≤ (E_cut q ρ s - ρ * R - α) / (2 * ρ) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ρ)).mp h1
      simp only [R']; nlinarith
    have hach := isAnytimeAchievable_of_indivPrefix hq0.le (by linarith)
      (thm_streaming_cut_a hq0 hq1 hρ0 hs0 hs1 hR'0 hR'1 hα0 hα_lt')
    have hR_lt_cap : R < anytimeCapacity q α :=
      lt_of_lt_of_le (by linarith : R < R')
        (le_csSup (anytimeCapacity_bddAbove hq0 hq1) hach)
    have hα_le : α ≤ anytimeReliability q R :=
      le_csSup (anytimeReliability_bddAbove hq0 hq1 hR0) ⟨hα0, hR_lt_cap⟩
    have : E_cut q ρ s - ρ * R - ε ≤ α := le_max_right _ _
    linarith

/-! ### 6. Theorem 2(c): Streaming Sphere-Packing Floor -/

lemma E_sp_eq_spherePackingExp {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hR0 : 0 < R) (hRC : R < C_bsc q) :
    E_sp q R = spherePackingExp q R := by
  obtain ⟨a, ha1, ha_eq⟩ := exists_unique_RParam_eq hq0 hq1 hR0 hRC
  set ρ_a := a - 1
  have hρa0 : 0 ≤ ρ_a := by linarith
  have hval : E0_bsc q ρ_a - ρ_a * R = spherePackingExp q R := by
    rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith), show 1 + ρ_a = a by simp [ρ_a],
      ← ha_eq, spherePackingExp_RParam hq0 hq1 ha1.le]
  unfold E_sp
  apply le_antisymm
  · refine csSup_le ⟨spherePackingExp q R, ρ_a, hρa0, hval.symm⟩ ?_
    rintro v ⟨ρ, hρ0, rfl⟩
    rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith), ← ha_eq,
      spherePackingExp_RParam hq0 hq1 ha1.le]
    have htan := B_func_le_tangent hq0 hq1 ha1.le (by linarith : (1 : ℝ) ≤ 1 + ρ)
    linarith
  · refine le_csSup ⟨spherePackingExp q R, ?_⟩ ⟨ρ_a, hρa0, hval.symm⟩
    rintro v ⟨ρ, hρ0, rfl⟩
    rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith), ← ha_eq,
      spherePackingExp_RParam hq0 hq1 ha1.le]
    have htan := B_func_le_tangent hq0 hq1 ha1.le (by linarith : (1 : ℝ) ≤ 1 + ρ)
    linarith

/-- **Theorem 2(c)** (`thm:streaming-cut(c)`): For every `R ∈ (0, C)`,
`α*(R) ≥ E_≤3(q, R)`; `R_tan(q) < R₃(q) < R_crit(q)`; and for every `R ∈ [R₃(q), C)`,
`α*(R) ≥ E_sp(q, R) ≥ E_f(q, R)`. -/
theorem thm_streaming_cut_c {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (∀ R : ℝ, 0 < R → R < C_bsc q → E_le3_bsc q R ≤ anytimeReliability q R) ∧
    (R_tan_bsc q < R_3 q ∧ R_3 q < R_crit q) ∧
    (∀ R : ℝ, R_3 q ≤ R → R < C_bsc q →
      E_sp q R ≤ anytimeReliability q R ∧ E_f_bsc q R ≤ E_sp q R) := by
  have hord := rate_thresholds_ordered hq0 hq1
  have hfloor : ∀ R : ℝ, 0 < R → R < C_bsc q → E_le3_bsc q R ≤ anytimeReliability q R := by
    intro R hR0 hRC
    have hR1 : R < 1 := lt_trans hRC (C_bsc_lt_one hq0 hq1)
    unfold E_le3_bsc
    refine csSup_le ⟨E0_bsc q 1 - 1 * R, 1, by norm_num, by norm_num, rfl⟩ ?_
    rintro v ⟨ρ, hρ0, hρ3, rfl⟩
    have hgt := gallager_tilt_strict_lt hq0 hq1 hρ0 hρ3
    rw [← hgt.2.2]
    exact le_anytimeReliability_of_streaming hq0 hq1 hρ0
      (div_pos hρ0 (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) hR0 hR1
  refine ⟨hfloor, hord, fun R hR3 hRC => ?_⟩
  have hR3_pos : 0 < R_3 q := by
    unfold R_3; rw [E0_deriv_eq_RParam hq0 (by linarith) (by norm_num)]
    exact RParam_pos hq0 hq1 (by norm_num)
  have hR0 : 0 < R := lt_of_lt_of_le hR3_pos hR3
  obtain ⟨a, ha1, ha_eq⟩ := exists_unique_RParam_eq hq0 hq1 hR0 hRC
  have ha_le4 : a ≤ 4 := by
    by_contra hgt; push_neg at hgt
    have := strictAntiOn_RParam hq0 hq1 (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 4))
      (Set.mem_Ici.mpr (by linarith)) hgt
    rw [ha_eq] at this
    have hR3_eq : R_3 q = RParam q 4 := by
      unfold R_3; rw [E0_deriv_eq_RParam hq0 (by linarith) (by norm_num)]; norm_num
    linarith
  have ha_gt1 : 1 < a := ha1
  have hEsp_le_Ele3 : E_sp q R ≤ E_le3_bsc q R := by
    have hsp := E_sp_eq_spherePackingExp hq0 hq1 hR0 hRC
    rw [← ha_eq, spherePackingExp_RParam hq0 hq1 ha1.le] at hsp
    rw [ha_eq] at hsp
    rw [hsp]
    have hmem : B_func q a - (a - 1) * R ∈
        { v : ℝ | ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 3 ∧ v = E0_bsc q ρ - ρ * R } :=
      ⟨a - 1, by linarith, by linarith, by
        rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith), show 1 + (a - 1) = a by ring]⟩
    refine le_csSup ⟨D_bsc q, ?_⟩ hmem
    rintro v ⟨ρ, hρ0, _, rfl⟩
    have := E0_bsc_lt_D_bsc hq0 hq1 hρ0.le
    nlinarith
  have hEf_le_Esp : E_f_bsc q R ≤ E_sp q R := by
    have hbzh := lem_bzh_bound hq0 hq1 hR0 hRC
    rw [E_sp_eq_spherePackingExp hq0 hq1 hR0 hRC]
    have hle : E_BZH_bsc q R ≤ spherePackingExp q R := by
      unfold E_BZH_bsc tangentBound
      have hmem : spherePackingExp q R ∈ { val : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity q) 1,
          val = (1 - t) * zeroRateExp q + t * spherePackingExp q (R / t) } :=
        ⟨1, ⟨(div_le_one (C_bsc_pos hq0 hq1)).mpr hRC.le, le_rfl⟩, by simp⟩
      refine csInf_le ⟨0, ?_⟩ hmem
      rintro val ⟨t, ht, rfl⟩
      have ht0 : 0 < t := lt_of_lt_of_le (div_pos hR0 (C_bsc_pos hq0 hq1)) ht.1
      have hzero_nn : 0 ≤ zeroRateExp q := (F3_bsc_pos hq0 hq1).le
      have hsp_nn : 0 ≤ spherePackingExp q (R / t) := by
        have hRt0 : 0 < R / t := div_pos hR0 ht0
        have hRtC : R / t ≤ bscCapacity q := by
          rw [div_le_iff₀ ht0]
          have := (div_le_iff₀ (C_bsc_pos hq0 hq1)).mp ht.1
          unfold C_bsc at this; linarith
        rcases eq_or_lt_of_le hRtC with heq | hlt
        · rw [heq]; unfold spherePackingExp
          have h1 : 1 - bscCapacity q = BscFeedbackExactReliabilitySupport.binEntropy q := by
            unfold bscCapacity; ring
          rw [h1, h2InvLeft_eq_of_eq hq0.le hq1.le, klBernBits_self hq0 (by linarith)]
        · obtain ⟨b, hb1, hb_eq⟩ := exists_unique_RParam_eq hq0 hq1 hRt0 hlt
          rw [← hb_eq, spherePackingExp_RParam hq0 hq1 hb1.le]
          have htan := B_func_le_tangent hq0 hq1 hb1.le le_rfl
          rw [B_func_one] at htan; linarith
      nlinarith [ht.2]
    exact hbzh.trans hle
  exact ⟨hEsp_le_Ele3.trans (hfloor R hR0 hRC), hEf_le_Esp⟩

/-! ### 7. Corollary 1 (`cor:sqrt-rate`) and Theorem 1 (`thm:zero-rate`) -/

/-- Auxiliary elementary bound: `ln(cosh x) ≤ x^2 / 2` for all `x : ℝ`. -/
lemma logCosh_le_half_sq (x : ℝ) : logCosh x ≤ x ^ 2 / 2 := by
  -- Equivalent to cosh x ≤ exp(x^2 / 2); proved via derivative of x^2 / 2 - logCosh x ≥ 0 for x ≥ 0
  suffices h : ∀ y : ℝ, 0 ≤ y → logCosh y ≤ y ^ 2 / 2 by
    rcases le_or_gt 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (by linarith)
      unfold logCosh at this ⊢
      rw [Real.cosh_neg] at this
      linarith
  intro y hy
  have hmono : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - logCosh t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact (h1.fun_sub (hasDerivAt_logCosh t)).continuousAt.continuousWithinAt
    · intro t _
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact (h1.fun_sub (hasDerivAt_logCosh t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      rw [(h1.fun_sub (hasDerivAt_logCosh t)).deriv]
      -- Show tanh t ≤ t for t ≥ 0 (derivative of t - tanh t is 1 - 1/cosh^2 t ≥ 0)
      have hmt : MonotoneOn (fun u : ℝ => u - Real.tanh u) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro u _
          exact ((hasDerivAt_id' u).fun_sub (hasDerivAt_tanh u)).continuousAt.continuousWithinAt
        · intro u _
          exact ((hasDerivAt_id' u).fun_sub (hasDerivAt_tanh u)).differentiableAt.differentiableWithinAt
        · intro u _
          rw [((hasDerivAt_id' u).fun_sub (hasDerivAt_tanh u)).deriv]
          have h1c : 1 ≤ Real.cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
          have hinv : (Real.cosh u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1c
          linarith
      have h0 := hmt (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le) (Set.mem_Ioi.mp ht).le
      simp at h0
      linarith
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hy) hy
  dsimp only at h0
  have h00 : (0 : ℝ) ^ 2 / 2 - logCosh 0 = 0 := by simp [logCosh]
  linarith

/-- Auxiliary elementary bound: `logCosh (a + h) ≤ logCosh a + h * tanh a + h^2 / 2` for all `a, h`. -/
lemma logCosh_add_le (a h : ℝ) : logCosh (a + h) ≤ logCosh a + h * Real.tanh a + h ^ 2 / 2 := by
  -- Use f(t) = logCosh a + t * tanh a + t^2 / 2 - logCosh(a + t), f(0) = 0,
  -- f'(t) = tanh a + t - tanh(a + t). Since (tanh)'(u) = 1/cosh^2 u ≤ 1,
  -- |tanh(a + t) - tanh a| ≤ |t|, so f'(t) ≥ 0 for t ≥ 0 and f'(t) ≤ 0 for t ≤ 0!
  have hlip : ∀ u v : ℝ, u ≤ v → Real.tanh v - Real.tanh u ≤ v - u := by
    intro u v huv
    have hm : Monotone (fun x : ℝ => x - Real.tanh x) := by
      apply monotone_of_deriv_nonneg
      · intro x; exact ((hasDerivAt_id' x).fun_sub (hasDerivAt_tanh x)).differentiableAt
      · intro x
        rw [((hasDerivAt_id' x).fun_sub (hasDerivAt_tanh x)).deriv]
        have h1c : 1 ≤ Real.cosh x ^ 2 := by nlinarith [Real.one_le_cosh x]
        linarith [inv_le_one_of_one_le₀ h1c]
    have := hm huv
    linarith
  rcases le_or_gt 0 h with hh | hh
  · have hm : MonotoneOn (fun t : ℝ => logCosh a + t * Real.tanh a + t ^ 2 / 2 - logCosh (a + t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro t _
        have hd1 : HasDerivAt (fun x : ℝ => logCosh a + x * Real.tanh a + x ^ 2 / 2)
            (Real.tanh a + t) t := by
          have h1 := (hasDerivAt_const t (logCosh a)).fun_add ((hasDerivAt_id' t).mul_const (Real.tanh a))
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (h1.fun_add h2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x : ℝ => logCosh (a + x)) (Real.tanh (a + t)) t := by
          have := (hasDerivAt_logCosh (a + t)).comp t ((hasDerivAt_id' t).const_add a)
          simpa [Function.comp_def] using this
        exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
      · intro t _
        have hd1 : HasDerivAt (fun x : ℝ => logCosh a + x * Real.tanh a + x ^ 2 / 2)
            (Real.tanh a + t) t := by
          have h1 := (hasDerivAt_const t (logCosh a)).fun_add ((hasDerivAt_id' t).mul_const (Real.tanh a))
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (h1.fun_add h2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x : ℝ => logCosh (a + x)) (Real.tanh (a + t)) t := by
          have := (hasDerivAt_logCosh (a + t)).comp t ((hasDerivAt_id' t).const_add a)
          simpa [Function.comp_def] using this
        exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hd1 : HasDerivAt (fun x : ℝ => logCosh a + x * Real.tanh a + x ^ 2 / 2)
            (Real.tanh a + t) t := by
          have h1 := (hasDerivAt_const t (logCosh a)).fun_add ((hasDerivAt_id' t).mul_const (Real.tanh a))
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (h1.fun_add h2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x : ℝ => logCosh (a + x)) (Real.tanh (a + t)) t := by
          have := (hasDerivAt_logCosh (a + t)).comp t ((hasDerivAt_id' t).const_add a)
          simpa [Function.comp_def] using this
        rw [(hd1.fun_sub hd2).deriv]
        have := hlip a (a + t) (by linarith [Set.mem_Ioi.mp ht])
        linarith
    have h0 := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hh) hh
    simp at h0
    linarith
  · have hm : AntitoneOn (fun t : ℝ => logCosh a + t * Real.tanh a + t ^ 2 / 2 - logCosh (a + t)) (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      · intro t _
        have hd1 : HasDerivAt (fun x : ℝ => logCosh a + x * Real.tanh a + x ^ 2 / 2)
            (Real.tanh a + t) t := by
          have h1 := (hasDerivAt_const t (logCosh a)).fun_add ((hasDerivAt_id' t).mul_const (Real.tanh a))
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (h1.fun_add h2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x : ℝ => logCosh (a + x)) (Real.tanh (a + t)) t := by
          have := (hasDerivAt_logCosh (a + t)).comp t ((hasDerivAt_id' t).const_add a)
          simpa [Function.comp_def] using this
        exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
      · intro t _
        have hd1 : HasDerivAt (fun x : ℝ => logCosh a + x * Real.tanh a + x ^ 2 / 2)
            (Real.tanh a + t) t := by
          have h1 := (hasDerivAt_const t (logCosh a)).fun_add ((hasDerivAt_id' t).mul_const (Real.tanh a))
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (h1.fun_add h2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x : ℝ => logCosh (a + x)) (Real.tanh (a + t)) t := by
          have := (hasDerivAt_logCosh (a + t)).comp t ((hasDerivAt_id' t).const_add a)
          simpa [Function.comp_def] using this
        exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Iic] at ht
        have hd1 : HasDerivAt (fun x : ℝ => logCosh a + x * Real.tanh a + x ^ 2 / 2)
            (Real.tanh a + t) t := by
          have h1 := (hasDerivAt_const t (logCosh a)).fun_add ((hasDerivAt_id' t).mul_const (Real.tanh a))
          have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (h1.fun_add h2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun x : ℝ => logCosh (a + x)) (Real.tanh (a + t)) t := by
          have := (hasDerivAt_logCosh (a + t)).comp t ((hasDerivAt_id' t).const_add a)
          simpa [Function.comp_def] using this
        rw [(hd1.fun_sub hd2).deriv]
        have := hlip (a + t) a (by linarith [Set.mem_Iio.mp ht])
        linarith
    have h0 := hm (Set.mem_Iic.mpr hh.le) (Set.mem_Iic.mpr (le_refl 0)) hh.le
    simp at h0
    linarith

set_option maxHeartbeats 1200000 in
/-- **Corollary 1** (`cor:sqrt-rate`): For every `q ∈ (0, 1/2)`, there exist `R_max > 0`
and `C_q > 0` such that for all `R ∈ (0, R_max)`,
`0 ≤ F₃(q) - α*(R) ≤ (2 L / √(27 ln 2)) √R + C_q * R`. -/
theorem cor_sqrt_rate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∃ R_max > 0, ∃ C_q > 0, ∀ R : ℝ, 0 < R → R < R_max →
      0 ≤ F3_bsc q - anytimeReliability q R ∧
      F3_bsc q - anytimeReliability q R ≤
        (2 * L_bsc q / Real.sqrt (27 * Real.log 2)) * Real.sqrt R + C_q * R := by
  have hL := L_bsc_pos hq0 hq1
  have hlog2 := log2_pos_denom
  set T := Real.tanh (L_bsc q / 6)
  have hT0 : 0 < T := by
    simp only [T, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  -- Choose R_max small enough that R < 1 and s = 2/3 + L/(27 T ρ) ∈ (2/3, 1) where ρ = L/√(27 R ln 2)
  set R_max := min (1 / 2) (T ^ 2 / (3 * Real.log 2))
  have hRmax : 0 < R_max := lt_min (by norm_num) (div_pos (sq_pos_of_pos hT0) (by positivity))
  -- Explicit C_q from the exact quadratic remainder of logCosh_add_le & logCosh_le_half_sq
  set C_q := 54 * (L_bsc q ^ 2 + L_bsc q) *
    (1 / (27 * T) ^ 2 + 1 / (6 * 27 * T) + 1)
  have hCq : 0 < C_q := by positivity
  refine ⟨R_max, hRmax, C_q, hCq, fun R hR0 hR_lt => ?_⟩
  have hR1 : R < 1 := lt_of_lt_of_le hR_lt (le_trans (min_le_left _ _) (by norm_num))
  -- Upper bound α*(R) ≤ F₃(q)
  have hupper : anytimeReliability q R ≤ F3_bsc q := by
    unfold anytimeReliability
    by_cases hne : ({ α : ℝ | 0 < α ∧ R < anytimeCapacity q α }).Nonempty
    · refine csSup_le hne fun α hα => ?_
      by_contra hgt; push_neg at hgt
      have h0 : anytimeCapacity q α = 0 := by
        unfold anytimeCapacity
        have hemp : { R' : ℝ | IsAnytimeAchievable q R' α } = ∅ := by
          ext R'; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hach'
          have := anytime_feedback_converse hq0 hq1 hach'
          linarith
        rw [hemp, Real.sSup_empty]
      linarith [hα.2]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact (F3_bsc_pos hq0 hq1).le
  refine ⟨by linarith, ?_⟩
  -- Lower bound α*(R) ≥ E(ρ, s) - ρ R at ρ = L / √(27 R ln 2), s = 2/3 + L/(27 T ρ)
  set ρ := L_bsc q / Real.sqrt (27 * R * Real.log 2)
  have hρ0 : 0 < ρ := div_pos hL (Real.sqrt_pos.mpr (by positivity))
  set h := L_bsc q / (27 * T * ρ)
  have hh0 : 0 < h := div_pos hL (by positivity)
  have hh_eq : h = Real.sqrt (27 * R * Real.log 2) / (27 * T) := by
    have hrt : 0 < Real.sqrt (27 * R * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [h, ρ]; field_simp [hL.ne', hT0.ne', hrt.ne']
  have hh_lt : h < 1 / 3 := by
    rw [hh_eq, div_lt_iff₀ (by positivity)]
    have hR2 : R < T ^ 2 / (3 * Real.log 2) := lt_of_lt_of_le hR_lt (min_le_right _ _)
    have hsq : 27 * R * Real.log 2 < (9 * T) ^ 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 3 * Real.log 2)).mp hR2
      nlinarith
    have hrt := (Real.sqrt_lt' (by positivity : 0 < 9 * T)).mpr hsq
    linarith
  set s := (2 : ℝ) / 3 + h
  have hs0 : 0 < s := by simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  have hach := le_anytimeReliability_of_streaming hq0 hq1 hρ0 hs0 hs1 hR0 hR1
  -- Bound ln A(s) - ln(2^(-F₃)) and ln B(ρ, s) - ln(2^(-F₃))
  have hlnF3 : Real.log ((2 : ℝ) ^ (-F3_bsc q)) =
      Real.log (2 * Real.sqrt ((1 - q) * q)) + Real.log (Real.cosh (L_bsc q / 6)) := by
    have hp : 0 < 1 - q := by linarith
    have h2sq : (0 : ℝ) < 2 * Real.sqrt ((1 - q) * q) := by positivity
    rw [← A_cut_third hq0 (by linarith), A_cut_eq_cosh hq0 (by linarith) (1 / 3),
      Real.log_mul h2sq.ne' (Real.cosh_pos _).ne']
    congr 1
    rw [show ((1 : ℝ) / 3 - 1 / 2) * L_bsc q = -(L_bsc q / 6) by ring, Real.cosh_neg]
  have hlnA : Real.log (A_cut q s) - Real.log ((2 : ℝ) ^ (-F3_bsc q)) ≤
      L_bsc q ^ 2 / (27 * ρ) + (L_bsc q * h) ^ 2 / 2 := by
    have hp : 0 < 1 - q := by linarith
    have h2sq : (0 : ℝ) < 2 * Real.sqrt ((1 - q) * q) := by positivity
    rw [A_cut_eq_cosh hq0 (by linarith) s,
      Real.log_mul h2sq.ne' (Real.cosh_pos _).ne',
      hlnF3]
    have harg : (s - 1 / 2) * L_bsc q = L_bsc q / 6 + L_bsc q * h := by simp only [s]; ring
    rw [harg]
    have hlc := logCosh_add_le (L_bsc q / 6) (L_bsc q * h)
    unfold logCosh at hlc
    have hlin : L_bsc q * h * T = L_bsc q ^ 2 / (27 * ρ) := by
      simp only [h]; field_simp [hT0.ne', hρ0.ne']
    linarith
  have hlnB : Real.log (B_cut q ρ s) - Real.log ((2 : ℝ) ^ (-F3_bsc q)) ≤
      L_bsc q ^ 2 / (27 * ρ) +
        ((L_bsc q * h) ^ 2 / 8 + L_bsc q ^ 2 * h / (6 * ρ) + L_bsc q ^ 2 * h ^ 2 / (8 * ρ)) := by
    have hp : 0 < 1 - q := by linarith
    have h2sq : (0 : ℝ) < 2 * Real.sqrt ((1 - q) * q) := by positivity
    rw [B_cut_eq_cosh hq0 (by linarith) hρ0 s,
      Real.log_mul (mul_pos h2sq (Real.cosh_pos _)).ne' (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne',
      Real.log_mul h2sq.ne' (Real.cosh_pos _).ne',
      Real.log_rpow (Real.cosh_pos _), hlnF3]
    have harg1 : (1 - s) * L_bsc q / 2 = L_bsc q / 6 + (-(L_bsc q * h / 2)) := by simp only [s]; ring
    rw [harg1]
    have hlc1 := logCosh_add_le (L_bsc q / 6) (-(L_bsc q * h / 2))
    have hlc2 := logCosh_le_half_sq (s * L_bsc q / (2 * ρ))
    unfold logCosh at hlc1 hlc2
    have h2 : ρ * ((s * L_bsc q / (2 * ρ)) ^ 2 / 2) =
        L_bsc q ^ 2 / (18 * ρ) + L_bsc q ^ 2 * h / (6 * ρ) + L_bsc q ^ 2 * h ^ 2 / (8 * ρ) := by
      simp only [s]; field_simp [hρ0.ne']; ring
    have hlin : -(L_bsc q * h / 2) * T = -(L_bsc q ^ 2 / (54 * ρ)) := by
      simp only [h]; field_simp [hT0.ne', hρ0.ne']; ring
    simp only [T] at hlin
    have hsq1 : (-(L_bsc q * h / 2)) ^ 2 / 2 = (L_bsc q * h) ^ 2 / 8 := by ring
    have hfrac : -(L_bsc q ^ 2 / (54 * ρ)) + L_bsc q ^ 2 / (18 * ρ) = L_bsc q ^ 2 / (27 * ρ) := by
      field_simp [hρ0.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hlc2 hρ0.le]
  -- Simplify each remainder term in terms of R:
  have hsq_rt : Real.sqrt (27 * R * Real.log 2) ^ 2 = 27 * R * Real.log 2 :=
    Real.sq_sqrt (by positivity)
  have hLh_sq : (L_bsc q * h) ^ 2 = 27 * L_bsc q ^ 2 / (27 * T) ^ 2 * R * Real.log 2 := by
    rw [hh_eq, mul_div_assoc', div_pow, mul_pow, hsq_rt]; ring
  have hL2hρ : L_bsc q ^ 2 * h / (6 * ρ) = 27 * L_bsc q / (6 * 27 * T) * R * Real.log 2 := by
    have hrt : 0 < Real.sqrt (27 * R * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hh_eq]; simp only [ρ]
    field_simp [hL.ne', hT0.ne', hrt.ne']
    nlinarith [hsq_rt]
  have hrem_A : (L_bsc q * h) ^ 2 / 2 ≤ C_q * R * Real.log 2 := by
    rw [hLh_sq]; simp only [C_q]
    have h1 : 27 * L_bsc q ^ 2 / (27 * T) ^ 2 / 2 ≤
        54 * (L_bsc q ^ 2 + L_bsc q) * (1 / (27 * T) ^ 2 + 1 / (6 * 27 * T) + 1) := by
      have ha : 27 * L_bsc q ^ 2 / (27 * T) ^ 2 / 2 =
          27 * L_bsc q ^ 2 * (1 / (27 * T) ^ 2) / 2 := by ring
      rw [ha]
      have hb : 0 ≤ 27 * L_bsc q ^ 2 * (1 / (27 * T) ^ 2) := by positivity
      have hc : 27 * L_bsc q ^ 2 * (1 / (27 * T) ^ 2) ≤
          54 * (L_bsc q ^ 2 + L_bsc q) * (1 / (27 * T) ^ 2 + 1 / (6 * 27 * T) + 1) :=
        mul_le_mul (by nlinarith) (by linarith [show (0 : ℝ) ≤ 1 / (6 * 27 * T) + 1 by positivity])
          (by positivity) (by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ R * Real.log 2 by positivity)
    linarith
  have hrem_B : (L_bsc q * h) ^ 2 / 8 + L_bsc q ^ 2 * h / (6 * ρ) + L_bsc q ^ 2 * h ^ 2 / (8 * ρ) ≤
      C_q * R * Real.log 2 := by
    have h3 : L_bsc q ^ 2 * h ^ 2 / (8 * ρ) ≤ L_bsc q ^ 2 * h / (6 * ρ) := by
      have hnum : L_bsc q ^ 2 * h ^ 2 ≤ L_bsc q ^ 2 * h := by
        nlinarith [sq_nonneg (L_bsc q), hh0, hh_lt]
      calc L_bsc q ^ 2 * h ^ 2 / (8 * ρ) ≤ L_bsc q ^ 2 * h / (8 * ρ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ L_bsc q ^ 2 * h / (6 * ρ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h4 : (L_bsc q * h) ^ 2 / 8 + L_bsc q ^ 2 * h / (6 * ρ) + L_bsc q ^ 2 * h ^ 2 / (8 * ρ) ≤
        (L_bsc q * h) ^ 2 / 8 + 2 * (L_bsc q ^ 2 * h / (6 * ρ)) := by linarith
    refine h4.trans ?_
    rw [hLh_sq, hL2hρ]; simp only [C_q]
    have hcoef : 27 * L_bsc q ^ 2 / (27 * T) ^ 2 / 8 + 2 * (27 * L_bsc q / (6 * 27 * T)) ≤
        54 * (L_bsc q ^ 2 + L_bsc q) * (1 / (27 * T) ^ 2 + 1 / (6 * 27 * T) + 1) := by
      have ht1 : 27 * L_bsc q ^ 2 / (27 * T) ^ 2 / 8 ≤ 54 * L_bsc q ^ 2 * (1 / (27 * T) ^ 2) := by
        have : 0 ≤ 27 * L_bsc q ^ 2 / (27 * T) ^ 2 := by positivity
        linarith [show 54 * L_bsc q ^ 2 * (1 / (27 * T) ^ 2) = 2 * (27 * L_bsc q ^ 2 / (27 * T) ^ 2) by ring]
      have ht2 : 2 * (27 * L_bsc q / (6 * 27 * T)) = 54 * L_bsc q * (1 / (6 * 27 * T)) := by ring
      have ht3 : 54 * L_bsc q ^ 2 * (1 / (27 * T) ^ 2) + 54 * L_bsc q * (1 / (6 * 27 * T)) ≤
          54 * (L_bsc q ^ 2 + L_bsc q) * (1 / (27 * T) ^ 2 + 1 / (6 * 27 * T) + 1) := by
        have hpos1 : 0 ≤ 54 * L_bsc q ^ 2 * (1 / (6 * 27 * T) + 1) := by positivity
        have hpos2 : 0 ≤ 54 * L_bsc q * (1 / (27 * T) ^ 2 + 1) := by positivity
        linarith [show 54 * (L_bsc q ^ 2 + L_bsc q) * (1 / (27 * T) ^ 2 + 1 / (6 * 27 * T) + 1) =
          54 * L_bsc q ^ 2 * (1 / (27 * T) ^ 2) + 54 * L_bsc q * (1 / (6 * 27 * T)) +
          54 * L_bsc q ^ 2 * (1 / (6 * 27 * T) + 1) + 54 * L_bsc q * (1 / (27 * T) ^ 2 + 1) by ring]
      linarith
    have h2 := mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ R * Real.log 2 by positivity)
    linarith
  have hln_max : Real.log (max (A_cut q s) (B_cut q ρ s)) - Real.log ((2 : ℝ) ^ (-F3_bsc q)) ≤
      L_bsc q ^ 2 / (27 * ρ) + C_q * R * Real.log 2 := by
    rcases le_total (A_cut q s) (B_cut q ρ s) with hAB | hBA
    · rw [max_eq_right hAB]; linarith
    · rw [max_eq_left hBA]; linarith
  have hFE : F3_bsc q - E_cut q ρ s ≤ L_bsc q ^ 2 / (27 * ρ * Real.log 2) + C_q * R := by
    unfold E_cut log2
    have hlog2F : Real.log ((2 : ℝ) ^ (-F3_bsc q)) = -F3_bsc q * Real.log 2 := by
      rw [Real.log_rpow (by norm_num)]
    rw [hlog2F] at hln_max
    have hdiv := div_le_div_of_nonneg_right hln_max hlog2.le
    have h1 : (Real.log (max (A_cut q s) (B_cut q ρ s)) - -F3_bsc q * Real.log 2) / Real.log 2 =
        F3_bsc q - -(Real.log (max (A_cut q s) (B_cut q ρ s)) / Real.log 2) := by
      field_simp [hlog2.ne']; ring
    have h2 : (L_bsc q ^ 2 / (27 * ρ) + C_q * R * Real.log 2) / Real.log 2 =
        L_bsc q ^ 2 / (27 * ρ * Real.log 2) + C_q * R := by
      field_simp [hlog2.ne', hρ0.ne']
    rw [h1, h2] at hdiv
    exact hdiv
  have hL2ρ : L_bsc q ^ 2 / (27 * ρ * Real.log 2) + ρ * R =
      (2 * L_bsc q / Real.sqrt (27 * Real.log 2)) * Real.sqrt R := by
    have hrt_split : Real.sqrt (27 * R * Real.log 2) =
        Real.sqrt (27 * Real.log 2) * Real.sqrt R := by
      rw [show 27 * R * Real.log 2 = (27 * Real.log 2) * R by ring,
        Real.sqrt_mul (by positivity)]
    have hrt1 : 0 < Real.sqrt (27 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
    have hrt2 : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
    have hsq1 : Real.sqrt (27 * Real.log 2) ^ 2 = 27 * Real.log 2 := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
    simp only [ρ, hrt_split]
    field_simp [hL.ne', hrt1.ne', hrt2.ne', hlog2.ne']
    nlinarith [hsq1, hsq2]
  linarith

/-- **Theorem 1** (`thm:zero-rate`): Zero-rate threshold and feedback separation for `BSC(q)`.
(i) With noiseless causal feedback: `lim_{R ↓ 0} α*(R) = F₃(q)`, `C_any(α) > 0` for
`α ∈ (0, F₃(q))`, and `C_any(α) = 0` for `α > F₃(q)`.
(ii) Without feedback: every achievable positive rate satisfies `α ≤ D/2 < F₃(q)`, so
`C_any^nf(α) = 0` for all `α > D/2`, and on `(D/2, F₃(q))` feedback lifts anytime capacity
from `0` to strictly positive. -/
theorem thm_zero_rate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (Filter.Tendsto (anytimeReliability q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F3_bsc q)) ∧
     (∀ α : ℝ, 0 < α → α < F3_bsc q → 0 < anytimeCapacity q α) ∧
     (∀ α : ℝ, F3_bsc q < α → anytimeCapacity q α = 0)) ∧
    ((∀ R α : ℝ, IsAnytimeAchievableNoFeedback q R α → α ≤ D_bsc q / 2) ∧
     D_bsc q / 2 < F3_bsc q ∧
     (∀ α : ℝ, D_bsc q / 2 < α → anytimeCapacityNF q α = 0) ∧
     (∀ α : ℝ, D_bsc q / 2 < α → α < F3_bsc q →
       anytimeCapacityNF q α = 0 ∧ 0 < anytimeCapacity q α)) := by
  obtain ⟨R_max, hRmax, C_q, hCq, hsqrt⟩ := cor_sqrt_rate hq0 hq1
  have hlim : Filter.Tendsto (anytimeReliability q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F3_bsc q)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set A := 2 * L_bsc q / Real.sqrt (27 * Real.log 2)
    have hA : 0 < A := div_pos (mul_pos (by norm_num) (L_bsc_pos hq0 hq1))
      (Real.sqrt_pos.mpr (by positivity))
    set δ := min R_max (min ((ε / (2 * A)) ^ 2) (ε / (2 * C_q)))
    have hδ : 0 < δ := lt_min hRmax (lt_min (sq_pos_of_pos (div_pos hε (by positivity)))
      (div_pos hε (by positivity)))
    refine ⟨δ, hδ, fun R hR0 hRdist => ?_⟩
    have hR0' : 0 < R := Set.mem_Ioi.mp hR0
    have hRlt : R < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hR0'] at hRdist; exact hRdist
    have ⟨hge0, hle⟩ := hsqrt R hR0' (lt_of_lt_of_le hRlt (min_le_left _ _))
    have h1 : A * Real.sqrt R < ε / 2 := by
      have hR_sq : R < (ε / (2 * A)) ^ 2 :=
        lt_of_lt_of_le hRlt (le_trans (min_le_right _ _) (min_le_left _ _))
      have hrt : Real.sqrt R < ε / (2 * A) := (Real.sqrt_lt' (by positivity)).mpr hR_sq
      have := (lt_div_iff₀ (by positivity : 0 < 2 * A)).mp hrt
      linarith
    have h2 : C_q * R < ε / 2 := by
      have hR_c : R < ε / (2 * C_q) :=
        lt_of_lt_of_le hRlt (le_trans (min_le_right _ _) (min_le_right _ _))
      have := (lt_div_iff₀ (by positivity : 0 < 2 * C_q)).mp hR_c
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcap_pos : ∀ α : ℝ, 0 < α → α < F3_bsc q → 0 < anytimeCapacity q α := by
    intro α hα0 hαF
    have hev := (Metric.tendsto_nhdsWithin_nhds.mp hlim) (F3_bsc q - α) (by linarith)
    obtain ⟨δ, hδ0, hδ⟩ := hev
    set R := min (δ / 2) (1 / 2)
    have hR0 : 0 < R := lt_min (half_pos hδ0) (by norm_num)
    have hRlt : R < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
    have hdist : dist R 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hR0]; exact hRlt
    have hclose := hδ hR0 hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hclose1 : -(F3_bsc q - α) < anytimeReliability q R - F3_bsc q := hclose.1
    have hα_lt_rel : α < anytimeReliability q R := by linarith
    -- Since α < sSup {β > 0 | R < C_any(β)}, there exists β > α with R < C_any(β);
    -- Wait: monotonicity of C_any in α! If R < C_any(β) and α < β, then R < C_any(α)!
    -- Actually even simpler: directly use `hsqrt` or pick a concrete achievable rate R'!
    -- From `anytimeReliability q R > α`, there exists β > α with R < C_any(β), so there exists
    -- R' > R achievable at β > α, hence achievable at α (since 2^(-β(t-s_i)) ≤ 2^(-α(t-s_i)))!
    have hne : ({ β : ℝ | 0 < β ∧ R < anytimeCapacity q β }).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      unfold anytimeReliability at hα_lt_rel
      rw [hempty, Real.sSup_empty] at hα_lt_rel
      linarith
    obtain ⟨β, ⟨hβ0, hR_lt_capβ⟩, hα_lt_β⟩ := exists_lt_of_lt_csSup hne hα_lt_rel
    have hne_R : ({ R' : ℝ | IsAnytimeAchievable q R' β }).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      unfold anytimeCapacity at hR_lt_capβ
      rw [hempty, Real.sSup_empty] at hR_lt_capβ
      linarith
    obtain ⟨R', hR'_ach, hR_lt_R'⟩ := exists_lt_of_lt_csSup hne_R hR_lt_capβ
    have hR'_ach_α : IsAnytimeAchievable q R' α := by
      rcases hR'_ach with ⟨hR'0, _, code, K, hK, hb⟩
      refine ⟨hR'0, hα0, code, K, hK, fun i t hi ht => ?_⟩
      refine (hb i t hi ht).trans (mul_le_mul_of_nonneg_left ?_ hK)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [show (0 : ℝ) ≤ ((t - arrivalTime R' i : ℕ) : ℝ) from Nat.cast_nonneg _]
    exact lt_of_lt_of_le (lt_trans hR0 hR_lt_R')
      (le_csSup (anytimeCapacity_bddAbove hq0 hq1) hR'_ach_α)
  have hcap_zero : ∀ α : ℝ, F3_bsc q < α → anytimeCapacity q α = 0 := by
    intro α hα
    have hempty : { R : ℝ | IsAnytimeAchievable q R α } = ∅ := by
      ext R; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hach
      exact not_le_of_gt hα (anytime_feedback_converse hq0 hq1 hach)
    unfold anytimeCapacity; rw [hempty, Real.sSup_empty]
  have hnf_zero : ∀ α : ℝ, D_bsc q / 2 < α → anytimeCapacityNF q α = 0 := by
    intro α hα
    have hempty : { R : ℝ | IsAnytimeAchievableNoFeedback q R α } = ∅ := by
      ext R; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hach
      exact not_le_of_gt hα (anytime_nofeedback_converse hq0 hq1 hach)
    unfold anytimeCapacityNF; rw [hempty, Real.sSup_empty]
  have hsep := D_half_lt_F3 hq0 hq1
  refine ⟨⟨hlim, hcap_pos, hcap_zero⟩,
    ⟨fun R α hach => anytime_nofeedback_converse hq0 hq1 hach, hsep, hnf_zero,
     fun α hlo hhi => ⟨hnf_zero α hlo,
       hcap_pos α (lt_trans (div_pos (D_bsc_pos hq0 hq1) (by norm_num)) hlo) hhi⟩⟩⟩

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
