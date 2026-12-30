import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkBounds

/-!
# Uniform relative output bounds from local symmetrized divergence
-/

open Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The rescaled output/reference ratio has a count-local Lipschitz bound. -/
theorem rescaledQ_ratio_succ_diff_le :
    ∃ L : ℝ, 0 < L ∧ ∀ {lam₀ A : ℝ}, 0 ≤ lam₀ → 0 < A →
      ∀ (opt : ShamaiOptimizer lam₀ A) {y : ℕ}, 1 ≤ y →
      |(opt.rescaledQ (y + 1) / digammaWeight (y + 1) - 1) -
        (opt.rescaledQ y / digammaWeight y - 1)| ≤ L / Real.sqrt (y : ℝ) := by
  obtain ⟨M, hM, hM_dom⟩ := exists_global_dom_const
  obtain ⟨C₂, hC2, hC2_bound⟩ := rescaledQ_succ_diff_le
  refine ⟨2 * (C₂ + M), by linarith, ?_⟩
  intro lam₀ A hlam hA opt y hy_ge1
  have hy_ge1' : (1 : ℝ) ≤ y := by exact_mod_cast hy_ge1
  have hy_pos : (0 : ℝ) < y := by linarith
  have hqy := digammaWeight_pos y
  have hqy1 := digammaWeight_pos (y + 1)
  -- `q(y) / q(y + 1) ≤ 2` since `q(y + 1) ≥ (1 - 1/(y+1)) q(y) ≥ (1/2) q(y)`!
  have hq_ratio : digammaWeight y / digammaWeight (y + 1) ≤ 2 := by
    have hdiff := digammaWeight_succ_diff_le hy_ge1
    have hlo : digammaWeight y - digammaWeight y / ((y : ℝ) + 1) ≤ digammaWeight (y + 1) := by
      have := (abs_le.mp hdiff).1; linarith
    have hhalf : digammaWeight y / 2 ≤ digammaWeight (y + 1) := by
      have h1 : digammaWeight y / ((y : ℝ) + 1) ≤ digammaWeight y / 2 :=
        div_le_div_of_nonneg_left hqy.le (by norm_num) (by linarith)
      linarith
    rw [div_le_iff₀ hqy1]; linarith
  -- Algebraic identity: `q_A(y+1)/q(y+1) - q_A(y)/q(y) = ((q_A(y+1) - q_A(y)) - (q_A(y)/q(y)) (q(y+1) - q(y))) / q(y+1)`
  have hid : (opt.rescaledQ (y + 1) / digammaWeight (y + 1) - 1) -
      (opt.rescaledQ y / digammaWeight y - 1) =
      ((opt.rescaledQ (y + 1) - opt.rescaledQ y) -
        (opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y)) /
      digammaWeight (y + 1) := by
    field_simp [hqy.ne', hqy1.ne']; ring
  rw [hid, abs_div, abs_of_pos hqy1]
  have h1 := hC2_bound hlam hA opt hy_ge1
  have h2 := digammaWeight_succ_diff_le hy_ge1
  have h3 : opt.rescaledQ y / digammaWeight y ≤ M := (div_le_iff₀ hqy).mpr (hM_dom hlam hA opt y)
  have hsqrt_le : Real.sqrt (y : ℝ) ≤ (y : ℝ) + 1 := by
    have : Real.sqrt (y : ℝ) ≤ (y : ℝ) := by
      rw [Real.sqrt_le_left hy_pos.le]; nlinarith
    linarith
  have h2' : |digammaWeight (y + 1) - digammaWeight y| ≤ digammaWeight y / Real.sqrt (y : ℝ) :=
    h2.trans (div_le_div_of_nonneg_left hqy.le (Real.sqrt_pos.mpr hy_pos) hsqrt_le)
  have hnum : |(opt.rescaledQ (y + 1) - opt.rescaledQ y) -
      (opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y)| ≤
      (C₂ + M) * digammaWeight y / Real.sqrt (y : ℝ) := by
    have htri := abs_sub (opt.rescaledQ (y + 1) - opt.rescaledQ y)
      ((opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y))
    rw [abs_mul, abs_of_pos (div_pos (opt.rescaledQ_pos hlam hA y) hqy)] at htri
    have hprod : (opt.rescaledQ y / digammaWeight y) * |digammaWeight (y + 1) - digammaWeight y| ≤
        M * (digammaWeight y / Real.sqrt (y : ℝ)) :=
      mul_le_mul h3 h2' (abs_nonneg _) (by linarith)
    have hadd_eq : C₂ * digammaWeight y / Real.sqrt (y : ℝ) + M * (digammaWeight y / Real.sqrt (y : ℝ)) =
        (C₂ + M) * digammaWeight y / Real.sqrt (y : ℝ) := by ring
    linarith
  calc |(opt.rescaledQ (y + 1) - opt.rescaledQ y) -
          (opt.rescaledQ y / digammaWeight y) * (digammaWeight (y + 1) - digammaWeight y)| /
        digammaWeight (y + 1)
      ≤ ((C₂ + M) * digammaWeight y / Real.sqrt (y : ℝ)) / digammaWeight (y + 1) :=
        div_le_div_of_nonneg_right hnum hqy1.le
    _ = (C₂ + M) * (digammaWeight y / digammaWeight (y + 1)) / Real.sqrt (y : ℝ) := by ring
    _ ≤ 2 * (C₂ + M) / Real.sqrt (y : ℝ) := by
      rw [mul_comm 2 (C₂ + M)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_ratio (by linarith)) (by positivity)

/-- If a block remains within the window where the divergence is small,
a discrepancy of size `ε` would force a fixed positive divergence sum. -/
theorem relative_output_error_le_of_small_block {X M q₀ L ε : ℝ}
    (hX : 0 < X) (hM : 1 ≤ M) (hq₀ : 0 < q₀) (hL : 0 < L) (hε : 0 < ε)
    {qA q : ℕ → ℝ} (hqA : ∀ y, 0 < qA y) (hq : ∀ y, 0 < q y)
    (hdom : ∀ y, qA y ≤ M * q y) (S : Finset ℕ) (y₀ : ℕ)
    (hqmin : ∀ y ∈ S, q₀ / X ≤ q y)
    (hdiff : ∀ y : ℕ, y ∈ S → y + 1 ∈ S →
      |(qA (y + 1) / q (y + 1) - 1) - (qA y / q y - 1)| ≤ L / X)
    (hblock : Finset.Icc y₀ (y₀ + Nat.floor (ε * X / (2 * L))) ⊆ S)
    (hsmall : (∑ y ∈ S, symKL (qA y) (q y)) < q₀ * ε ^ 3 / (8 * M * L)) :
    |qA y₀ / q y₀ - 1| ≤ ε := by
  by_contra! hbad
  let N := Nat.floor (ε * X / (2 * L))
  let f := fun y => qA y / q y - 1
  have hm (j : ℕ) (hj : j ≤ N) : y₀ + j ∈ S :=
    hblock (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left hj _⟩)
  have hstep (j : ℕ) (hj : j ≤ N) : |f (y₀ + j) - f y₀| ≤ (j : ℝ) * (L / X) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ N := by omega
      rw [Nat.cast_succ, Nat.add_succ]
      exact (abs_sub_le (f (y₀ + j + 1)) (f (y₀ + j)) (f y₀)).trans (by
        have h := hdiff (y₀ + j) (hm j hj') (by simpa only [Nat.add_succ] using hm (j + 1) hj)
        linarith only [ih hj', h])
  have hstay (j : ℕ) (hj : j ≤ N) : ε / 2 ≤ |f (y₀ + j)| := by
    have h := abs_sub_abs_le_abs_sub (f y₀) (f (y₀ + j))
    rw [abs_sub_comm (f y₀)] at h
    have hcast : (j : ℝ) ≤ ε * X / (2 * L) :=
      (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
    have hmul := mul_le_mul_of_nonneg_right hcast (show 0 ≤ L / X by positivity)
    have heq : ε * X / (2 * L) * (L / X) = ε / 2 := by field_simp [hX.ne', hL.ne']
    rw [heq] at hmul
    change ε < |f y₀| at hbad
    linarith only [h, hstep j hj, hbad, hmul]
  have hpt (y : ℕ) (hy : y ∈ Finset.Icc y₀ (y₀ + N)) :
      (q₀ / X) * (ε / 2) ^ 2 / M ≤ symKL (qA y) (q y) := by
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Icc.mp hy
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hylo
    have hj : j ≤ N := by omega
    have hs := pow_le_pow_left₀ (show 0 ≤ ε / 2 by positivity) (hstay j hj) 2
    rw [sq_abs] at hs
    exact (div_le_div_of_nonneg_right (mul_le_mul (hqmin _ (hm j hj)) hs (sq_nonneg _)
      (hq _).le) (by linarith)).trans (symKL_ge_sq_div hM (hqA _) (hq _) (hdom _))
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Nat.card_Icc, show y₀ + N + 1 - y₀ = N + 1 by omega, nsmul_eq_mul] at hsum
  have hc : ε * X / (2 * L) ≤ ((N + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hlow : q₀ * ε ^ 3 / (8 * M * L) ≤ (∑ y ∈ S, symKL (qA y) (q y)) := by
    calc
      _ = (ε * X / (2 * L)) * ((q₀ / X) * (ε / 2) ^ 2 / M) := by
        field_simp [hX.ne', hL.ne', (show M ≠ 0 by linarith)]
        ring
      _ ≤ _ := ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hsum).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hblock (fun y _ _ => symKL_nonneg (hqA y) (hq y)))
  exact (not_lt_of_ge hlow) hsmall

run_cmd do
  for declaration in #[``rescaledQ_ratio_succ_diff_le, ``relative_output_error_le_of_small_block] do
    let extra := (← Lean.collectAxioms declaration).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
