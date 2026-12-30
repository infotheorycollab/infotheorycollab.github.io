import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser
import Mathlib.Analysis.Calculus.Taylor

/-!
# Left-tail bound for centered Poisson renewals

At small Poisson parameter, the quadratic Taylor remainder becomes a
linear error after dividing by the parameter.
-/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem normalized_dst_left_bound {s : ℕ}
    (F : Fin s → ℝ → ℝ) (a : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hzero : ∀ i, F i 0 = 0)
    (hder : ∀ i, HasDerivAt (F i) (a i) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ≤ 0 →
      |F i (Real.exp x) / Real.exp x - a i| ≤ C * Real.exp x := by
  have hTaylor (i : Fin s) : ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |F i z - a i * z| ≤ L * z ^ 2 := by
    have hs : ContDiffOn ℝ (1 + 1) (F i) (Set.Icc 0 1) := (hF i).of_le le_top |>.contDiffOn
    obtain ⟨L, hL⟩ := exists_taylor_mean_remainder_bound (n := 1) hs
    have hD : derivWithin (F i) (Set.Icc 0 1) 0 = a i :=
      (hder i).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 (by simp))
    refine ⟨max 0 L, le_max_left _ _, fun z hz => ?_⟩
    have hp : taylorWithinEval (F i) 1 (Set.Icc 0 1) 0 z = a i * z := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval,
        hzero i, iteratedDerivWithin_one, hD]
      simp [smul_eq_mul, mul_comm]
    have h := hL z hz
    rw [hp, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  choose L hL using hTaylor
  let C := ∑ i, L i
  refine ⟨C, Finset.sum_nonneg fun i _ => (hL i).1, fun i x hx => ?_⟩
  let z := Real.exp x
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr hx
  have hLi : L i ≤ C :=
    Finset.single_le_sum (fun j _ => (hL j).1) (Finset.mem_univ i)
  change |F i z / z - a i| ≤ C * z
  have hratio : F i z / z - a i = (F i z - a i * z) / z := by
    field_simp [hz.ne']
  rw [hratio, abs_div, abs_of_pos hz]
  apply (div_le_iff₀ hz).mpr
  calc
    _ ≤ L i * z ^ 2 := (hL i).2 z ⟨hz.le, hz1⟩
    _ ≤ C * z ^ 2 := mul_le_mul_of_nonneg_right hLi (sq_nonneg _)
    _ = C * z * z := by ring

/-- A Poissonized coordinate with the prescribed initial derivative has
an exponentially decaying left renewal residual after centering. -/
theorem normalized_dst_residual_left_bound {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hzero : ∀ i, F i 0 = 0)
    (hder : ∀ i, HasDerivAt (F i) (a i) 0) :
    let g := fun i x => F i (Real.exp x) / Real.exp x - a i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ≤ 0 →
      |g i x - renewalOp M g i x| ≤ C * Real.exp x := by
  intro g
  obtain ⟨C, hC, hg⟩ := normalized_dst_left_bound F a hF hzero hder
  refine ⟨2 * C, by positivity, fun i x hx => ?_⟩
  have hK : |renewalOp M g i x| ≤ C * Real.exp x := by
    unfold renewalOp
    calc
      _ ≤ ∑ j, |M.P i j * g j (x - M.cost i j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, M.P i j * (C * Real.exp x) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (M.pos i j).le]
        apply mul_le_mul_of_nonneg_left _ (M.pos i j).le
        have hy : x - M.cost i j ≤ x := sub_le_self _ (M.cost_pos i j).le
        exact (hg j _ (hy.trans hx)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hC)
      _ = _ := by rw [← Finset.sum_mul, M.row_sum, one_mul]
  calc
    _ ≤ |g i x| + |renewalOp M g i x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (g i x) 0 (renewalOp M g i x)
    _ ≤ C * Real.exp x + C * Real.exp x := add_le_add (hg i x hx) hK
    _ = _ := by ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
