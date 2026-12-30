import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurvature
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointFull

/-!
# The center violates binary KKT at large Poisson widths

Square-root affinity gives a uniform estimate in the dark current. At a large
fixed width the center divergence exceeds the common endpoint divergence of
any stationary binary prior.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

private lemma relativeTerm_ge_sqrt_dist {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x + y - 2 * Real.sqrt (x * y) ≤ relativeTerm x y := by
  have hsx := Real.sqrt_pos.2 hx
  have hsy := Real.sqrt_pos.2 hy
  have h := Real.log_le_sub_one_of_pos (div_pos hsy hsx)
  rw [Real.log_div hsy.ne' hsx.ne', Real.log_sqrt hy.le, Real.log_sqrt hx.le] at h
  have hmul := mul_le_mul_of_nonneg_left h hx.le
  have heq : x * (Real.sqrt y / Real.sqrt x - 1) = Real.sqrt (x * y) - x := by
    have hdiv : x / Real.sqrt x = Real.sqrt x :=
      (div_eq_iff hsx.ne').2 (by rw [← pow_two, Real.sq_sqrt hx.le])
    calc
      _ = x / Real.sqrt x * Real.sqrt y - x := by ring
      _ = _ := by rw [hdiv, Real.sqrt_mul hx.le]
  rw [heq] at hmul
  unfold relativeTerm
  linarith

private lemma poissonKL_twoPointQ_le_log_two_of_dominates {lo A p u : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1) (hu : 0 < u)
    (hdom : ∀ n, poissonPmf u n / 2 ≤ twoPointQ lo A p n) :
    poissonKL u (twoPointQ lo A p) ≤ Real.log 2 := by
  let q := twoPointLaw hlo hA hp₀.le hp₁.le
  let P := poissonLaw u hu.le
  have hq : q.pmf = twoPointQ lo A p := funext (twoPointLaw_pmf hlo hA hp₀.le hp₁.le)
  have hP : P.pmf = poissonPmf u := funext (fun n => (poissonPmf_eq_poissonTrans_zero u n).symm)
  obtain ⟨C, hC⟩ := twoPointQ_log_bound hlo hA hp₀ hp₁
  have hlog : Summable (fun n => P.pmf n * Real.log (q.pmf n)) := by
    rw [hq]
    exact poisson_crossEntropy_summable_of_log_bound hu.le hC
  have hsum : Summable (fun n => relativeTerm (poissonPmf u n) (twoPointQ lo A p n)) := by
    simpa only [hP, hq] using relativeTerm_summable P q hlog
  have hmajor := (((poissonPmf_hasSum_one hu.le).mul_right (Real.log 2)).sub
    (poissonPmf_hasSum_one hu.le)).add q.hasSum
  rw [hq] at hmajor
  unfold poissonKL countableRelativeEntropy
  calc
    _ ≤ ∑' n : ℕ, (poissonPmf u n * Real.log 2 - poissonPmf u n + twoPointQ lo A p n) := by
      refine Summable.tsum_le_tsum (fun n => ?_) hsum hmajor.summable
      have hn := poissonPmf_pos hu n
      have hqn : 0 < twoPointQ lo A p n := (div_pos hn (by norm_num : (0 : ℝ) < 2)).trans_le (hdom n)
      have hrat : poissonPmf u n / twoPointQ lo A p n ≤ 2 :=
        (div_le_iff₀ hqn).2 (by linarith [hdom n])
      have hlog := Real.log_le_log (div_pos hn hqn) hrat
      rw [Real.log_div hn.ne' hqn.ne'] at hlog
      unfold relativeTerm
      linarith [mul_le_mul_of_nonneg_left hlog hn.le]
    _ = _ := by rw [hmajor.tsum_eq]; ring

/-- For a centered width of at least six, the binary KKT test fails at the center. -/
theorem centered_poisson_binary_large_width_kkt_fail {a b p : ℝ}
    (ha : 6 ≤ a) (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1) :
    let A := 2 * b * a + a ^ 2
    let r := b + a / 2
    let Q := twoPointQ (b ^ 2) A p
    poissonKL ((b + a) ^ 2) Q = poissonKL (b ^ 2) Q →
      poissonKL (b ^ 2) Q < poissonKL (r ^ 2) Q := by
  intro A r Q hstat
  have ha' : 0 < a := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hr : 0 < r := by unfold r; positivity
  let lo := b ^ 2
  let hi := (b + a) ^ 2
  let mid := r ^ 2
  have hlo : 0 < lo := sq_pos_of_pos hb
  have hhi : 0 < hi := sq_pos_of_pos (add_pos hb ha')
  have hmid : 0 < mid := sq_pos_of_pos hr
  have hsum : lo + A = hi := by unfold lo A hi; ring
  have hQ (n : ℕ) : Q n = (1 - p) * poissonPmf lo n + p * poissonPmf hi n := by
    unfold Q twoPointQ
    rw [hsum]
  have hbnd : poissonKL lo Q ≤ Real.log 2 := by
    by_cases hp : p ≤ 1 / 2
    · refine poissonKL_twoPointQ_le_log_two_of_dominates hlo hA hp₀ hp₁ hlo fun n => ?_
      change poissonPmf lo n / 2 ≤ Q n
      rw [hQ]
      nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - p by linarith) (poissonPmf_nonneg hlo.le n),
        mul_nonneg hp₀.le (poissonPmf_nonneg hhi.le n)]
    · rw [← hstat]
      refine poissonKL_twoPointQ_le_log_two_of_dominates hlo hA hp₀ hp₁ hhi fun n => ?_
      change poissonPmf hi n / 2 ≤ Q n
      rw [hQ]
      nlinarith [mul_nonneg (show 0 ≤ p - 1 / 2 by linarith) (poissonPmf_nonneg hhi.le n),
        mul_nonneg (show 0 ≤ 1 - p by linarith) (poissonPmf_nonneg hlo.le n)]
  let q := twoPointLaw hlo hA hp₀.le hp₁.le
  let P := poissonLaw mid hmid.le
  have hqpmf : q.pmf = Q := funext (twoPointLaw_pmf hlo hA hp₀.le hp₁.le)
  have hPpmf : P.pmf = poissonPmf mid := funext (fun n => (poissonPmf_eq_poissonTrans_zero mid n).symm)
  obtain ⟨C, hC⟩ := twoPointQ_log_bound hlo hA hp₀ hp₁
  have hlog : Summable (fun n => P.pmf n * Real.log (q.pmf n)) := by
    rw [hqpmf]
    exact poisson_crossEntropy_summable_of_log_bound hmid.le hC
  have hsumR : Summable (fun n => relativeTerm (poissonPmf mid n) (Q n)) := by
    simpa only [hPpmf, hqpmf] using relativeTerm_summable P q hlog
  have hpoint (n : ℕ) :
      poissonPmf mid n + Q n -
        2 * (Real.sqrt (poissonPmf mid n * poissonPmf lo n) +
          Real.sqrt (poissonPmf mid n * poissonPmf hi n)) ≤ relativeTerm (poissonPmf mid n) (Q n) := by
    have hm := poissonPmf_pos hmid n
    have hl := poissonPmf_pos hlo n
    have hh := poissonPmf_pos hhi n
    have hQpos : 0 < Q n := by
      rw [hQ]
      exact add_pos (mul_pos (by linarith) hl) (mul_pos hp₀ hh)
    have hQle : Q n ≤ poissonPmf lo n + poissonPmf hi n := by
      rw [hQ]
      nlinarith [mul_nonneg hp₀.le hl.le, mul_nonneg (show 0 ≤ 1 - p by linarith) hh.le]
    have hroot : Real.sqrt (poissonPmf mid n * Q n) ≤
        Real.sqrt (poissonPmf mid n * poissonPmf lo n) +
          Real.sqrt (poissonPmf mid n * poissonPmf hi n) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (mul_nonneg hm.le hQpos.le), add_sq,
        Real.sq_sqrt (mul_nonneg hm.le hl.le), Real.sq_sqrt (mul_nonneg hm.le hh.le)]
      nlinarith [mul_le_mul_of_nonneg_left hQle hm.le,
        mul_nonneg (Real.sqrt_nonneg (poissonPmf mid n * poissonPmf lo n))
          (Real.sqrt_nonneg (poissonPmf mid n * poissonPmf hi n))]
    linarith [relativeTerm_ge_sqrt_dist hm hQpos]
  have hAL := poissonPmf_sqrt_affinity hmid.le hlo.le
  have hAH := poissonPmf_sqrt_affinity hmid.le hhi.le
  have hL : (Real.sqrt mid - Real.sqrt lo) ^ 2 = a ^ 2 / 4 := by
    unfold mid lo r
    rw [Real.sqrt_sq hr.le, Real.sqrt_sq hb.le]
    ring
  have hH : (Real.sqrt mid - Real.sqrt hi) ^ 2 = a ^ 2 / 4 := by
    unfold mid hi r
    rw [Real.sqrt_sq hr.le, Real.sqrt_sq (add_nonneg hb.le ha'.le)]
    ring
  rw [hL] at hAL
  rw [hH] at hAH
  have hmajor := ((poissonPmf_hasSum_one hmid.le).add q.hasSum).sub ((hAL.add hAH).mul_left 2)
  rw [hqpmf] at hmajor
  have hLOW : (1 + 1) - 2 * (Real.exp (-(a ^ 2 / 4) / 2) + Real.exp (-(a ^ 2 / 4) / 2)) ≤
      poissonKL mid Q := by
    rw [← hmajor.tsum_eq]
    exact Summable.tsum_le_tsum hpoint hmajor.summable hsumR
  have hExp : Real.exp (-(a ^ 2 / 4) / 2) < 1 / 4 := by
    rw [neg_div, Real.exp_neg, inv_eq_one_div]
    apply (div_lt_div_iff_of_pos_left zero_lt_one (Real.exp_pos _) (by norm_num)).2
    have h := Real.add_one_le_exp ((a ^ 2 / 4) / 2)
    exact (show (4 : ℝ) < (a ^ 2 / 4) / 2 + 1 by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) ha 2]).trans_le h
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact hbnd.trans_lt (by linarith)

/-- The small-width part of the binary phase follows from the exact two-point theorem. -/
theorem centered_poisson_binary_small_width_optimal {a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 1 / 4 ≤ b) :
    let A := 2 * b * a + a ^ 2
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ dtpcCapNats (b ^ 2) A A = binaryMI (b ^ 2) A p := by
  intro A
  have hb' : 0 < b := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hpeak : A ≤ 2 * Real.sqrt (b ^ 2) := by
    rw [Real.sqrt_sq hb'.le]
    have ha₂ := pow_le_pow_left₀ ha.le ha' 2
    have hmul := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2 * b by positivity)
    unfold A
    linarith
  have hγ := twoPointGamma_nonneg_of_le_two_sqrt (sq_pos_of_pos hb') hA hpeak
  obtain ⟨p, hp₀, hp₁, _, hopt, _, _⟩ :=
    proposition2_two_point_full (sq_pos_of_pos hb') hA hA le_rfl hγ
  exact ⟨p, hp₀, hp₁, hopt⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_large_width_kkt_fail,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_small_width_optimal] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
