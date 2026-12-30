import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.StepKernel

/-!
# Lemma 3 (`lem:step`), Part 2 — General Continuous Nonincreasing Kernel

Extends `trunc_meanFunctional_le_of_deriv` from `C¹` kernels to arbitrary continuous, nonnegative,
nonincreasing functions `r` on `[0, 1]` vanishing on `[2/3, 1]` (symmetric on `[0, 2]`, i.e.,
`r (2 - w) = r w`), using uniform Riemann/step-kernel approximation and summation by parts.
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators

/-- Step-kernel approximation of a continuous nonincreasing kernel `r` on `[0, 2/3]` with `r(2/3) = 0`:
`stepApprox r n w = ∑ k ∈ range n, (r (k * h) - r ((k + 1) * h)) * stepKernel ((k + 1) * h) w`,
where `h = (2 / 3) / n`. -/
private noncomputable def stepApprox (r : ℝ → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  let h : ℝ := (2 / 3 : ℝ) / (n : ℝ)
  ∑ k ∈ Finset.range n, (r (k * h) - r ((k + 1 : ℕ) * h)) * stepKernel ((k + 1 : ℕ) * h) w

private lemma triangleIntegral_stepKernel_linear_comb (c t : ℕ → ℝ) (n : ℕ) (s : ℝ)
    (ht0 : ∀ k ∈ Finset.range n, 0 < t k) (ht1 : ∀ k ∈ Finset.range n, t k ≤ 2 / 3) :
    triangleIntegral (fun w => ∑ k ∈ Finset.range n, c k * stepKernel (t k) w) s =
      ∑ k ∈ Finset.range n, c k * triangleIntegral (stepKernel (t k)) s := by
  unfold triangleIntegral
  have hmul : (fun w => (s - w) * ∑ k ∈ Finset.range n, c k * stepKernel (t k) w) =
      fun w => ∑ k ∈ Finset.range n, c k * ((s - w) * stepKernel (t k) w) := by
    ext w; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hmul]
  have hint : ∀ k ∈ Finset.range n,
      IntervalIntegrable (fun w => c k * ((s - w) * stepKernel (t k) w)) volume 0 s := by
    intro k _
    have hmeas : Measurable (stepKernel (t k)) := by
      unfold stepKernel
      exact Measurable.ite (measurableSet_Iic.union measurableSet_Ici) measurable_const measurable_const
    have hbdd : ∀ w, ‖(s - w) * stepKernel (t k) w‖ ≤ |s - w| := by
      intro w
      rw [Real.norm_eq_abs, abs_mul]
      unfold stepKernel
      split_ifs <;> simp
    have hint0 : IntervalIntegrable (fun w => (s - w) * stepKernel (t k) w) volume 0 s := by
      have hdom : IntervalIntegrable (fun w => |s - w|) volume 0 s :=
        ((continuous_const.sub continuous_id).abs).intervalIntegrable 0 s
      exact hdom.mono_fun' (((continuous_const.sub continuous_id).aestronglyMeasurable).mul
        hmeas.aestronglyMeasurable) (Eventually.of_forall hbdd)
    exact hint0.const_mul (c k)
  have hsum_int : ∀ (s_set : Finset ℕ),
      (∀ k ∈ s_set, IntervalIntegrable (fun w => c k * ((s - w) * stepKernel (t k) w)) volume 0 s) →
      ∫ w in (0 : ℝ)..s, ∑ k ∈ s_set, c k * ((s - w) * stepKernel (t k) w) =
        ∑ k ∈ s_set, ∫ w in (0 : ℝ)..s, c k * ((s - w) * stepKernel (t k) w) := by
    intro s_set
    classical
    induction s_set using Finset.induction_on with
    | empty => intro _; simp
    | @insert a u hau ih =>
      intro hu
      have h1 := hu a (Finset.mem_insert_self a u)
      have h2 : IntervalIntegrable (fun w => ∑ k ∈ u, c k * ((s - w) * stepKernel (t k) w)) volume 0 s := by
        have hind : ∀ (v : Finset ℕ), (∀ k ∈ v, IntervalIntegrable (fun w => c k * ((s - w) * stepKernel (t k) w)) volume 0 s) →
            IntervalIntegrable (fun w => ∑ k ∈ v, c k * ((s - w) * stepKernel (t k) w)) volume 0 s := by
          intro v
          induction v using Finset.induction_on with
          | empty => intro _; simp
          | @insert b w hbw ihw =>
            intro hbw_int
            have hb := hbw_int b (Finset.mem_insert_self b w)
            have hw := ihw fun k hk => hbw_int k (Finset.mem_insert_of_mem hk)
            have heq : (fun x => ∑ k ∈ insert b w, c k * ((s - x) * stepKernel (t k) x)) =
                fun x => c b * ((s - x) * stepKernel (t b) x) + ∑ k ∈ w, c k * ((s - x) * stepKernel (t k) x) := by
              ext x; exact Finset.sum_insert hbw
            rw [heq]; exact hb.add hw
        exact hind u fun k hk => hu k (Finset.mem_insert_of_mem hk)
      have heq : (fun x => ∑ k ∈ insert a u, c k * ((s - x) * stepKernel (t k) x)) =
          fun x => c a * ((s - x) * stepKernel (t a) x) + ∑ k ∈ u, c k * ((s - x) * stepKernel (t k) x) := by
        ext x; exact Finset.sum_insert hau
      rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hau,
        ih fun k hk => hu k (Finset.mem_insert_of_mem hk)]
  rw [hsum_int _ hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]

private lemma meanFunctional_stepApprox_le {r : ℝ → ℝ}
    (hr_anti : AntitoneOn r (Icc (0 : ℝ) (2 / 3)))
    {n : ℕ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    let h : ℝ := (2 / 3 : ℝ) / (n : ℝ)
    meanFunctional (stepApprox r n) m ≤
      ((3 / 2 : ℝ) * ∑ k ∈ Finset.range n,
        (r (k * h) - r ((k + 1 : ℕ) * h)) * (((k + 1 : ℕ) * h) ^ 2)) * normSq (centered m) := by
  intro h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have ht0 : ∀ k ∈ Finset.range n, 0 < ((k + 1 : ℕ) : ℝ) * h := fun k _ => by positivity
  have ht1 : ∀ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * h ≤ 2 / 3 := by
    intro k hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
    dsimp only [h]
    calc ((k + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) / (n : ℝ))
        ≤ (n : ℝ) * ((2 / 3 : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = 2 / 3 := mul_div_cancel₀ _ hn_pos.ne'
  have hmean_eq : meanFunctional (stepApprox r n) m =
      ∑ k ∈ Finset.range n, (r (k * h) - r ((k + 1 : ℕ) * h)) *
        meanFunctional (stepKernel (((k + 1 : ℕ) : ℝ) * h)) m := by
    unfold meanFunctional stepApprox
    simp only [Fin.sum_univ_three]
    rw [triangleIntegral_stepKernel_linear_comb _ _ n _ ht0 ht1,
      triangleIntegral_stepKernel_linear_comb _ _ n _ ht0 ht1,
      triangleIntegral_stepKernel_linear_comb _ _ n _ ht0 ht1,
      triangleIntegral_stepKernel_linear_comb _ _ n _ ht0 ht1]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hmean_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
    apply mul_le_mul_of_nonneg_right _ hh_pos.le
    exact_mod_cast Nat.le_succ k
  have hk0 : 0 ≤ (k : ℝ) * h := by positivity
  have hc_nn : 0 ≤ r (k * h) - r ((k + 1 : ℕ) * h) := by
    have h1 := hr_anti ⟨hk0, hk_le.trans (ht1 k hk)⟩ ⟨(ht0 k hk).le, ht1 k hk⟩ hk_le
    linarith
  have hstep := stepKernel_meanFunctional_le (ht0 k hk) (ht1 k hk) hm
  have := mul_le_mul_of_nonneg_left hstep hc_nn
  linarith

/-- Summation by parts for the step-kernel quadratic coefficient:
`∑_{k < n} (r(k h) - r((k+1) h)) ((k+1) h)² = ∑_{k < n} r(k h) ((k+1)² - k²) h²` when `r(n h) = 0`. -/
private lemma sum_by_parts_sq (r : ℝ → ℝ) (n : ℕ) (h : ℝ) (hr_end : r (n * h) = 0) :
    ∑ k ∈ Finset.range n, (r (k * h) - r ((k + 1 : ℕ) * h)) * (((k + 1 : ℕ) * h) ^ 2) =
      ∑ k ∈ Finset.range n, r (k * h) * (2 * (k * h) * h + h ^ 2) := by
  have hsplit : ∀ k : ℕ,
      (r (k * h) - r ((k + 1 : ℕ) * h)) * (((k + 1 : ℕ) * h) ^ 2) =
        r (k * h) * (2 * (k * h) * h + h ^ 2) +
        (r (k * h) * (k * h) ^ 2 - r ((k + 1 : ℕ) * h) * ((k + 1 : ℕ) * h) ^ 2) := by
    intro k; push_cast; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have htele : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (r (k * h) * (k * h) ^ 2 - r ((k + 1 : ℕ) * h) * ((k + 1 : ℕ) * h) ^ 2) =
        -(r (m * h) * (m * h) ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [htele n, hr_end]; ring

/-- Pointwise evaluation of `stepApprox r n w` on `[0, 2/3]`: for `j < n` and `w ∈ (j h, (j+1) h]`,
`stepApprox r n w = r (j h)` (and at `w = 0`, `stepApprox r n 0 = r 0`). -/
private lemma stepApprox_eq_of_mem_Ioc {r : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (hr23 : r (2 / 3) = 0)
    {j : ℕ} (hj : j < n) {w : ℝ}
    (hw1 : (j : ℝ) * ((2 / 3 : ℝ) / (n : ℝ)) < w)
    (hw2 : w ≤ ((j + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) / (n : ℝ))) :
    stepApprox r n w = r ((j : ℝ) * ((2 / 3 : ℝ) / (n : ℝ))) := by
  set h : ℝ := (2 / 3 : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hnh : (n : ℝ) * h = 2 / 3 := mul_div_cancel₀ _ hn_pos.ne'
  have hw_le23 : w ≤ 2 / 3 := by
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
    calc w ≤ ((j + 1 : ℕ) : ℝ) * h := hw2
      _ ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hj1 hh_pos.le
      _ = 2 / 3 := hnh
  unfold stepApprox
  have hterm : ∀ k ∈ Finset.range n,
      (r (k * h) - r ((k + 1 : ℕ) * h)) * stepKernel ((k + 1 : ℕ) * h) w =
        if j ≤ k then r (k * h) - r ((k + 1 : ℕ) * h) else 0 := by
    intro k hk
    have hk_le23 : ((k + 1 : ℕ) : ℝ) * h ≤ 2 / 3 := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
      calc ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hk1 hh_pos.le
        _ = 2 / 3 := hnh
    by_cases hjk : j ≤ k
    · rw [if_pos hjk]
      have hw_le_k : w ≤ ((k + 1 : ℕ) : ℝ) * h := by
        have : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hjk
        exact hw2.trans (mul_le_mul_of_nonneg_right this hh_pos.le)
      unfold stepKernel; rw [if_pos (Or.inl hw_le_k), mul_one]
    · rw [if_neg hjk]
      have hkj : k + 1 ≤ j := by omega
      have hk_lt_w : ((k + 1 : ℕ) : ℝ) * h < w := by
        have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
        exact (mul_le_mul_of_nonneg_right this hh_pos.le).trans_lt hw1
      have hnot : ¬ (w ≤ ((k + 1 : ℕ) : ℝ) * h ∨ 2 - ((k + 1 : ℕ) : ℝ) * h ≤ w) := by
        push Not; exact ⟨hk_lt_w, by linarith⟩
      unfold stepKernel; rw [if_neg hnot, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  -- Evaluate `∑_{k ∈ range n} (if j ≤ k then f k - f (k+1) else 0) = f j - f n`:
  have hsum_ite : ∀ (m : ℕ), j ≤ m →
      ∑ k ∈ Finset.range m, (if j ≤ k then r (k * h) - r ((k + 1 : ℕ) * h) else 0) =
        r (j * h) - r (m * h) := by
    intro m
    induction m with
    | zero => intro h0; have : j = 0 := Nat.eq_zero_of_le_zero h0; subst this; simp
    | succ m ih =>
      intro hjm
      rw [Finset.sum_range_succ]
      rcases eq_or_lt_of_le hjm with heq | hlt
      · subst heq
        have hzero : ∑ k ∈ Finset.range m,
            (if m + 1 ≤ k then r (k * h) - r ((k + 1 : ℕ) * h) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hk' : ¬ (m + 1 ≤ k) := by have := Finset.mem_range.mp hk; omega
          rw [if_neg hk']
        rw [hzero, zero_add, if_neg (Nat.not_succ_le_self m), sub_self]
      · have hjm' : j ≤ m := Nat.le_of_lt_succ hlt
        rw [ih hjm', if_pos hjm']; ring
  rw [hsum_ite n hj.le, hnh, hr23, sub_zero]

/-- **Lemma 3 (`lem:step`), Part 2 — General Continuous Nonincreasing Kernel:**
for every continuous, nonnegative, nonincreasing function `r` on `[0, 1]` vanishing on `[2/3, 1]`
and extended symmetrically to `[0, 2]` (`r (2 - w) = r w`),
`meanFunctional r m ≤ (3 * ∫ w in (0 : ℝ)..(2/3), w * r w) * normSq (centered m)` for all `m ∈ Δ_2`. -/
theorem trunc_meanFunctional_le {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Icc (0 : ℝ) (2 / 3)))
    (hr_anti : AntitoneOn r (Icc (0 : ℝ) (2 / 3)))
    (hr_sym : ∀ w ∈ Icc (0 : ℝ) 2, r (2 - w) = r w)
    (hr_zero : ∀ w ∈ Icc (2 / 3 : ℝ) (4 / 3), r w = 0)
    {m : Fin 3 → ℝ} (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    meanFunctional r m ≤ (3 * ∫ w in (0 : ℝ)..(2 / 3), w * r w) * normSq (centered m) := by
  have hr23 : r (2 / 3) = 0 := hr_zero (2 / 3) ⟨le_refl _, by norm_num⟩
  have hr_nn : ∀ w ∈ Icc (0 : ℝ) (2 / 3), 0 ≤ r w := fun w hw => by
    have := hr_anti hw ⟨by norm_num, le_refl _⟩ hw.2
    linarith
  have hr_cont2 : ContinuousOn r (Icc (0 : ℝ) 2) := by
    have hc1 : ContinuousOn r (Icc (0 : ℝ) (2 / 3)) := hr_cont
    have hc2 : ContinuousOn r (Icc (2 / 3 : ℝ) (4 / 3)) :=
      continuousOn_const.congr fun w hw => hr_zero w hw
    have hc3 : ContinuousOn r (Icc (4 / 3 : ℝ) 2) := by
      have hcomp : ContinuousOn (fun w => r (2 - w)) (Icc (4 / 3 : ℝ) 2) :=
        hr_cont.comp (continuous_const.sub continuous_id).continuousOn fun w hw =>
          ⟨by linarith [hw.2], by linarith [hw.1]⟩
      exact hcomp.congr fun w hw => (hr_sym w ⟨by linarith [hw.1], hw.2⟩).symm
    have hc12 : ContinuousOn r (Icc (0 : ℝ) (4 / 3)) := by
      have hu : Icc (0 : ℝ) (2 / 3) ∪ Icc (2 / 3 : ℝ) (4 / 3) = Icc (0 : ℝ) (4 / 3) :=
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      rw [← hu]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hu2 : Icc (0 : ℝ) (4 / 3) ∪ Icc (4 / 3 : ℝ) 2 = Icc (0 : ℝ) 2 :=
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [← hu2]
    exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
  -- Prove by `le_of_forall_pos_le_add`: for any `ε > 0`, pick `n` large enough by uniform continuity.
  apply le_of_forall_pos_le_add
  intro ε hε
  -- Uniform continuity of `r` and `w ↦ w * r w` on compact `[0, 2/3]`:
  have huc_r : UniformContinuousOn r (Icc (0 : ℝ) (2 / 3)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hr_cont
  have huc_wr : UniformContinuousOn (fun w => w * r w) (Icc (0 : ℝ) (2 / 3)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_id.mul hr_cont)
  set M_norm : ℝ := normSq (centered m)
  have hM_nn : 0 ≤ M_norm := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set η : ℝ := ε / (18 + 6 * M_norm + 3 * (r 0 + 1) * M_norm)
  have hη_pos : 0 < η := by
    have hr0 : 0 ≤ r 0 := hr_nn 0 ⟨le_refl _, by norm_num⟩
    have hden : 0 < 18 + 6 * M_norm + 3 * (r 0 + 1) * M_norm := by nlinarith
    exact div_pos hε hden
  rw [Metric.uniformContinuousOn_iff] at huc_r huc_wr
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := huc_r η hη_pos
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := huc_wr η hη_pos
  set δ : ℝ := min (min δ1 δ2) η
  have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos hδ2_pos) hη_pos
  obtain ⟨n, hn_gt⟩ := exists_nat_gt ((2 / 3 : ℝ) / δ)
  have hn : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    subst hn0; simp at hn_gt; linarith [div_pos (by norm_num : (0 : ℝ) < 2 / 3) hδ_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set h : ℝ := (2 / 3 : ℝ) / (n : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_lt : h < δ := by
    dsimp only [h]
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hδ_pos).mp hn_gt
    linarith
  have hh_lt_δ1 : h < δ1 := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_lt_δ2 : h < δ2 := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hh_lt_η : h < η := hh_lt.trans_le (min_le_right _ _)
  have hnh : (n : ℝ) * h = 2 / 3 := mul_div_cancel₀ _ hn_pos.ne'
  -- Step 1: Pointwise bound `|r w - stepApprox r n w| ≤ η` for a.e. `w ∈ (0, 2)`:
  have hae_close : ∀ᵐ w ∂volume, w ∈ Ioc (0 : ℝ) 2 → |r w - stepApprox r n w| ≤ η := by
    have hne : ∀ᵐ w ∂volume, w ≠ (4 / 3 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with w hne43 hw
    rcases le_or_gt w (2 / 3) with hw1 | hw1
    · -- `w ∈ (0, 2/3]`: find `j < n` with `j * h < w ≤ (j + 1) * h`
      set j := Nat.ceil (w / h) - 1
      have hw_div_pos : 0 < w / h := div_pos hw.1 hh_pos
      have hceil_pos : 1 ≤ Nat.ceil (w / h) := Nat.one_le_iff_ne_zero.mpr (by
        intro hc; have := Nat.ceil_eq_zero.mp hc; linarith)
      have hj_succ : j + 1 = Nat.ceil (w / h) := Nat.sub_add_cancel hceil_pos
      have hj_lt : j < n := by
        have hle_n : w / h ≤ (n : ℝ) := by
          rw [div_le_iff₀ hh_pos]; linarith
        have hceil_le : Nat.ceil (w / h) ≤ n := Nat.ceil_le.mpr hle_n
        omega
      have hw_le : w ≤ ((j + 1 : ℕ) : ℝ) * h := by
        rw [hj_succ]
        have := Nat.le_ceil (w / h)
        exact (div_le_iff₀ hh_pos).mp this
      have hw_gt : (j : ℝ) * h < w := by
        by_contra hle; push Not at hle
        have h1 : w / h ≤ (j : ℝ) := (div_le_iff₀ hh_pos).mpr hle
        have h2 : Nat.ceil (w / h) ≤ j := Nat.ceil_le.mpr h1
        omega
      rw [stepApprox_eq_of_mem_Ioc hn hr23 hj_lt hw_gt hw_le]
      have hdist : dist w ((j : ℝ) * h) < δ1 := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have hstep : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
        linarith
      have hmem1 : w ∈ Icc (0 : ℝ) (2 / 3) := ⟨hw.1.le, hw1⟩
      have hmem2 : (j : ℝ) * h ∈ Icc (0 : ℝ) (2 / 3) := ⟨by positivity, by linarith⟩
      exact le_of_lt (by simpa [Real.dist_eq] using hδ1 w hmem1 ((j : ℝ) * h) hmem2 hdist)
    · rcases le_or_gt w (4 / 3) with hw2 | hw2
      · -- `w ∈ (2/3, 4/3)` (since `w ≠ 4/3`): both `r w = 0` and `stepApprox r n w = 0`
        have hw_lt43 : w < 4 / 3 := lt_of_le_of_ne hw2 hne43
        rw [hr_zero w ⟨hw1.le, hw2⟩]
        have hsa0 : stepApprox r n w = 0 := by
          unfold stepApprox
          apply Finset.sum_eq_zero; intro k hk
          have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ 2 / 3 := by
            have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
            calc ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right this hh_pos.le
              _ = 2 / 3 := hnh
          have hnot : ¬ (w ≤ ((k + 1 : ℕ) : ℝ) * h ∨ 2 - ((k + 1 : ℕ) : ℝ) * h ≤ w) := by
            push Not; exact ⟨by linarith, by linarith⟩
          unfold stepKernel; rw [if_neg hnot, mul_zero]
        rw [hsa0, sub_zero, abs_zero]; exact hη_pos.le
      · -- `w ∈ (4/3, 2]`: by symmetry `w' = 2 - w ∈ [0, 2/3)`
        set w' := 2 - w
        have hsym_r : r w = r w' := (hr_sym w ⟨hw.1.le, hw.2⟩).symm
        have hsym_sa : stepApprox r n w = stepApprox r n w' := by
          unfold stepApprox
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; unfold stepKernel
          have hiff : (w ≤ ((k + 1 : ℕ) : ℝ) * h ∨ 2 - ((k + 1 : ℕ) : ℝ) * h ≤ w) ↔
              (w' ≤ ((k + 1 : ℕ) : ℝ) * h ∨ 2 - ((k + 1 : ℕ) : ℝ) * h ≤ w') := by
            dsimp only [w']; constructor <;> intro H <;> rcases H with H | H <;> [right; left; right; left] <;> linarith
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
        rw [hsym_r, hsym_sa]
        rcases eq_or_lt_of_le (show 0 ≤ w' by dsimp only [w']; linarith [hw.2]) with hw'0 | hw'0
        · -- `w' = 0`: `stepApprox r n 0 = r 0`
          rw [← hw'0]
          have hsa0 : stepApprox r n 0 = r 0 := by
            unfold stepApprox
            have h1 : ∀ k ∈ Finset.range n,
                (r (k * h) - r ((k + 1 : ℕ) * h)) * stepKernel ((k + 1 : ℕ) * h) 0 =
                  r (k * h) - r ((k + 1 : ℕ) * h) := fun k _ => by
              unfold stepKernel; rw [if_pos (Or.inl (by positivity)), mul_one]
            rw [Finset.sum_congr rfl h1]
            have htele := Finset.sum_range_sub' (fun k => r (k * h)) n
            rw [htele, hnh, hr23]; simp
          rw [hsa0, sub_self, abs_zero]; exact hη_pos.le
        · set j := Nat.ceil (w' / h) - 1
          have hceil_pos : 1 ≤ Nat.ceil (w' / h) := Nat.one_le_iff_ne_zero.mpr (by
            intro hc; have := Nat.ceil_eq_zero.mp hc; linarith [div_pos hw'0 hh_pos])
          have hj_succ : j + 1 = Nat.ceil (w' / h) := Nat.sub_add_cancel hceil_pos
          have hw'1 : w' < 2 / 3 := by dsimp only [w']; linarith
          have hj_lt : j < n := by
            have hle_n : w' / h ≤ (n : ℝ) := (div_le_iff₀ hh_pos).mpr (by linarith)
            have hceil_le : Nat.ceil (w' / h) ≤ n := Nat.ceil_le.mpr hle_n
            omega
          have hw'_le : w' ≤ ((j + 1 : ℕ) : ℝ) * h := by
            rw [hj_succ]; exact (div_le_iff₀ hh_pos).mp (Nat.le_ceil (w' / h))
          have hw'_gt : (j : ℝ) * h < w' := by
            by_contra hle; push Not at hle
            have h2 : Nat.ceil (w' / h) ≤ j := Nat.ceil_le.mpr ((div_le_iff₀ hh_pos).mpr hle)
            omega
          rw [stepApprox_eq_of_mem_Ioc hn hr23 hj_lt hw'_gt hw'_le]
          have hdist : dist w' ((j : ℝ) * h) < δ1 := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            have hstep : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
            linarith
          have hmem1 : w' ∈ Icc (0 : ℝ) (2 / 3) := ⟨hw'0.le, hw'1.le⟩
          have hmem2 : (j : ℝ) * h ∈ Icc (0 : ℝ) (2 / 3) := ⟨by positivity, by linarith⟩
          exact le_of_lt (by simpa [Real.dist_eq] using hδ1 w' hmem1 ((j : ℝ) * h) hmem2 hdist)
  -- Step 2: Therefore `|triangleIntegral r s - triangleIntegral (stepApprox r n) s| ≤ 4 * η` for `s ∈ [0, 2]`:
  have htri_diff : ∀ s ∈ Icc (0 : ℝ) 2,
      |triangleIntegral r s - triangleIntegral (stepApprox r n) s| ≤ 4 * η := by
    intro s hs
    unfold triangleIntegral
    have hint_r : IntervalIntegrable (fun w => (s - w) * r w) volume 0 s :=
      ((continuousOn_const.sub continuousOn_id).mul
        (hr_cont2.mono (Icc_subset_Icc (le_refl _) hs.2))).intervalIntegrable_of_Icc hs.1
    have hint_sa : IntervalIntegrable (fun w => (s - w) * stepApprox r n w) volume 0 s := by
      have hmeas : Measurable (stepApprox r n) := by
        unfold stepApprox
        refine Finset.measurable_sum _ fun k _ => Measurable.const_mul ?_ _
        unfold stepKernel
        exact Measurable.ite (measurableSet_Iic.union measurableSet_Ici) measurable_const measurable_const
      have hbdd : ∀ w, ‖(s - w) * stepApprox r n w‖ ≤
          |s - w| * ∑ k ∈ Finset.range n, |r (k * h) - r ((k + 1 : ℕ) * h)| := by
        intro w
        rw [Real.norm_eq_abs, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        unfold stepApprox
        calc |∑ k ∈ Finset.range n, (r (k * h) - r ((k + 1 : ℕ) * h)) * stepKernel ((k + 1 : ℕ) * h) w|
            ≤ ∑ k ∈ Finset.range n, |(r (k * h) - r ((k + 1 : ℕ) * h)) * stepKernel ((k + 1 : ℕ) * h) w| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range n, |r (k * h) - r ((k + 1 : ℕ) * h)| := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]; unfold stepKernel; split_ifs <;> simp
      exact (((continuous_const.sub continuous_id).abs).mul_const _).intervalIntegrable 0 s |>.mono_fun'
        (((continuous_const.sub continuous_id).aestronglyMeasurable).mul hmeas.aestronglyMeasurable)
        (Eventually.of_forall hbdd)
    rw [← intervalIntegral.integral_sub hint_r hint_sa]
    have hsub_eq : (fun w => (s - w) * r w - (s - w) * stepApprox r n w) =
        fun w => (s - w) * (r w - stepApprox r n w) := by ext w; ring
    rw [hsub_eq]
    have hbound : ∀ᵐ w ∂(volume.restrict (uIoc 0 s)), ‖(s - w) * (r w - stepApprox r n w)‖ ≤ 2 * η := by
      filter_upwards [ae_restrict_of_ae hae_close, ae_restrict_mem measurableSet_uIoc] with w hclose hw
      rw [uIoc_of_le hs.1] at hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hw.2])]
      have h1 : s - w ≤ 2 := by linarith [hs.2, hw.1]
      have h2 := hclose ⟨hw.1, hw.2.trans hs.2⟩
      exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le hbound
      (intervalIntegrable_const (c := 2 * η))
    have hsη : 0 ≤ s * (2 * η) := mul_nonneg hs.1 (by linarith)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      abs_of_nonneg hsη] at hnorm
    nlinarith [hs.2, hη_pos]
  -- Step 3: Hence `meanFunctional r m ≤ meanFunctional (stepApprox r n) m + 12 * η`:
  have hmean_diff : meanFunctional r m ≤ meanFunctional (stepApprox r n) m + 12 * η := by
    have hm0 : ∀ i, 0 ≤ m i := hm.1
    have hm1 : ∀ i, m i ≤ 1 := fun i =>
      (Finset.single_le_sum (fun j _ => hm0 j) (Finset.mem_univ i)).trans hm.2.le
    have h0 := htri_diff (2 * m 0) ⟨by linarith [hm0 0], by linarith [hm1 0]⟩
    have h1 := htri_diff (2 * m 1) ⟨by linarith [hm0 1], by linarith [hm1 1]⟩
    have h2 := htri_diff (2 * m 2) ⟨by linarith [hm0 2], by linarith [hm1 2]⟩
    have h23 := htri_diff (2 / 3) ⟨by norm_num, by norm_num⟩
    unfold meanFunctional
    simp only [Fin.sum_univ_three]
    linarith [le_abs_self (triangleIntegral r (2 * m 0) - triangleIntegral (stepApprox r n) (2 * m 0)),
      le_abs_self (triangleIntegral r (2 * m 1) - triangleIntegral (stepApprox r n) (2 * m 1)),
      le_abs_self (triangleIntegral r (2 * m 2) - triangleIntegral (stepApprox r n) (2 * m 2)),
      neg_le_abs (triangleIntegral r (2 / 3) - triangleIntegral (stepApprox r n) (2 / 3))]
  -- Step 4: Compare the Riemann sum on the RHS to `3 * ∫_0^{2/3} w * r w dw`:
  have hrhs_bound :
      (3 / 2 : ℝ) * ∑ k ∈ Finset.range n,
        (r (k * h) - r ((k + 1 : ℕ) * h)) * (((k + 1 : ℕ) * h) ^ 2) ≤
      3 * (∫ w in (0 : ℝ)..(2 / 3), w * r w) + (2 + (r 0 + 1)) * η := by
    rw [sum_by_parts_sq r n h (by rw [hnh, hr23])]
    have hsplit : (3 / 2 : ℝ) * ∑ k ∈ Finset.range n, r (k * h) * (2 * (k * h) * h + h ^ 2) =
        3 * (∑ k ∈ Finset.range n, ((k * h) * r (k * h)) * h) +
        (3 / 2 : ℝ) * h * (∑ k ∈ Finset.range n, r (k * h) * h) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    -- Bound the second term `(3/2) * h * ∑ r(k h) * h ≤ (r 0 + 1) * η`:
    have hterm2 : (3 / 2 : ℝ) * h * (∑ k ∈ Finset.range n, r (k * h) * h) ≤ (r 0 + 1) * η := by
      have hsum_le : ∑ k ∈ Finset.range n, r (k * h) * h ≤ (2 / 3 : ℝ) * r 0 := by
        calc ∑ k ∈ Finset.range n, r (k * h) * h
            ≤ ∑ _k ∈ Finset.range n, r 0 * h := by
              refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ hh_pos.le
              have hk_le : (k : ℝ) * h ≤ 2 / 3 := by
                have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
                calc (k : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right this hh_pos.le
                  _ = 2 / 3 := hnh
              exact hr_anti ⟨le_refl _, by norm_num⟩ ⟨by positivity, hk_le⟩ (by positivity)
          _ = (n : ℝ) * (r 0 * h) := by simp [Finset.sum_const]
          _ = (2 / 3 : ℝ) * r 0 := by rw [← hnh]; ring
      have hr0 : 0 ≤ r 0 := hr_nn 0 ⟨le_refl _, by norm_num⟩
      have h1 : (3 / 2 : ℝ) * h * (∑ k ∈ Finset.range n, r (k * h) * h) ≤ (3 / 2 : ℝ) * h * ((2 / 3 : ℝ) * r 0) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have h2 : (3 / 2 : ℝ) * h * ((2 / 3 : ℝ) * r 0) = h * r 0 := by ring
      nlinarith
    -- Bound the first term `∑ ((k h) r(k h)) h ≤ ∫_0^{2/3} w r(w) dw + (2/3) * η`:
    have hint_wr : ∀ k ∈ Finset.range n,
        IntervalIntegrable (fun w => w * r w) volume (k * h) (((k + 1 : ℕ) : ℝ) * h) := by
      intro k hk
      have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ 2 / 3 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
        calc ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right this hh_pos.le
          _ = 2 / 3 := hnh
      exact ((continuousOn_id.mul hr_cont).mono
        (Icc_subset_Icc (by positivity) hk1)).intervalIntegrable_of_Icc
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh_pos.le)
    have hsplit_int : ∫ w in (0 : ℝ)..(2 / 3), w * r w =
        ∑ k ∈ Finset.range n, ∫ w in (k * h)..(((k + 1 : ℕ) : ℝ) * h), w * r w := by
      have hsum_adj : ∀ m : ℕ, m ≤ n →
          ∫ w in (0 : ℝ)..((m : ℝ) * h), w * r w =
            ∑ k ∈ Finset.range m, ∫ w in (k * h)..(((k + 1 : ℕ) : ℝ) * h), w * r w := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hmn
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hmn)]
          have h1 : IntervalIntegrable (fun w => w * r w) volume 0 ((m : ℝ) * h) := by
            have hm_le : (m : ℝ) * h ≤ 2 / 3 := by
              have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hmn)
              calc (m : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right this hh_pos.le
                _ = 2 / 3 := hnh
            exact ((continuousOn_id.mul hr_cont).mono (Icc_subset_Icc (le_refl _) hm_le)).intervalIntegrable_of_Icc
              (by positivity)
          have h2 := hint_wr m (Finset.mem_range.mpr (Nat.lt_of_succ_le hmn))
          exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      rw [← hnh]; exact hsum_adj n (le_refl n)
    have hterm1 : ∑ k ∈ Finset.range n, ((k * h) * r (k * h)) * h ≤
        (∫ w in (0 : ℝ)..(2 / 3), w * r w) + (2 / 3 : ℝ) * η := by
      rw [hsplit_int]
      have hsub_le : ∑ k ∈ Finset.range n, ((k * h) * r (k * h)) * h -
          ∑ k ∈ Finset.range n, ∫ w in (k * h)..(((k + 1 : ℕ) : ℝ) * h), w * r w ≤
          (2 / 3 : ℝ) * η := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ k ∈ Finset.range n, (((k * h) * r (k * h)) * h -
              ∫ w in (k * h)..(((k + 1 : ℕ) : ℝ) * h), w * r w)
            ≤ ∑ _k ∈ Finset.range n, η * h := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ 2 / 3 := by
                have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
                calc ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right this hh_pos.le
                  _ = 2 / 3 := hnh
              have hle_kh : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh_pos.le
              have hconst : ((k * h) * r (k * h)) * h =
                  ∫ _w in (k * h)..(((k + 1 : ℕ) : ℝ) * h), ((k * h) * r (k * h)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                have : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
                rw [this, mul_comm]
              rw [hconst, ← intervalIntegral.integral_sub (intervalIntegrable_const) (hint_wr k hk)]
              have hconst2 : η * h = ∫ _w in (k * h)..(((k + 1 : ℕ) : ℝ) * h), η := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                have : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
                rw [this, mul_comm]
              rw [hconst2]
              apply intervalIntegral.integral_mono_on hle_kh
                ((intervalIntegrable_const).sub (hint_wr k hk)) intervalIntegrable_const
              intro w hw
              have hdist : dist ((k : ℝ) * h) w < δ2 := by
                rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hw.1])]
                have : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
                linarith [hw.2]
              have hclose := hδ2 ((k : ℝ) * h) ⟨by positivity, hle_kh.trans hk1⟩
                w ⟨by linarith [hw.1, show 0 ≤ (k : ℝ) * h by positivity], hw.2.trans hk1⟩ hdist
              rw [Real.dist_eq] at hclose
              linarith [le_abs_self ((k : ℝ) * h * r ((k : ℝ) * h) - w * r w)]
          _ = (n : ℝ) * (η * h) := by simp [Finset.sum_const]
          _ = (2 / 3 : ℝ) * η := by rw [← hnh]; ring
      linarith
    linarith
  -- Combine Steps 1-4:
  have hstep_bound := meanFunctional_stepApprox_le hr_anti hn hm
  have hmul_rhs := mul_le_mul_of_nonneg_right hrhs_bound hM_nn
  have hε_eq : 12 * η + (2 + (r 0 + 1)) * η * M_norm ≤ ε := by
    have hden_pos : 0 < 18 + 6 * M_norm + 3 * (r 0 + 1) * M_norm := by
      have hr0 : 0 ≤ r 0 := hr_nn 0 ⟨le_refl _, by norm_num⟩
      nlinarith
    have hη_mul : (18 + 6 * M_norm + 3 * (r 0 + 1) * M_norm) * η = ε :=
      mul_div_cancel₀ ε hden_pos.ne'
    have hr0 : 0 ≤ r 0 := hr_nn 0 ⟨le_refl _, by norm_num⟩
    nlinarith [mul_nonneg hM_nn hη_pos.le, mul_nonneg (mul_nonneg hr0 hM_nn) hη_pos.le]
  linarith

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
