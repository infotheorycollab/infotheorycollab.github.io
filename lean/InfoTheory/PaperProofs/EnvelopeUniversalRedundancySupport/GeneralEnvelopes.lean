import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.RareLetters
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.RegretLower
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two main estimates for a general summable envelope: the Shtarkov regret is a
one-dimensional minimum and the redundancy is a sum over letters, both up to `O(log n)`. -/

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The merged envelope as a family of nonnegative reals. -/
noncomputable def mergedReal (f : ℕ → ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  if j = 0 then ∑ i ∈ Finset.range (m + 1), f i else f (j + m)

theorem mergedReal_coe (f : ℕ → ℝ≥0) (m : ℕ) :
    (fun j => (mergedReal f m j : ℝ≥0∞)) = mergedEnvelope (fun j => (f j : ℝ≥0∞)) m := by
  funext j
  unfold mergedReal mergedEnvelope
  split_ifs
  · rw [ENNReal.ofNNReal_finsetSum]
  · rfl

theorem mergedReal_succ (f : ℕ → ℝ≥0) (m j : ℕ) : mergedReal f m (j + 1) = f (j + (m + 1)) := by
  unfold mergedReal
  rw [if_neg (by omega)]
  congr 1
  omega

/-- Finitely many letters carry the mass, and the rest is small. -/
theorem exists_merge (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ)) (h1 : 1 < ∑' j, (f j : ℝ)) :
    ∃ m, 1 ≤ ∑ i ∈ Finset.range (m + 1), (f i : ℝ) ∧ ∑' j, (f (j + (m + 1)) : ℝ) ≤ 1 / 8 := by
  have t1 := hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have t2 := (tendsto_sum_nat_add fun j => (f j : ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨m, hm1, hm2⟩ := ((t1.eventually (lt_mem_nhds h1)).and
    (t2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))).exists
  exact ⟨m, hm1.le, hm2.le⟩

/-- The potential whose minimum over the intensity gives the regret. -/
noncomputable def regretPotential (f : ℕ → ℝ≥0) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' j, scalarRegret (t * f j) + (t - n + n * Real.log (n / t))

theorem summable_scalarRegret (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun j => scalarRegret (t * f j) :=
  Summable.of_nonneg_of_le (fun _ => scalarRegret_nonneg _)
    (fun j => scalarRegret_le_self (mul_nonneg ht (NNReal.coe_nonneg _))) (hf.mul_left t)

theorem tilt_nonneg {n t : ℝ} (hn : 0 < n) (ht : 0 < t) : 0 ≤ t - n + n * Real.log (n / t) := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hn ht)) hn.le
  have e : n * (1 - (n / t)⁻¹) = n - t := by field_simp
  linarith

theorem regretPotential_nonneg (f : ℕ → ℝ≥0) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 ≤ regretPotential f n t :=
  add_nonneg (tsum_nonneg fun _ => scalarRegret_nonneg _) (tilt_nonneg (by exact_mod_cast hn) ht)

/-- Two-sided Stirling estimate for the clock mass. -/
theorem log_clock_bounds {n : ℕ} (hn : 1 ≤ n) {t : ℝ≥0} (ht : 0 < t) :
    (t : ℝ) - n + n * Real.log (n / t) ≤ -Real.log ((poissonMeasure t).real {n}) ∧
      -Real.log ((poissonMeasure t).real {n}) ≤
        (t : ℝ) - n + n * Real.log (n / t) + (1 + Real.log n / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : (0 : ℝ) < t := ht
  have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have e : -Real.log ((poissonMeasure t).real {n}) =
      t - n * Real.log t + Real.log n.factorial := by
    rw [poissonMeasure_real_singleton, Real.log_div (by positivity) hf0.ne',
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
    ring
  rw [e, Real.log_div hn0.ne' ht0.ne']
  constructor
  · -- `n ^ n / n! ≤ e ^ n`
    have h := Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h2
    linarith
  · have h := Real.log_le_log hf0 (factorial_le_stirling hn)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_div hn0.ne' (by positivity), Real.log_exp,
      Real.log_sqrt hn0.le] at h
    linarith

theorem one_le_shtarkovSum {f : ℕ → ℝ≥0∞} {P : PMF ℕ} (hP : P ∈ envelopeClass f) (n : ℕ) :
    1 ≤ shtarkovSum f n := by
  rw [← (wordLaw n P).tsum_coe]
  exact tsum_le_tsum fun x => le_iSup (fun P : envelopeClass f => wordLaw n P.val x) ⟨P, hP⟩

theorem const_le_mul_log {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    C ≤ C / Real.log 2 * Real.log n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  calc C = C / Real.log 2 * Real.log 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem exists_member (f : ℕ → ℝ≥0) (m : ℕ)
    (h1 : 1 ≤ ∑ i ∈ Finset.range (m + 1), (f i : ℝ)) :
    ∃ P : PMF ℕ, P ∈ envelopeClass fun j => (f j : ℝ≥0∞) := by
  have h1' : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (m + 1), (f i : ℝ≥0∞) := by
    rw [← ENNReal.ofNNReal_finsetSum]
    have : (1 : ℝ≥0) ≤ ∑ i ∈ Finset.range (m + 1), f i := by
      rw [← NNReal.coe_le_coe]; push_cast; exact h1
    exact_mod_cast this
  obtain ⟨P, hP, -⟩ := mergedEnvelope_lift (fun j => (f j : ℝ≥0∞)) (fun _ => ENNReal.coe_ne_top) m h1'
    (PMF.pure 0) (fun j => by
      unfold mergedEnvelope
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using h1'
      · rw [PMF.pure_apply, if_neg (by omega)]; exact zero_le)
  exact ⟨P, hP⟩

/-- Tail sums with a large factor are at most one after finitely many letters. -/
theorem exists_tail_le (g : ℕ → ℝ) (n : ℝ) :
    ∃ L, n * ∑' j, g (j + L) ≤ 1 := by
  have h := (tendsto_sum_nat_add g).const_mul n
  rw [mul_zero] at h
  obtain ⟨L, hL⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨L, hL.le⟩

/-- Two-sided form of the regret theorem. -/
theorem regret_two_sided (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ))
    (h1 : 1 < ∑' j, (f j : ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∃ r : ℝ,
      shtarkovRegret (fun j => (f j : ℝ≥0∞)) n = (r : EReal) ∧
      (∀ t : ℝ, 0 < t → r ≤ regretPotential f n t + K * Real.log n) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ n ∧ regretPotential f n t - K * Real.log n ≤ r := by
  classical
  obtain ⟨m, hm1, hm2⟩ := exists_merge f hf h1
  obtain ⟨P₀, hP₀⟩ := exists_member f m hm1
  set F := ∑' j, (f j : ℝ) with hF
  have hF0 : 0 < F := zero_lt_one.trans h1
  have hlF : 0 ≤ Real.log (F + 2) := Real.log_nonneg (by linarith)
  set C : ℝ := 5 + (m + 1) * Real.log (F + 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C / Real.log 2 + (m + 1) + 1 / 2, by positivity, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hCn := const_le_mul_log hC0 hn
  have hmln : 0 ≤ ((m : ℝ) + 1) * Real.log n := by positivity
  have hKn : (C / Real.log 2 + (m + 1) + 1 / 2) * Real.log n =
      C / Real.log 2 * Real.log n + (m + 1) * Real.log n + 1 / 2 * Real.log n := by ring
  set S := shtarkovSum (fun j => (f j : ℝ≥0∞)) n with hS
  have hS1 : 1 ≤ S := one_le_shtarkovSum hP₀ n
  have hclock (t : ℝ≥0) (ht : 0 < t) : 0 < (poissonMeasure t).real {n} :=
    poissonMeasure_real_singleton_pos n ht
  have hprod (t : ℝ≥0) : ∏' j, (poissonShtarkovSum (t * f j)).toReal =
      Real.exp (∑' j, scalarRegret (t * f j)) := by
    have hs := summable_scalarRegret f hf (NNReal.coe_nonneg t)
    have e (j : ℕ) : scalarRegret (t * f j) = Real.log (poissonShtarkovSum (t * f j)).toReal := by
      unfold scalarRegret
      rw [← NNReal.coe_mul, Real.toNNReal_coe]
    simp_rw [e] at hs ⊢
    exact (Real.rexp_tsum_eq_tprod (fun j => shtarkov_toReal_pos _) hs).symm
  have hSt : S ≠ ∞ := by
    intro h
    have h2 := shtarkovSum_le_product f hf 1 n
    rw [← hS, h, ENNReal.mul_top] at h2
    · exact absurd h2 (by simp)
    · intro h0
      have := hclock 1 one_pos
      rw [measureReal_def, h0] at this
      simp at this
  have hSr : 0 < S.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hS1).ne' hSt
  refine ⟨Real.log S.toReal, ?_, fun t ht => ?_, ?_⟩
  · rw [shtarkovRegret, ← hS, ENNReal.log_pos_real (zero_lt_one.trans_le hS1).ne' hSt]
  · -- upper bound
    lift t to ℝ≥0 using ht.le
    have ht' : 0 < t := by exact_mod_cast ht
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (shtarkovSum_le_product f hf t n)
    rw [ENNReal.toReal_mul, hprod, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def] at h2
    have h3 := Real.log_le_log (mul_pos (hclock t ht') hSr) h2
    rw [Real.log_exp, Real.log_mul (hclock t ht').ne' hSr.ne'] at h3
    have h4 := (log_clock_bounds hn1 ht').2
    unfold regretPotential
    rw [hKn]
    have : (1 : ℝ) ≤ C := by rw [hC]; have : 0 ≤ ((m : ℝ) + 1) * Real.log (F + 2) := by positivity
                             linarith
    linarith
  · -- lower bound
    set g := mergedReal f m with hg
    have hgs (j : ℕ) : g (j + 1) = f (j + (m + 1)) := mergedReal_succ f m j
    have hg0 : 1 ≤ g 0 := by
      rw [← NNReal.coe_le_coe, hg, mergedReal, if_pos rfl]; push_cast; exact hm1
    have hsg : Summable fun j => (f (j + (m + 1)) : ℝ) := (summable_nat_add_iff (m + 1)).mpr hf
    obtain ⟨L, hL⟩ := exists_tail_le (fun j => (f (j + (m + 1)) : ℝ)) n
    have hLs : ∑ j ∈ Finset.range L, (g (j + 1) : ℝ) ≤ 1 / 8 := by
      simp_rw [hgs]
      exact (hsg.sum_le_tsum _ fun j _ => NNReal.coe_nonneg _).trans hm2
    obtain ⟨t, ht, htn, hle⟩ := product_le_shtarkovSum g hg0 L hLs n hn1
    have ht0 : (0 : ℝ) < t := ht
    have hSg : shtarkovSum (fun j => (g j : ℝ≥0∞)) n ≤ S := by
      rw [hg, mergedReal_coe]
      refine shtarkovSum_le_of_lift n (fun j => j - m) fun P' hP' =>
        mergedEnvelope_lift _ (fun _ => ENNReal.coe_ne_top) m ?_ P' hP'
      rw [← ENNReal.ofNNReal_finsetSum]
      have : (1 : ℝ≥0) ≤ ∑ i ∈ Finset.range (m + 1), f i := by
        rw [← NNReal.coe_le_coe]; push_cast; exact hm1
      exact_mod_cast this
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) hSt)
      (hle.trans (mul_le_mul_right hSg (poissonMeasure t {n})))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod, ← measureReal_def,
      ENNReal.toReal_ofReal (by positivity)] at h2
    have hprodpos : 0 < ∏ i : Fin L, (poissonShtarkovSum (t * g (i + 1))).toReal :=
      Finset.prod_pos fun i _ => shtarkov_toReal_pos _
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul hprodpos.ne' (by positivity), Real.log_mul (hclock t ht).ne' hSr.ne',
      Real.log_prod fun i _ => (shtarkov_toReal_pos _).ne',
      show Real.log (3 / 8 * (Real.exp (-3) / √(n : ℝ))) =
          Real.log (3 / 8 : ℝ) + (-3 - Real.log n / 2) by
        rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
          Real.log_sqrt hn0.le]] at h3
    have h38 : -1 ≤ Real.log (3 / 8 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (zero_le_one (α := ℝ))
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      linarith
    have h4 := (log_clock_bounds hn1 ht).1
    have hs := summable_scalarRegret f hf ht0.le
    have hsum1 : ∑ i : Fin L, Real.log (poissonShtarkovSum (t * g (i + 1))).toReal =
        ∑ j ∈ Finset.range L, scalarRegret (t * f (j + (m + 1))) := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgs, scalarRegret, ← NNReal.coe_mul, Real.toNNReal_coe]
    rw [hsum1] at h3
    have hs2 : Summable fun j => scalarRegret (t * f (j + (m + 1))) :=
      (summable_nat_add_iff (f := fun j => scalarRegret (t * f j)) (m + 1)).mpr hs
    have hs3 : Summable fun j => scalarRegret (t * f (j + L + (m + 1))) :=
      (summable_nat_add_iff (f := fun j => scalarRegret (t * f (j + (m + 1)))) L).mpr hs2
    have hsg3 : Summable fun j => (f (j + L + (m + 1)) : ℝ) :=
      (summable_nat_add_iff (f := fun j => (f (j + (m + 1)) : ℝ)) L).mpr hsg
    have d1 := hs.sum_add_tsum_nat_add (m + 1)
    have d2 := hs2.sum_add_tsum_nat_add L
    have b1 : ∑ j ∈ Finset.range (m + 1), scalarRegret (t * f j) ≤
        (m + 1) * (Real.log n + Real.log (F + 2)) := by
      calc _ ≤ ∑ j ∈ Finset.range (m + 1), (Real.log n + Real.log (F + 2)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hfF : (f j : ℝ) ≤ F := hf.le_tsum j fun _ _ => NNReal.coe_nonneg _
            have h5 : (t : ℝ) * f j ≤ n * F := mul_le_mul htn hfF (NNReal.coe_nonneg _) hn0.le
            refine (scalarRegret_le_log (by positivity)).trans ?_
            rw [← Real.log_mul hn0.ne' (by positivity)]
            apply Real.log_le_log (by positivity)
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            nlinarith
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have b2 : ∑' j, scalarRegret (t * f (j + L + (m + 1))) ≤ 1 := by
      refine le_trans (hs3.tsum_le_tsum (fun j => scalarRegret_le_self (by positivity))
        (hsg3.mul_left (t : ℝ))) ?_
      rw [tsum_mul_left]
      refine le_trans (mul_le_mul_of_nonneg_right htn (tsum_nonneg fun _ => NNReal.coe_nonneg _)) hL
    refine ⟨t, ht0, htn, ?_⟩
    unfold regretPotential
    rw [hKn]
    have hC' : C / Real.log 2 * Real.log n ≥ 5 + (m + 1) * Real.log (F + 2) := hCn
    nlinarith

/-- **Regret of a general envelope.** The Shtarkov regret equals, up to `O(log n)`, the minimum
over one intensity of the summed scalar regrets plus the cost of the tilt. -/
theorem regret_variational (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ))
    (h1 : 1 < ∑' j, (f j : ℝ)) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ r : ℝ,
      shtarkovRegret (fun j => (f j : ℝ≥0∞)) n = (r : EReal) ∧
      |r - ⨅ t : {t : ℝ // 0 < t}, regretPotential f n t| ≤ K * Real.log n := by
  obtain ⟨K, hK, h⟩ := regret_two_sided f hf h1
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨r, hr, hup, t, ht, -, hlo⟩ := h n hn
  refine ⟨r, hr, ?_⟩
  have hbdd : BddBelow (range fun t : {t : ℝ // 0 < t} => regretPotential f n t) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact regretPotential_nonneg f (by omega) t.property⟩
  have h2 : (⨅ t : {t : ℝ // 0 < t}, regretPotential f n t) ≤ regretPotential f n t :=
    ciInf_le hbdd ⟨t, ht⟩
  have hne : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
  have h3 : r - K * Real.log n ≤ ⨅ t : {t : ℝ // 0 < t}, regretPotential f n t :=
    le_ciInf fun t => by linarith [hup t.val t.property]
  rw [abs_le]
  constructor <;> linarith

theorem summable_scalarRedundancy (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ)) {t : ℝ}
    (ht : 0 ≤ t) : Summable fun j => scalarRedundancy (t * f j) :=
  Summable.of_nonneg_of_le (fun _ => scalarRedundancy_nonneg _)
    (fun _ => scalarRedundancy_le_scalarRegret _) (summable_scalarRegret f hf ht)

/-- **Redundancy of a general envelope.** The minimax redundancy equals, up to `O(log n)`,
the sum over the letters of the scalar Poisson redundancies. Only summability and total mass
above one are assumed. -/
theorem redundancy_sum (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ))
    (h1 : 1 < ∑' j, (f j : ℝ)) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      expectedRedundancy (fun j => (f j : ℝ≥0∞)) n ≠ ∞ ∧
      |(expectedRedundancy (fun j => (f j : ℝ≥0∞)) n).toReal -
        ∑' j, scalarRedundancy (n * f j)| ≤ K * Real.log n := by
  classical
  obtain ⟨m, hm1, hm2⟩ := exists_merge f hf h1
  set F := ∑' j, (f j : ℝ) with hF
  have hF0 : 0 < F := zero_lt_one.trans h1
  have hlF : 0 ≤ Real.log (F + 2) := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 4 + 11 * F + 2 * (F * Real.log (F + 2)) + (m + 1) * Real.log (F + 2) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C / Real.log 2 + (m + 1) + 24 * F + 1 / 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hCn := const_le_mul_log hC0 hn
  have hlog2 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log n := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  set R := expectedRedundancy (fun j => (f j : ℝ≥0∞)) n with hR
  have hsc := summable_scalarRedundancy f hf hn0.le
  set Sc := ∑' j, scalarRedundancy (n * f j) with hSc
  have hSc0 : 0 ≤ Sc := tsum_nonneg fun _ => scalarRedundancy_nonneg _
  have hKn : (C / Real.log 2 + (m + 1) + 24 * F + 1 / 2) * Real.log n =
      C / Real.log 2 * Real.log n + (m + 1) * Real.log n + 24 * F * Real.log n +
        1 / 2 * Real.log n := by ring
  have hmln : 0 ≤ ((m : ℝ) + 1) * Real.log n := by positivity
  have hFln : 0 ≤ 24 * F * Real.log n := by positivity
  -- the upper bound
  have hup : R ≤ ENNReal.ofReal (Sc + (C / Real.log 2 + (m + 1) + 24 * F + 1 / 2) * Real.log n) := by
    obtain ⟨L, hL⟩ := exists_tail_le (fun j => (f j : ℝ)) n
    have hfn : Summable fun j => (n : ℝ) * f j := hf.mul_left (n : ℝ)
    have hrT : Summable fun j => (tailRate f n L j : ℝ) :=
      Summable.of_nonneg_of_le (fun j => NNReal.coe_nonneg _) (fun j => by
        unfold tailRate
        split_ifs
        · simp; positivity
        · simp) hfn
    have hT : ∑' j, (tailRate f n L j : ℝ) ≤ 1 := by
      rw [← hrT.sum_add_tsum_nat_add L, Finset.sum_eq_zero fun j hj => by
        simp [tailRate, Finset.mem_range.mp hj], zero_add]
      refine le_trans (le_of_eq ?_) hL
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp [tailRate]
    have hfF (j : ℕ) : (f j : ℝ) ≤ F := hf.le_tsum j fun _ _ => NNReal.coe_nonneg _
    have hU0 : 0 ≤ upperFactor n F := by unfold upperFactor; positivity
    have hcode (j : ℕ) := exists_letter_code_uniform hn (NNReal.coe_nonneg (f j)) (hfF j)
      (δ := (1 / 2 : ℝ) ^ j) (by positivity)
    choose q hq hq0 hqkl using hcode
    refine (expectedRedundancy_le_of_codes f hf n L hn1 hT q hq hq0
      (fun j => scalarRedundancy (n * f j) + (1 / 2) ^ j + f j * upperFactor n F)
      (fun j => by
        have := scalarRedundancy_nonneg (n * f j)
        have : 0 ≤ (f j : ℝ) * upperFactor n F := mul_nonneg (NNReal.coe_nonneg _) hU0
        positivity) hqkl).trans (ENNReal.ofReal_le_ofReal ?_)
    have a1 : ∑ j ∈ Finset.range L, scalarRedundancy (n * f j) ≤ Sc :=
      hsc.sum_le_tsum _ fun _ _ => scalarRedundancy_nonneg _
    have a2 : ∑ j ∈ Finset.range L, ((1 : ℝ) / 2) ^ j ≤ 2 := by
      have := summable_geometric_two.sum_le_tsum (Finset.range L) fun _ _ => by positivity
      rwa [tsum_geometric_two] at this
    have a3 : ∑ j ∈ Finset.range L, (f j : ℝ) * upperFactor n F ≤ 11 * F + 4 * F * Real.log n +
        2 * (F * Real.log (F + 2)) + 10 * F * Real.log (n + 2) := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right
        (hf.sum_le_tsum (Finset.range L) fun _ _ => NNReal.coe_nonneg _) hU0).trans (le_of_eq ?_)
      unfold upperFactor
      ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hKn]
    have a4 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 10 * F by positivity)
    have a5 : 0 ≤ ((m : ℝ) + 1) * Real.log (F + 2) := by positivity
    linarith
  have hRt : R ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine ⟨hRt, ?_⟩
  have hup' : R.toReal ≤ Sc + (C / Real.log 2 + (m + 1) + 24 * F + 1 / 2) * Real.log n := by
    refine ENNReal.toReal_le_of_le_ofReal ?_ hup
    rw [hKn]
    positivity
  -- the lower bound
  have hlo : Sc ≤ R.toReal + (C / Real.log 2 + (m + 1) + 24 * F + 1 / 2) * Real.log n := by
    set g := mergedReal f m with hg
    have hgs (j : ℕ) : g (j + 1) = f (j + (m + 1)) := mergedReal_succ f m j
    have hsg : Summable fun j => (f (j + (m + 1)) : ℝ) := (summable_nat_add_iff (m + 1)).mpr hf
    have hm1' : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (m + 1), (f i : ℝ≥0∞) := by
      rw [← ENNReal.ofNNReal_finsetSum]
      have : (1 : ℝ≥0) ≤ ∑ i ∈ Finset.range (m + 1), f i := by
        rw [← NNReal.coe_le_coe]; push_cast; exact hm1
      exact_mod_cast this
    have hg0 : (1 : ℝ≥0∞) ≤ (g 0 : ℝ≥0∞) := by
      rw [hg, mergedReal, if_pos rfl, ENNReal.ofNNReal_finsetSum]; exact hm1'
    have hgt : ∑' j, (g (j + 1) : ℝ≥0∞) ≤ 1 := by
      simp_rw [hgs]
      have : ∑' j, (f (j + (m + 1)) : ℝ≥0∞) = ENNReal.ofReal (∑' j, (f (j + (m + 1)) : ℝ)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j => NNReal.coe_nonneg _) hsg]
        simp
      rw [this]
      exact ENNReal.ofReal_le_one.mpr (by linarith)
    have hRg : expectedRedundancy (fun j => (g j : ℝ≥0∞)) n ≤ R := by
      rw [hg, mergedReal_coe]
      exact expectedRedundancy_le_of_lift n (fun j => j - m) fun P' hP' =>
        mergedEnvelope_lift _ (fun _ => ENNReal.coe_ne_top) m hm1' P' hP'
    -- every finite partial sum
    set W : ℝ := 4 + 2 * Real.log n + 2 * Real.log (n + 2) with hW
    have hW0 : 0 ≤ W := by positivity
    have hpart (l : ℕ) : ∑ j ∈ Finset.range l, scalarRedundancy (n * f (j + (m + 1))) ≤
        R.toReal + ∑ j ∈ Finset.range l, (f (j + (m + 1)) : ℝ) * W := by
      have c1 := sum_binomialRedundancy_le (fun j => (g j : ℝ≥0∞)) hg0 hgt l n
      simp only [ENNReal.coe_toReal, hgs] at c1
      have hsmall (j : ℕ) : (f (j + (m + 1)) : ℝ) ≤ 1 / 2 := by
        have := hsg.le_tsum j fun _ _ => NNReal.coe_nonneg _
        linarith
      have hre (j : ℕ) : 0 ≤ (f (j + (m + 1)) : ℝ) * W := mul_nonneg (NNReal.coe_nonneg _) hW0
      have c2 (j : ℕ) : ENNReal.ofReal (scalarRedundancy (n * f (j + (m + 1)))) ≤
          binomialRedundancy n (f (j + (m + 1))) + ENNReal.ofReal ((f (j + (m + 1)) : ℝ) * W) :=
        scalarRedundancy_le_binomialRedundancy hn (NNReal.coe_nonneg _) (hsmall j)
      have c3 : ENNReal.ofReal (∑ j ∈ Finset.range l, scalarRedundancy (n * f (j + (m + 1)))) ≤
          R + ENNReal.ofReal (∑ j ∈ Finset.range l, (f (j + (m + 1)) : ℝ) * W) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => scalarRedundancy_nonneg _,
          ENNReal.ofReal_sum_of_nonneg fun j _ => hre j]
        calc _ ≤ ∑ j ∈ Finset.range l, (binomialRedundancy n (f (j + (m + 1))) +
              ENNReal.ofReal ((f (j + (m + 1)) : ℝ) * W)) := Finset.sum_le_sum fun j _ => c2 j
          _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr; exact c1.trans hRg
      have hsn : 0 ≤ ∑ j ∈ Finset.range l, (f (j + (m + 1)) : ℝ) * W :=
        Finset.sum_nonneg fun j _ => hre j
      rw [← ENNReal.ofReal_toReal hRt, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hsn] at c3
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp c3
    have herr (l : ℕ) : ∑ j ∈ Finset.range l, (f (j + (m + 1)) : ℝ) * W ≤ F * W := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hW0
      refine (hsg.sum_le_tsum _ fun _ _ => NNReal.coe_nonneg _).trans ?_
      have := hf.sum_add_tsum_nat_add (m + 1)
      have h0 : 0 ≤ ∑ j ∈ Finset.range (m + 1), (f j : ℝ) :=
        Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
      rw [← hF] at this
      linarith
    have hs2 : Summable fun j => scalarRedundancy (n * f (j + (m + 1))) :=
      (summable_nat_add_iff (f := fun j => scalarRedundancy (n * f j)) (m + 1)).mpr hsc
    have htail : ∑' j, scalarRedundancy (n * f (j + (m + 1))) ≤
        R.toReal + F * W :=
      hs2.tsum_le_of_sum_range_le fun l => (hpart l).trans (by linarith [herr l])
    have d1 := hsc.sum_add_tsum_nat_add (m + 1)
    have b1 : ∑ j ∈ Finset.range (m + 1), scalarRedundancy (n * f j) ≤
        (m + 1) * (Real.log n + Real.log (F + 2)) := by
      calc _ ≤ ∑ j ∈ Finset.range (m + 1), (Real.log n + Real.log (F + 2)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hfF : (f j : ℝ) ≤ F := hf.le_tsum j fun _ _ => NNReal.coe_nonneg _
            have h5 : (n : ℝ) * f j ≤ n * F := mul_le_mul_of_nonneg_left hfF hn0.le
            refine (scalarRedundancy_le_scalarRegret _).trans
              ((scalarRegret_le_log (by positivity)).trans ?_)
            rw [← Real.log_mul hn0.ne' (by positivity)]
            apply Real.log_le_log (by positivity)
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            nlinarith
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hKn]
    have a4 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * F by positivity)
    have a5 : 0 ≤ F * Real.log n := by positivity
    have a6 : 0 ≤ F * Real.log (F + 2) := by positivity
    have a7 : F * W = 4 * F + 2 * (F * Real.log n) + 2 * F * Real.log (n + 2) := by rw [hW]; ring
    rw [← hSc] at d1
    nlinarith
  rw [abs_le]
  constructor <;> linarith

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
