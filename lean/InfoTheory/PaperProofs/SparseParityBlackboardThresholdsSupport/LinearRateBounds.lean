import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.KrawtchoukSphere
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.GibbsSplitting
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.InteractiveBounds

/-! Theorem 4 (Linear-Rate Fourier Energy Characterization `F_b(n, k) / N = μ^{2k} exp(o(k))`)
and Corollary 2 (Linear-Rate Blackboard Threshold). -/

open Finset Real Filter Topology InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-- The polarization parameter `μ(δ) = 1 - 2 H₂⁻¹(1 - δ) ∈ (0, 1)` for `δ ∈ (0, 1)`. -/
def muOfDelta (δ : ℝ) : ℝ := 1 - 2 * invBinaryEntropy (1 - δ)

theorem muOfDelta_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    muOfDelta δ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1d : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hinv := Bridge.invBinaryEntropy_mem_Icc h1d.1.le h1d.2.le
  have hlt_half : invBinaryEntropy (1 - δ) < 1 / 2 := by
    have hstrict := Bridge.invBinaryEntropy_strictMonoOn ⟨h1d.1.le, h1d.2.le⟩ ⟨by norm_num, le_rfl⟩ h1d.2
    have h1 : invBinaryEntropy 1 = 1 / 2 := by
      have := Bridge.invBinaryEntropy_binaryEntropy (x := (1 / 2 : ℝ)) (by norm_num) le_rfl
      have hH : binaryEntropy (1 / 2) = 1 := by
        unfold binaryEntropy negPLogP log2
        norm_num
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]
        field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring
      rwa [hH] at this
    rwa [h1] at hstrict
  have hgt_zero : 0 < invBinaryEntropy (1 - δ) := by
    have hstrict := Bridge.invBinaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨h1d.1.le, h1d.2.le⟩ h1d.1
    have h0 : invBinaryEntropy 0 = 0 := by
      have := Bridge.invBinaryEntropy_binaryEntropy (x := (0 : ℝ)) le_rfl (by norm_num)
      have hH : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP log2; simp
      rwa [hH] at this
    rwa [h0] at hstrict
  unfold muOfDelta
  exact ⟨by linarith, by linarith⟩

theorem muOfDelta_sq_eq_gibbsFInv {δ : ℝ} :
    muOfDelta δ ^ 2 = gibbsFInv (δ * log 2) := by
  unfold muOfDelta gibbsFInv
  have hlog2 : log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mul_div_cancel_right₀ _ hlog2]

/-- Elementary Stirling-type lower bound on `ln C(n, k)` valid for all `1 ≤ k < n`:
`ln C(n, k) ≥ k ln(e n / k) + k ln(1 - k / n) - ln(k + 1) - 1`. -/
private theorem log_choose_lower {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (k : ℝ) * log (Real.exp 1 * n / k) + (k : ℝ) * log (1 - (k : ℝ) / n) -
      log ((k : ℝ) + 1) - 1 ≤ log (n.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hk1.trans hkn.le)
  have h1m_pos : 0 < 1 - (k : ℝ) / n := by
    rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hkn
  -- 1) C(n, k) * k! = ∏_{i=0}^{k-1} (n - i) ≥ (n - k)^k
  have hprod : ((n : ℝ) - k) ^ k ≤ (n.choose k : ℝ) * (k.factorial : ℝ) := by
    have hnat : n.choose k * k.factorial = n.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hcast : ((n.choose k * k.factorial : ℕ) : ℝ) = (n.descFactorial k : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul] at hcast
    rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hL : ((n : ℝ) - k) ^ k = ∏ _i ∈ range k, ((n : ℝ) - k) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hL]
    have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (mem_insert_self a s))
          (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
          ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))
    refine hprod_le (range k) (fun _ => (n : ℝ) - k) (fun i => ((n - i : ℕ) : ℝ))
      (fun _ _ => by linarith [show (k : ℝ) < n by exact_mod_cast hkn])
      (fun i hi => ?_)
    have hi_lt : i < k := mem_range.mp hi
    rw [Nat.cast_sub (hi_lt.le.trans hkn.le)]
    have : (i : ℝ) ≤ k := by exact_mod_cast hi_lt.le
    linarith
  -- 2) log(k!) ≤ (k + 1) log(k + 1) - k (by ∫_1^{k+1} log x dx)
  have hlog_fac : log (k.factorial : ℝ) ≤ ((k : ℝ) + 1) * log ((k : ℝ) + 1) - (k : ℝ) := by
    have hsum_log : ∀ r : ℕ, log (r.factorial : ℝ) = ∑ j ∈ Finset.Icc 1 r, log (j : ℝ) := by
      intro r
      induction r with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos m).ne'), ih]
    rw [hsum_log k]
    have hstep (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
        log (j : ℝ) ≤ ∫ x in (j : ℝ)..((j : ℝ) + 1), log x := by
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      have h1 : log (j : ℝ) = ∫ _x in (j : ℝ)..((j : ℝ) + 1), log (j : ℝ) := by
        rw [intervalIntegral.integral_const]; simp
      rw [h1]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log' ?_
      intro x hx
      exact Real.log_le_log hj_pos hx.1
    have hsum_int : ∀ m : ℕ, 1 ≤ m →
        ∑ j ∈ Finset.Icc 1 m, ∫ x in (j : ℝ)..((j : ℝ) + 1), log x =
          ∫ x in (1 : ℝ)..((m : ℝ) + 1), log x := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih hr1, add_comm, Nat.cast_add, Nat.cast_one,
            intervalIntegral.integral_add_adjacent_intervals
              intervalIntegral.intervalIntegrable_log' intervalIntegral.intervalIntegrable_log']
    calc
      ∑ j ∈ Finset.Icc 1 k, log (j : ℝ)
          ≤ ∑ j ∈ Finset.Icc 1 k, ∫ x in (j : ℝ)..((j : ℝ) + 1), log x :=
        sum_le_sum fun j hj => hstep j hj
      _ = ∫ x in (1 : ℝ)..((k : ℝ) + 1), log x := hsum_int k hk1
      _ = ((k : ℝ) + 1) * log ((k : ℝ) + 1) - (k : ℝ) := by
        rw [integral_log]; simp; ring
  -- Also k * log((k + 1) / k) ≤ k * (1 / k) = 1
  have hk_log_shift : (k : ℝ) * log (((k : ℝ) + 1) / k) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hk_pos)
    have h2 : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp [hk_pos.ne']; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hk_pos.le
    rwa [mul_one_div_cancel hk_pos.ne'] at h3
  have hlog_prod := Real.log_le_log
    (pow_pos (by linarith [show (k : ℝ) < n by exact_mod_cast hkn]) k) hprod
  rw [Real.log_pow, Real.log_mul (by exact_mod_cast (Nat.choose_pos hkn.le).ne')
    (by exact_mod_cast (Nat.factorial_pos k).ne')] at hlog_prod
  have hnmk : (n : ℝ) - k = (n : ℝ) * (1 - (k : ℝ) / n) := by field_simp [hn_pos.ne']
  rw [hnmk, Real.log_mul hn_pos.ne' h1m_pos.ne'] at hlog_prod
  have hlog_en : log (Real.exp 1 * n / k) = 1 + log (n : ℝ) - log (k : ℝ) := by
    rw [Real.log_div (by positivity) hk_pos.ne', Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne',
      Real.log_exp]
  rw [hlog_en]
  rw [Real.log_div (by positivity) hk_pos.ne'] at hk_log_shift
  linarith [hlog_prod, hlog_fac, hk_log_shift]

/-- Single-cell Gibbs-tilt upper bound for Theorem 4:
for any nonempty `A ⊆ (Fin n → Bool)` (`n ≥ 1`), `1 ≤ k ≤ n`, and `z ∈ (0, 1)`,
`∑_{|S|=k} (E_P[χ_S])² ≤ z^{-k} * exp(n * z * (gibbsFInv(min(ln 2, ln(1/p)/n + z)) + √(2z)))`. -/
theorem gibbs_cell_energy_upper {n k : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n → Bool)) (hA : A.Nonempty)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let p : ℝ := (A.card : ℝ) / (2 : ℝ) ^ n
    (∑ S ∈ secrets n k, (indicatorFourierCoeff A S / p) ^ 2) ≤
      z ^ (-(k : ℝ)) *
        Real.exp ((n : ℝ) * z *
          (gibbsFInv (min (log 2) (log (1 / p) / (n : ℝ) + z)) + Real.sqrt (2 * z))) := by
  classical
  intro p
  let P := unifSubset A hA
  let P2 := P.prod P
  have hAcard_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hp_pos : 0 < p := div_pos hAcard_pos (by positivity)
  -- Partition function Z = ∑_{x, x'} P(x) P(x') ∏_i (1 + z x_i x'_i)
  let weight (w : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
    ∏ i : Fin n, (1 + z * (sign (w.1 i) * sign (w.2 i)))
  have hweight_pos (w : (Fin n → Bool) × (Fin n → Bool)) : 0 < weight w := by
    apply prod_pos; intro i _
    cases w.1 i <;> cases w.2 i <;> simp [sign] <;> linarith
  let Z : ℝ := ∑ w : (Fin n → Bool) × (Fin n → Bool), P2.pmf w * weight w
  -- Fourier expansion of Z = ∑_S z^|S| (E_P[χ_S])^2
  have hZ_expand : Z = ∑ S : Finset (Fin n), z ^ S.card * (indicatorFourierCoeff A S / p) ^ 2 := by
    have hpt (w : (Fin n → Bool) × (Fin n → Bool)) :
        weight w = ∑ S : Finset (Fin n), z ^ S.card * (walsh S w.1 * walsh S w.2) := by
      unfold weight
      simp_rw [add_comm (1 : ℝ)]
      rw [Finset.prod_add]
      apply sum_congr rfl; intro S _
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, walsh]
    dsimp [Z]
    simp_rw [hpt, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro S _
    have hmean : ∑ x : Fin n → Bool, P.pmf x * walsh S x = indicatorFourierCoeff A S / p := by
      unfold P unifSubset indicatorFourierCoeff p
      simp_rw [ite_mul, zero_mul, ← sum_filter]
      have hfilt : univ.filter (fun x => x ∈ A) = A := by ext x; simp
      rw [hfilt, ← mul_sum]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hAcard_pos.ne', h2n]
    calc
      ∑ w : (Fin n → Bool) × (Fin n → Bool), P2.pmf w * (z ^ S.card * (walsh S w.1 * walsh S w.2))
          = z ^ S.card * ∑ w : (Fin n → Bool) × (Fin n → Bool),
              (P.pmf w.1 * walsh S w.1) * (P.pmf w.2 * walsh S w.2) := by
            rw [mul_sum]; apply sum_congr rfl; intro w _; dsimp [P2, ProbDist.prod]; ring
      _ = z ^ S.card * (∑ x : Fin n → Bool, P.pmf x * walsh S x) ^ 2 := by
            rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum, sq]
      _ = z ^ S.card * (indicatorFourierCoeff A S / p) ^ 2 := by rw [hmean]
  have hZ_ge1 : 1 ≤ Z := by
    rw [hZ_expand]
    have h0 : (indicatorFourierCoeff A ∅ / p) ^ 2 = 1 := by
      unfold indicatorFourierCoeff p
      simp only [walsh, prod_empty, sum_const, nsmul_eq_mul, mul_one]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h1 : 1 / (2 : ℝ) ^ n * (A.card : ℝ) / ((A.card : ℝ) / (2 : ℝ) ^ n) = 1 := by
        field_simp [hAcard_pos.ne', h2n]
      rw [h1, one_pow]
    have hterm := single_le_sum (s := (univ : Finset (Finset (Fin n))))
      (f := fun S => z ^ S.card * (indicatorFourierCoeff A S / p) ^ 2)
      (fun S _ => mul_nonneg (pow_nonneg hz0.le _) (sq_nonneg _)) (mem_univ ∅)
    simpa [h0] using hterm
  have hZ_pos : 0 < Z := by linarith
  have hZ_ge_k : z ^ k * ∑ S ∈ secrets n k, (indicatorFourierCoeff A S / p) ^ 2 ≤ Z := by
    rw [hZ_expand, mul_sum]
    calc
      ∑ S ∈ secrets n k, z ^ k * (indicatorFourierCoeff A S / p) ^ 2
          = ∑ S ∈ secrets n k, z ^ S.card * (indicatorFourierCoeff A S / p) ^ 2 :=
        sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
      _ ≤ ∑ S ∈ (univ : Finset (Finset (Fin n))), z ^ S.card * (indicatorFourierCoeff A S / p) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun S _ _ => mul_nonneg (pow_nonneg hz0.le _) (sq_nonneg _))
  -- Define Gibbs-tilted distribution V on (Fin n → Bool) × (Fin n → Bool)
  let V : ProbDist ((Fin n → Bool) × (Fin n → Bool)) :=
    { pmf := fun w => P2.pmf w * weight w / Z
      nonneg := fun w => div_nonneg (mul_nonneg (P2.nonneg w) (hweight_pos w).le) hZ_pos.le
      sum_one := by rw [← sum_div]; exact div_self hZ_pos.ne' }
  have hV_sym : ∀ x x', V.pmf (x, x') = V.pmf (x', x) := by
    intro x x'
    dsimp [V, P2, ProbDist.prod, weight]
    congr 1; rw [mul_comm (P.pmf x)]
    congr 1; apply prod_congr rfl; intro i _; ring
  have hV_ac : AbsCont V P2 := by
    intro w hw; dsimp [V]; rw [hw, zero_mul, zero_div]
  -- Master inequality: 0 ≤ D(V ‖ P²) = -log Z + ∑_i E_V[log(1 + z X_i X'_i)] ≤ -log Z + z ∑_i E_V[X_i X'_i]
  have hD_nn : 0 ≤ finiteDivergence V.pmf P2.pmf := by
    have hbits : finiteDivergence V.pmf P2.pmf = log 2 * klDivergence V P2 := by
      unfold finiteDivergence klDivergence; rw [mul_sum]; apply sum_congr rfl; intro w _
      by_cases h : V.pmf w = 0; · simp [h]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (V.nonneg w) (Ne.symm h)))]
        unfold log2; field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hbits]
    exact mul_nonneg (log_nonneg (by norm_num)) (Bridge.klDivergence_nonneg V P2 hV_ac)
  have hD_le : finiteDivergence V.pmf P2.pmf ≤
      -log Z + z * ∑ i : Fin n, ∑ w, V.pmf w * (sign (w.1 i) * sign (w.2 i)) := by
    unfold finiteDivergence
    have hpt (w : (Fin n → Bool) × (Fin n → Bool)) :
        V.pmf w * log (V.pmf w / P2.pmf w) ≤
          V.pmf w * (-log Z + z * ∑ i : Fin n, sign (w.1 i) * sign (w.2 i)) := by
      by_cases hw : P2.pmf w = 0
      · have hV0 : V.pmf w = 0 := hV_ac w hw
        simp [hV0]
      · have hdiv : V.pmf w / P2.pmf w = weight w / Z := by
          dsimp [V]; field_simp [hw, hZ_pos.ne']
        rw [hdiv, Real.log_div (hweight_pos w).ne' hZ_pos.ne']
        refine mul_le_mul_of_nonneg_left ?_ (V.nonneg w)
        have hlogw : log (weight w) ≤ z * ∑ i : Fin n, sign (w.1 i) * sign (w.2 i) := by
          unfold weight
          rw [Real.log_prod (fun i _ => by cases w.1 i <;> cases w.2 i <;> simp [sign] <;> linarith),
            mul_sum]
          refine sum_le_sum fun i _ => ?_
          have hp : 0 < 1 + z * (sign (w.1 i) * sign (w.2 i)) := by
            cases w.1 i <;> cases w.2 i <;> simp [sign] <;> linarith
          have := Real.log_le_sub_one_of_pos hp
          linarith
        linarith
    calc
      ∑ w, V.pmf w * log (V.pmf w / P2.pmf w)
          ≤ ∑ w, V.pmf w * (-log Z + z * ∑ i : Fin n, sign (w.1 i) * sign (w.2 i)) :=
        sum_le_sum fun w _ => hpt w
      _ = -log Z + z * ∑ i : Fin n, ∑ w, V.pmf w * (sign (w.1 i) * sign (w.2 i)) := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, V.sum_one, one_mul]
        congr 1
        simp_rw [mul_left_comm (V.pmf _) z, ← mul_sum, mul_sum]
        rw [sum_comm]
  have hlogZ_nn : 0 ≤ log Z := Real.log_nonneg hZ_ge1
  have hcorr_le_n : ∑ i : Fin n, ∑ w, V.pmf w * (sign (w.1 i) * sign (w.2 i)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ w, V.pmf w * 1 :=
        sum_le_sum fun i _ => sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (by cases w.1 i <;> cases w.2 i <;> norm_num [sign]) (V.nonneg w)
      _ = (n : ℝ) := by simp [V.sum_one]
  have hD_le_nz : finiteDivergence V.pmf P2.pmf ≤ (n : ℝ) * z := by
    nlinarith [hD_le, hlogZ_nn, hcorr_le_n, hz0]
  -- Apply Lemma 3(2) (gibbs_correlation_bound)
  have hcorr := gibbs_correlation_bound hn A hA V hV_sym hV_ac hz0 hD_le_nz
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogZ_le : log Z ≤ (n : ℝ) * z *
      (gibbsFInv (min (log 2) (log (1 / p) / (n : ℝ) + z)) + Real.sqrt (2 * z)) := by
    have h1 : log Z ≤ z * ∑ i : Fin n, ∑ w, V.pmf w * (sign (w.1 i) * sign (w.2 i)) := by linarith
    have h2 : ∑ i : Fin n, ∑ w, V.pmf w * (sign (w.1 i) * sign (w.2 i)) ≤
        (n : ℝ) * (gibbsFInv (min (log 2) (log (1 / p) / (n : ℝ) + z)) + Real.sqrt (2 * z)) := by
      have := mul_le_mul_of_nonneg_left hcorr hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
    nlinarith [h1, h2, hz0]
  have hZ_le_exp : Z ≤ Real.exp ((n : ℝ) * z *
      (gibbsFInv (min (log 2) (log (1 / p) / (n : ℝ) + z)) + Real.sqrt (2 * z))) :=
    (Real.log_le_iff_le_exp hZ_pos).mp hlogZ_le
  have hpow_k : z ^ (-(k : ℝ)) = (z ^ k)⁻¹ := by
    rw [Real.rpow_neg hz0.le, Real.rpow_natCast]
  rw [hpow_k, inv_mul_eq_div, le_div_iff₀ (pow_pos hz0 k), mul_comm]
  exact hZ_ge_k.trans hZ_le_exp

set_option maxHeartbeats 1600000 in
/-- Theorem 4 (Linear-Rate Fourier Energy Characterization):
Fix `δ ∈ (0, 1)` and `μ = 1 - 2 H₂⁻¹(1 - δ) ∈ (0, 1)`. Whenever `b(n)/n → δ`, `k(n) → ∞`,
and `k(n)/n → 0`, we have `(1 / k(n)) ln(F_{b(n)}(n, k(n)) / N) → 2 ln μ`. -/
theorem linear_rate_F_asymp {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (b k : ℕ → ℕ)
    (hvalid : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n ∧ 1 ≤ b n)
    (hb_rate : Tendsto (fun n => (b n : ℝ) / n) atTop (nhds δ))
    (hk_inf : Tendsto (fun n => (k n : ℝ)) atTop atTop)
    (hk_o : Tendsto (fun n => (k n : ℝ) / n) atTop (nhds 0)) :
    Tendsto (fun n => (1 / (k n : ℝ)) * log (F n (k n) (b n) / (n.choose (k n) : ℝ)))
      atTop (nhds (2 * log (muOfDelta δ))) := by
  let μ := muOfDelta δ
  have hμ := muOfDelta_mem_Ioo hδ0 hδ1
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- We prove both upper and lower bounds within ε for sufficiently large n!
  -- Part A: Lower bound via Krawtchouk sphere-code with d = n, ℓ = k n
  have hlb_ev : ∀ᶠ n in atTop,
      2 * log μ - ε < (1 / (k n : ℝ)) * log (F n (k n) (b n) / (n.choose (k n) : ℝ)) := by
    -- Choose ε₁ > 0 small enough so 2 log(μ - ε₁) + ... > 2 log μ - ε
    have hcont_t : ContinuousAt (fun x : ℝ => 1 - 2 * invBinaryEntropy (1 - x)) δ := by
      have h1 : ContinuousAt (fun x : ℝ => 1 - x) δ := continuous_const.sub continuous_id |>.continuousAt
      have hinv_c : ContinuousAt invBinaryEntropy (1 - δ) :=
        Bridge.invBinaryEntropy_continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      exact continuousAt_const.sub (continuousAt_const.mul (hinv_c.comp h1))
    -- Pick η₁ > 0 so that |x - δ| < η₁ implies 1 - 2 H₂⁻¹(1 - x) > μ * exp(-ε / 4)
    have hμ_tgt : μ * Real.exp (-ε / 4) < μ := by
      have : Real.exp (-ε / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith [hμ.1]
    have hδ_nhds : ∀ᶠ x in nhds δ, μ * Real.exp (-ε / 4) < 1 - 2 * invBinaryEntropy (1 - x) :=
      hcont_t.eventually (lt_mem_nhds hμ_tgt)
    obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ := Metric.eventually_nhds_iff.mp hδ_nhds
    have hlogn_n : Tendsto (fun n : ℕ => log ((n : ℝ) + 1) / ((n : ℝ) * log 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => log (x + 1) / x) atTop (nhds 0) := by
        have ha : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hb : Tendsto (fun x : ℝ => (x + 1) / x) atTop (nhds 1) := by
          have : (fun x : ℝ => (x + 1) / x) =ᶠ[atTop] (fun x => 1 + 1 / x) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
          rw [tendsto_congr' this]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
        have hc := (ha.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul hb
        rw [zero_mul] at hc
        refine hc.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp only [Function.comp_apply, id_eq]
        field_simp [hx.ne', (show x + 1 ≠ 0 by linarith)]
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).div_const (log 2)
      simpa [div_div] using h2
    have hμe_pos : 0 < μ * Real.exp (-ε / 4) := mul_pos hμ.1 (Real.exp_pos _)
    have h1m_pos : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := by
      have : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    have hb_inf : Tendsto (fun n => (b n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n => ((b n : ℝ) / n) * n) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop hδ0 hb_rate tendsto_natCast_atTop_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp [hn0]
    have h1me_pos : 0 < 1 - Real.exp (-ε / 4) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    filter_upwards [hvalid,
      eventually_ge_atTop 4,
      hb_inf.eventually (eventually_ge_atTop (2 : ℝ)),
      hb_rate.eventually (Metric.ball_mem_nhds δ (by positivity : 0 < min (η₁ / 2) (min (δ / 2) ((1 - δ) / 2)))),
      hlogn_n.eventually (gt_mem_nhds (by positivity : 0 < min (η₁ / 4) (δ / 4))),
      hk_o.eventually (gt_mem_nhds (by positivity : 0 < (μ * Real.exp (-ε / 4)) ^ 2 / 4 * (1 - Real.exp (-ε / 4)))),
      hk_inf.eventually (eventually_ge_atTop (max 2 (4 * (-log (1 - Real.exp (-(1 / 4 : ℝ)))) / ε + 1)))]
      with n hn hn4 hb2_real hbr hln hko hki
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk_pos : (0 : ℝ) < k n := by exact_mod_cast hn.1
    have hb2 : 2 ≤ b n := by exact_mod_cast hb2_real
    have hbn_lt_n : (b n : ℝ) < n := by
      have h1 := hbr
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : (b n : ℝ) / n < 1 := by
        linarith [min_le_right (η₁ / 2) (min (δ / 2) ((1 - δ) / 2)), min_le_right (δ / 2) ((1 - δ) / 2)]
      rwa [div_lt_one hn_pos] at h2
    -- Choose minimal t ∈ {0, ..., n/2} with C(n, t) / 2^n ≥ 2^{-b}
    have hex_t : ∃ t ≤ n / 2, (1 : ℝ) / (2 : ℝ) ^ b n ≤ (n.choose t : ℝ) / (2 : ℝ) ^ n := by
      refine ⟨n / 2, le_rfl, ?_⟩
      have hsum : (2 : ℕ) ^ n ≤ (n + 1) * n.choose (n / 2) := by
        rw [← Nat.sum_range_choose]
        calc
          ∑ j ∈ range (n + 1), n.choose j ≤ ∑ _j ∈ range (n + 1), n.choose (n / 2) :=
            sum_le_sum fun j _ => Nat.choose_le_middle j n
          _ = (n + 1) * n.choose (n / 2) := by simp
      have hsumR : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by exact_mod_cast hsum
      have hn1_le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ b n := by
        have h1 : log ((n : ℝ) + 1) / ((n : ℝ) * log 2) < δ / 4 := hln.trans_le (min_le_right _ _)
        have h2 : δ / 2 < (b n : ℝ) / n := by
          have := hbr; rw [Real.dist_eq, abs_lt] at this
          linarith [min_le_right (η₁ / 2) (min (δ / 2) ((1 - δ) / 2)), min_le_left (δ / 2) ((1 - δ) / 2)]
        have h3 : log ((n : ℝ) + 1) < (b n : ℝ) * log 2 := by
          rw [div_lt_iff₀ (mul_pos hn_pos hlog2)] at h1
          rw [lt_div_iff₀ hn_pos] at h2
          nlinarith [hlog2]
        rw [← Real.exp_log (by positivity : (0 : ℝ) < n + 1)]
        calc
          Real.exp (log ((n : ℝ) + 1)) ≤ Real.exp ((b n : ℝ) * log 2) := Real.exp_le_exp.mpr h3.le
          _ = (2 : ℝ) ^ b n := by rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < n.choose (n / 2) by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)]
    let t : ℕ := Nat.find hex_t
    have ht_spec : t ≤ n / 2 ∧ (1 : ℝ) / (2 : ℝ) ^ b n ≤ (n.choose t : ℝ) / (2 : ℝ) ^ n := Nat.find_spec hex_t
    have ht_pos : 1 ≤ t := by
      by_contra! ht0
      have htz : t = 0 := by omega
      have hge := ht_spec.2
      rw [htz, Nat.choose_zero_right, Nat.cast_one, one_div_le_one_div (by positivity) (by positivity)] at hge
      have hnat : n ≤ b n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by exact_mod_cast hge)
      have : (n : ℝ) ≤ b n := by exact_mod_cast hnat
      linarith
    have ht_min : (n.choose (t - 1) : ℝ) / (2 : ℝ) ^ n < 1 / (2 : ℝ) ^ b n := by
      have hnot := Nat.find_min hex_t (show t - 1 < t by omega)
      push Not at hnot; exact hnot (by omega)
    have hadj : (n.choose t : ℝ) ≤ (n : ℝ) * (n.choose (t - 1) : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n (t - 1)
      rw [Nat.sub_add_cancel ht_pos] at hnat
      have hle : n.choose t ≤ n.choose (t - 1) * n := by
        calc n.choose t ≤ n.choose t * t := Nat.le_mul_of_pos_right _ ht_pos
          _ = n.choose (t - 1) * (n - (t - 1)) := hnat
          _ ≤ n.choose (t - 1) * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hR : (n.choose t : ℝ) ≤ (n.choose (t - 1) : ℝ) * (n : ℝ) := by exact_mod_cast hle
      linarith
    have hp_upper : (n.choose t : ℝ) / (2 : ℝ) ^ n < (n : ℝ) / (2 : ℝ) ^ b n := by
      calc
        (n.choose t : ℝ) / (2 : ℝ) ^ n ≤ (n : ℝ) * ((n.choose (t - 1) : ℝ) / (2 : ℝ) ^ n) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hadj (by positivity)
        _ < (n : ℝ) * (1 / (2 : ℝ) ^ b n) := mul_lt_mul_of_pos_left ht_min hn_pos
        _ = (n : ℝ) / (2 : ℝ) ^ b n := by ring
    -- Binomial entropy bounds: |1 - H₂(t/n) - b/n| ≤ 2 log(n+1) / (n log 2) < η₁ / 2
    have ht_le_n : t ≤ n := ht_spec.1.trans (Nat.div_le_self _ _)
    have ht_half : (t : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have h2t : (2 * t : ℝ) ≤ n := by exact_mod_cast (show 2 * t ≤ n by omega)
      linarith
    have hH2_eq : binaryEntropyNats ((t : ℝ) / n) = log 2 * binaryEntropy ((t : ℝ) / n) := by
      have h1 : (t : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, ht_half.trans (by norm_num)⟩
      have h (x : ℝ) (hx : 0 ≤ x) : -x * log x = log 2 * negPLogP x := by
        rcases hx.eq_or_lt with he | hp
        · simp [← he, negPLogP]
        · rw [negPLogP, if_neg hp.not_ge]; unfold log2; field_simp [hlog2.ne']
      unfold binaryEntropyNats binaryEntropy
      rw [sub_eq_add_neg, ← neg_mul, h _ h1.1, h _ (sub_nonneg.mpr h1.2), mul_add]
    have hgap_hi : 1 - binaryEntropy ((t : ℝ) / n) ≤ (b n : ℝ) / n := by
      have h1 := choose_le_exp_entropy (by omega : 1 ≤ n) ht_le_n
      have h2 : (2 : ℝ) ^ n / (2 : ℝ) ^ b n ≤ Real.exp ((n : ℝ) * binaryEntropyNats ((t : ℝ) / n)) := by
        have hmul := mul_le_mul_of_nonneg_right ht_spec.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
        rw [div_mul_cancel₀ _ (by positivity), one_div_mul_eq_div] at hmul
        exact hmul.trans h1
      have hlog := Real.log_le_log (by positivity) h2
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp, hH2_eq] at hlog
      rw [le_div_iff₀ hn_pos]; nlinarith [hlog, hlog2]
    have hgap_lo : (b n : ℝ) / n - 2 * log ((n : ℝ) + 1) / ((n : ℝ) * log 2) <
        1 - binaryEntropy ((t : ℝ) / n) := by
      have h1 := exp_entropy_div_le_choose (by omega : 1 ≤ n) ht_le_n
      have h2 : Real.exp ((n : ℝ) * binaryEntropyNats ((t : ℝ) / n)) / ((n : ℝ) + 1) <
          (n : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ b n := by
        have hmul := mul_lt_mul_of_pos_right hp_upper (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        have hmul' : (n.choose t : ℝ) < (n : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ b n := by
          simpa [div_mul_eq_mul_div] using hmul
        exact h1.trans_lt hmul'
      have hlog := Real.log_lt_log (by positivity) h2
      rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
        Real.log_div (by positivity) (by positivity), Real.log_mul hn_pos.ne' (by positivity),
        Real.log_pow, Real.log_pow, hH2_eq] at hlog
      have hld_le : log (n : ℝ) ≤ log ((n : ℝ) + 1) := Real.log_le_log hn_pos (by linarith)
      have hsub : ((b n : ℝ) * log 2 - 2 * log ((n : ℝ) + 1)) <
          (1 - binaryEntropy ((t : ℝ) / n)) * ((n : ℝ) * log 2) := by
        linarith
      have hdiv := (div_lt_iff₀ (mul_pos hn_pos hlog2)).2 hsub
      convert hdiv using 1; field_simp [hn_pos.ne', hlog2.ne']
    -- Hence 1 - H₂(t/n) is within η₁ of δ, so 1 - 2t/n = 1 - 2 H₂⁻¹(H₂(t/n)) > μ * exp(-ε/4)!
    have hclose : dist (1 - binaryEntropy ((t : ℝ) / n)) δ < η₁ := by
      rw [Real.dist_eq, abs_lt]
      have hln1 : log ((n : ℝ) + 1) / ((n : ℝ) * log 2) < η₁ / 4 := hln.trans_le (min_le_left _ _)
      have hln2 : 2 * log ((n : ℝ) + 1) / ((n : ℝ) * log 2) < η₁ / 2 := by
        rw [mul_div_assoc]; linarith
      have hbr1 : |(b n : ℝ) / n - δ| < η₁ / 2 := (Real.dist_eq _ _ ▸ hbr).trans_le (min_le_left _ _)
      rw [abs_lt] at hbr1
      exact ⟨by linarith, by linarith⟩
    have hL_ratio : μ * Real.exp (-ε / 4) < 1 - 2 * ((t : ℝ) / n) := by
      have hinv_eq : invBinaryEntropy (1 - (1 - binaryEntropy ((t : ℝ) / n))) = (t : ℝ) / n := by
        rw [sub_sub_cancel]
        exact Bridge.invBinaryEntropy_binaryEntropy (by positivity) ht_half
      have hval := hη₁_ball hclose
      rwa [hinv_eq] at hval
    have h2t_lt : 2 * t < n := by
      have : 0 < 1 - 2 * ((t : ℝ) / n) := hμe_pos.trans hL_ratio
      have h1 : (2 * t : ℝ) < n := by
        have := (sub_pos.mp this)
        have hmul := mul_lt_mul_of_pos_right this hn_pos
        rw [one_mul, mul_assoc, div_mul_cancel₀ _ hn_pos.ne'] at hmul
        linarith
      exact_mod_cast h1
    let A : ℝ := ((n : ℝ) - 2 * t) ^ 2 / (4 * n)
    have hA_ge : (μ * Real.exp (-ε / 4)) ^ 2 / 4 * (n : ℝ) < A := by
      have hL_gt : μ * Real.exp (-ε / 4) * n < (n : ℝ) - 2 * t := by
        have := mul_lt_mul_of_pos_right hL_ratio hn_pos
        rw [sub_mul, one_mul, mul_assoc (2 : ℝ), div_mul_cancel₀ _ hn_pos.ne'] at this
        linarith
      dsimp [A]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
      have hsq : (μ * Real.exp (-ε / 4) * n) ^ 2 < ((n : ℝ) - 2 * t) ^ 2 :=
        pow_lt_pow_left₀ hL_gt (by positivity) (by norm_num)
      nlinarith
    have hk_le_A : (k n : ℝ) ≤ A := by
      have h1 : (k n : ℝ) / n < (μ * Real.exp (-ε / 4)) ^ 2 / 4 := by
        have h1me : 1 - Real.exp (-ε / 4) ≤ 1 := by linarith [Real.exp_pos (-ε / 4)]
        exact hko.trans_le (mul_le_of_le_one_right (by positivity) h1me)
      rw [div_lt_iff₀ hn_pos] at h1
      linarith
    -- Apply sphere_code_F_lower with d = n, ℓ = k n, and vSphere_sq_log_lower!
    have hF_lb := sphere_code_F_lower hb2 (by omega : 1 ≤ n) le_rfl ht_le_n ht_spec.2
      hn.2.1.le le_rfl (by omega)
    have hv_log := vSphere_sq_log_lower (by omega : 1 ≤ n) h2t_lt hn.1 hk_le_A
    -- For each j ∈ Icc 1 (k n), 2 arcosh(√(A/j)) ≥ 2 log(μ exp(-ε/4)) + log(1 - k/A) + log(n/j)
    have hA_pos : 0 < A := (mul_pos (by positivity : 0 < (μ * Real.exp (-ε / 4)) ^ 2 / 4) hn_pos).trans hA_ge
    have h1mkA_ge : Real.exp (-ε / 4) < 1 - (k n : ℝ) / A := by
      have h1 : (k n : ℝ) / A < 1 - Real.exp (-ε / 4) := by
        rw [div_lt_iff₀ hA_pos]
        rw [div_lt_iff₀ hn_pos] at hko
        have h1m' : 0 < 1 - Real.exp (-ε / 4) := by
          have : Real.exp (-ε / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
        nlinarith [hA_ge, hko, h1m']
      linarith
    have h1mkA_pos : 0 < 1 - (k n : ℝ) / A := (Real.exp_pos _).trans h1mkA_ge
    have hj_term (j : ℕ) (hj : j ∈ Finset.Icc 1 (k n)) :
        2 * log (μ * Real.exp (-ε / 4)) + log (1 - (k n : ℝ) / A) + log ((n : ℝ) / j) ≤
          2 * Real.arcosh (Real.sqrt (A / j)) := by
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      have hjA : (j : ℝ) ≤ A := (Nat.cast_le.mpr hjk).trans hk_le_A
      rw [two_arcosh_sqrt_eq_log hA_pos hj_pos hjA]
      have h4_ge : 4 * A * (1 - (k n : ℝ) / A) ≤ 2 * A - j + Real.sqrt (4 * A * (A - j)) := by
        have hsqrt_ge : 2 * (A - j) ≤ Real.sqrt (4 * A * (A - j)) := by
          rw [Real.le_sqrt (by linarith) (by nlinarith)]; nlinarith [hj_pos, hjA]
        have hj_le_k : (j : ℝ) ≤ k n := by exact_mod_cast hjk
        have h1 : 4 * A * (1 - (k n : ℝ) / A) = 4 * A - 4 * (k n : ℝ) := by field_simp [hA_pos.ne']
        rw [h1]; linarith
      have harg_ge : (μ * Real.exp (-ε / 4)) ^ 2 * (1 - (k n : ℝ) / A) * ((n : ℝ) / j) ≤
          (2 * A - j + Real.sqrt (4 * A * (A - j))) / j := by
        rw [le_div_iff₀ hj_pos]
        have h4A_ge : (μ * Real.exp (-ε / 4)) ^ 2 * n ≤ 4 * A := by linarith [hA_ge]
        have hmul := mul_le_mul_of_nonneg_right h4A_ge h1mkA_pos.le
        have hcancel : (μ * Real.exp (-ε / 4)) ^ 2 * (1 - (k n : ℝ) / A) * ((n : ℝ) / j) * j =
            (μ * Real.exp (-ε / 4)) ^ 2 * n * (1 - (k n : ℝ) / A) := by field_simp [hj_pos.ne']
        rw [hcancel]; exact hmul.trans h4_ge
      have hlog := Real.log_le_log (by positivity) harg_ge
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) h1mkA_pos.ne', Real.log_pow] at hlog
      push_cast at hlog; linarith
    -- Sum hj_term over j ∈ Icc 1 (k n) and compare ∑ log(n / j) = log(n^k / k!) ≥ log C(n, k)
    have hsum_nj : log (n.choose (k n) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 (k n), log ((n : ℝ) / j) := by
      have hchoose_le : (n.choose (k n) : ℝ) ≤ (n : ℝ) ^ k n / ((k n).factorial : ℝ) := by
        have hfac_pos : (0 : ℝ) < (k n).factorial := by exact_mod_cast Nat.factorial_pos (k n)
        rw [le_div_iff₀ hfac_pos]
        have hnat : n.choose (k n) * (k n).factorial = n.descFactorial (k n) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        exact_mod_cast hnat ▸ Nat.descFactorial_le_pow n (k n)
      have hsum_eq : ∑ j ∈ Finset.Icc 1 (k n), log ((n : ℝ) / j) =
          log ((n : ℝ) ^ k n / ((k n).factorial : ℝ)) := by
        have hlog_fac : ∑ j ∈ Finset.Icc 1 (k n), log (j : ℝ) = log ((k n).factorial : ℝ) := by
          clear * -
          induction (k n) with
          | zero => simp
          | succ m ih =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
              Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos m).ne')]
        have h1 : ∀ j ∈ Finset.Icc 1 (k n), log ((n : ℝ) / j) = log (n : ℝ) - log (j : ℝ) :=
          fun j hj => Real.log_div hn_pos.ne'
            (show (j : ℝ) ≠ 0 by exact_mod_cast (show j ≠ 0 by have := (mem_Icc.mp hj).1; omega))
        rw [sum_congr rfl h1, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, hlog_fac, Real.log_div (by positivity) (by exact_mod_cast (Nat.factorial_pos _).ne'),
          Real.log_pow]
      rw [hsum_eq]
      exact Real.log_le_log (by exact_mod_cast Nat.choose_pos hn.2.1.le) hchoose_le
    have hv_pos : 0 < vSphere n t (k n) ^ 2 := by
      have := (krawtchouk_ratio_induction (by omega : 1 ≤ n) h2t_lt (k n) hn.1 hk_le_A).1; positivity
    have hlog_F : log (1 - Real.exp (-(1 / 4 : ℝ))) + log (vSphere n t (k n) ^ 2) ≤ log (F n (k n) (b n)) := by
      have h1 := Real.log_le_log (mul_pos h1m_pos hv_pos) hF_lb
      rwa [Real.log_mul h1m_pos.ne' hv_pos.ne'] at h1
    have hsum_ge :
        (k n : ℝ) * (2 * log (μ * Real.exp (-ε / 4)) + log (1 - (k n : ℝ) / A)) + log (n.choose (k n) : ℝ) ≤
          log (vSphere n t (k n) ^ 2) := by
      have h1 : ∑ j ∈ Finset.Icc 1 (k n),
            (2 * log (μ * Real.exp (-ε / 4)) + log (1 - (k n : ℝ) / A) + log ((n : ℝ) / j)) ≤
          2 * ∑ j ∈ Finset.Icc 1 (k n), Real.arcosh (Real.sqrt (A / j)) := by
        rw [mul_sum]; exact sum_le_sum fun j hj => hj_term j hj
      rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
      linarith [h1, hsum_nj, hv_log]
    have hlog_μe : log (μ * Real.exp (-ε / 4)) = log μ - ε / 4 := by
      rw [Real.log_mul hμ.1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hlog_1mkA : -ε / 4 < log (1 - (k n : ℝ) / A) := by
      have := Real.log_lt_log (Real.exp_pos _) h1mkA_ge
      rwa [Real.log_exp] at this
    have hlog_1m_k : -ε / 4 < log (1 - Real.exp (-(1 / 4 : ℝ))) / (k n : ℝ) := by
      have hki' : 4 * (-log (1 - Real.exp (-(1 / 4 : ℝ)))) / ε < k n :=
        lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hki)
      rw [div_lt_iff₀ hε] at hki'
      rw [lt_div_iff₀ hk_pos]
      linarith
    have hN_pos : (0 : ℝ) < n.choose (k n) := by exact_mod_cast Nat.choose_pos hn.2.1.le
    have hF_pos : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
    rw [Real.log_div hF_pos.ne' hN_pos.ne', one_div_mul_eq_div, lt_div_iff₀ hk_pos]
    rw [lt_div_iff₀ hk_pos] at hlog_1m_k
    rw [hlog_μe] at hsum_ge
    nlinarith [hlog_F, hsum_ge, hlog_1mkA, hlog_1m_k, hk_pos]
  -- Part B: Upper bound via heavy/tiny split + gibbs_cell_energy_upper + log_choose_lower
  have hub_ev : ∀ᶠ n in atTop,
      (1 / (k n : ℝ)) * log (F n (k n) (b n) / (n.choose (k n) : ℝ)) < 2 * log μ + ε := by
    -- By continuity of gibbsFInv at δ * log 2, choose η₂ > 0 so that |y - δ log 2| < η₂ implies
    -- gibbsFInv y ≤ μ^2 + μ^2 * (ε / 4)
    have hcont_f : ContinuousAt gibbsFInv (δ * log 2) :=
      gibbsFInv_continuousOn.continuousAt (Icc_mem_nhds (mul_pos hδ0 hlog2) (by nlinarith [hδ1, hlog2]))
    have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ.1
    have hf_nhds : ∀ᶠ y in nhds (δ * log 2), gibbsFInv y < μ ^ 2 * (1 + ε / 4) := by
      have hval : gibbsFInv (δ * log 2) = μ ^ 2 := muOfDelta_sq_eq_gibbsFInv.symm
      exact hcont_f.eventually (gt_mem_nhds
        (show gibbsFInv (δ * log 2) < μ ^ 2 * (1 + ε / 4) by rw [hval]; nlinarith [hμ2_pos, hε]))
    have harg_tend : Tendsto (fun n => min (log 2) ((b n : ℝ) * log 2 / n +
        Real.sqrt ((k n : ℝ) / n) + (k n : ℝ) / ((n : ℝ) * μ ^ 2))) atTop (nhds (δ * log 2)) := by
      have h1 : Tendsto (fun n => (b n : ℝ) * log 2 / n) atTop (nhds (δ * log 2)) := by
        have := hb_rate.mul_const (log 2)
        refine this.congr fun n => ?_; ring
      have h2 : Tendsto (fun n => Real.sqrt ((k n : ℝ) / n)) atTop (nhds 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hk_o
        rw [Real.sqrt_zero] at h
        exact h
      have h3 : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) * μ ^ 2)) atTop (nhds 0) := by
        have := hk_o.div_const (μ ^ 2)
        simpa [div_div] using this
      have hsum : Tendsto (fun n => (b n : ℝ) * log 2 / n + Real.sqrt ((k n : ℝ) / n) +
          (k n : ℝ) / ((n : ℝ) * μ ^ 2)) atTop (nhds (δ * log 2)) := by
        simpa using (h1.add h2).add h3
      have hmin := (tendsto_const_nhds (x := log 2)).min hsum
      rwa [min_eq_right (by nlinarith [hδ1, hlog2] : δ * log 2 ≤ log 2)] at hmin
    have hsq_z : Tendsto (fun n => Real.sqrt (2 * ((k n : ℝ) / ((n : ℝ) * μ ^ 2)))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => 2 * ((k n : ℝ) / ((n : ℝ) * μ ^ 2))) atTop (nhds 0) := by
        have := (hk_o.div_const (μ ^ 2)).const_mul 2
        simpa [div_div] using this
      have h := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h
      exact h
    have htiny : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / (k n : ℝ))) atTop atTop := by
      have hinv : Tendsto (fun n : ℕ => ((k n : ℝ) / n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_o
          (by filter_upwards [hvalid] with n hn
              exact div_pos (by exact_mod_cast (show 0 < k n by omega) : (0 : ℝ) < k n)
                (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)))
      refine (Real.tendsto_sqrt_atTop.comp hinv).congr' ?_
      filter_upwards [hvalid] with n _
      dsimp only [Function.comp_apply]; rw [inv_div]
    have hlogk_k : Tendsto (fun n => (log ((k n : ℝ) + 1) + 1 + log 2) / (k n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (log (x + 1) + 1 + log 2) / x) atTop (nhds 0) := by
        have ha : Tendsto (fun x : ℝ => log (x + 1) / x) atTop (nhds 0) := by
          have h0 : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have hb : Tendsto (fun x : ℝ => (x + 1) / x) atTop (nhds 1) := by
            have : (fun x : ℝ => (x + 1) / x) =ᶠ[atTop] (fun x => 1 + 1 / x) := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
            rw [tendsto_congr' this]
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
          have hc := (h0.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul hb
          rw [zero_mul] at hc
          refine hc.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          dsimp only [Function.comp_apply, id_eq]
          field_simp [hx.ne', (show x + 1 ≠ 0 by linarith)]
        have hb : Tendsto (fun x : ℝ => (1 + log 2) / x) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hsum := ha.add hb
        rw [add_zero] at hsum
        refine hsum.congr fun x => by ring
      exact h1.comp hk_inf
    have hlog1m : Tendsto (fun n => log (1 - (k n : ℝ) / n)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => 1 - (k n : ℝ) / n) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hk_o
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h
      exact h
    filter_upwards [hvalid,
      harg_tend.eventually hf_nhds,
      hsq_z.eventually (gt_mem_nhds (mul_pos hμ2_pos (by positivity : 0 < ε / 4))),
      hk_o.eventually (gt_mem_nhds hμ2_pos),
      htiny.eventually (eventually_ge_atTop (-2 * log μ)),
      hlogk_k.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
      hlog1m.eventually (lt_mem_nhds (by linarith : -ε / 4 < 0))]
      with n hn hf_lt hsq_lt hko_lt htiny_ge hlk_lt hl1m_gt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hn.1.trans hn.2.1.le)
    have hk_pos : (0 : ℝ) < k n := by exact_mod_cast hn.1
    have hN_pos : (0 : ℝ) < n.choose (k n) := by exact_mod_cast Nat.choose_pos hn.2.1.le
    have hF_pos : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
    let z : ℝ := (k n : ℝ) / ((n : ℝ) * μ ^ 2)
    have hz0 : 0 < z := div_pos hk_pos (mul_pos hn_pos (sq_pos_of_pos hμ.1))
    have hz1 : z < 1 := by
      dsimp [z]; rw [div_lt_one (mul_pos hn_pos (sq_pos_of_pos hμ.1))]
      rw [div_lt_iff₀ hn_pos] at hko_lt; linarith
    -- Bound F n (k n) (b n) via fourierEnergy_le_reveal_label + heavy/tiny cell split
    obtain ⟨M, hM⟩ := F_attained n (k n) (b n)
    have hslice (y : Bool) :
        (∑ S ∈ secrets n (k n), ∑ a : Fin (2 ^ b n),
          let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
          if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0) ≤
        (n.choose (k n) : ℝ) * Real.exp (-Real.sqrt ((n : ℝ) * k n)) +
          z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2)) := by
      let B : ℝ := (b n : ℝ) * log 2
      let Lset := (univ : Finset (Fin (2 ^ b n))).filter (fun a =>
        ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty)
      let pA (a : Fin (2 ^ b n)) : ℝ :=
        (((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).card : ℝ) / (2 : ℝ) ^ n
      let Lheavy := Lset.filter (fun a => log (1 / pA a) ≤ B + Real.sqrt ((n : ℝ) * k n))
      let Ltiny := Lset.filter (fun a => ¬ log (1 / pA a) ≤ B + Real.sqrt ((n : ℝ) * k n))
      have hswap :
          (∑ S ∈ secrets n (k n), ∑ a : Fin (2 ^ b n),
            let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
            if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0) =
          (∑ a ∈ Ltiny, pA a * ∑ S ∈ secrets n (k n),
            (indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S / pA a) ^ 2) +
          (∑ a ∈ Lheavy, pA a * ∑ S ∈ secrets n (k n),
            (indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S / pA a) ^ 2) := by
        rw [sum_comm]
        rw [← Finset.sum_subset (subset_univ Lset)]
        · rw [← Finset.sum_filter_add_sum_filter_not Lset (fun a => log (1 / pA a) ≤ B + Real.sqrt ((n : ℝ) * k n)),
            add_comm]
          congr 1
          · apply sum_congr rfl; intro a ha
            have hAne : ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty :=
              (mem_filter.mp (mem_filter.mp ha).1).2
            have hp : 0 < pA a := div_pos (by exact_mod_cast hAne.card_pos) (by positivity)
            rw [mul_sum]; apply sum_congr rfl; intro S _
            simp only [if_pos hAne, pA]; field_simp [hp.ne']
          · apply sum_congr rfl; intro a ha
            have hAne : ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty :=
              (mem_filter.mp (mem_filter.mp ha).1).2
            have hp : 0 < pA a := div_pos (by exact_mod_cast hAne.card_pos) (by positivity)
            rw [mul_sum]; apply sum_congr rfl; intro S _
            simp only [if_pos hAne, pA]; field_simp [hp.ne']
        · intro a _ ha
          have hnot : ¬ ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty :=
            fun hne => ha (mem_filter.mpr ⟨mem_univ _, hne⟩)
          simp [if_neg hnot]
      rw [hswap]
      apply add_le_add
      · -- Tiny cells bound: each cell has ∑_S (E_P[χ_S])^2 ≤ N and pA a ≤ exp(-B - √(nk)), |Ltiny| ≤ 2^b = exp(B)
        have hcell_le_N (a : Fin (2 ^ b n)) (ha : a ∈ Ltiny) :
            ∑ S ∈ secrets n (k n),
              (indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S / pA a) ^ 2 ≤
            (n.choose (k n) : ℝ) := by
          have hAne : ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty :=
            (mem_filter.mp (mem_filter.mp ha).1).2
          have hp : 0 < pA a := div_pos (by exact_mod_cast hAne.card_pos) (by positivity)
          calc
            _ ≤ ∑ _S ∈ secrets n (k n), (1 : ℝ) := by
              refine sum_le_sum fun S _ => ?_
              have habs : |indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S| ≤ pA a := by
                unfold indicatorFourierCoeff pA
                rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 : ℝ) ^ n)]
                have hsum_le : |∑ x ∈ univ.filter (fun x => M (x, y) = a), walsh S x| ≤
                    ((univ.filter (fun x => M (x, y) = a)).card : ℝ) := by
                  calc
                    _ ≤ ∑ x ∈ univ.filter (fun x => M (x, y) = a), |walsh S x| :=
                      Finset.abs_sum_le_sum_abs _ _
                    _ = ((univ.filter (fun x => M (x, y) = a)).card : ℝ) := by
                      have h1 : ∀ x, |walsh S x| = 1 := fun x => by
                        have := sq_eq_sq_iff_eq_or_eq_neg.mp ((walsh_sq S x).trans (by norm_num : (1 : ℝ) = 1 ^ 2))
                        rcases this with h | h <;> simp [h]
                      simp [h1]
                calc
                  1 / (2 : ℝ) ^ n * |∑ x ∈ univ.filter (fun x => M (x, y) = a), walsh S x|
                      ≤ 1 / (2 : ℝ) ^ n * ((univ.filter (fun x => M (x, y) = a)).card : ℝ) :=
                    mul_le_mul_of_nonneg_left hsum_le (by positivity)
                  _ = _ := by ring
              have hdiv_le : |indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S / pA a| ≤ 1 := by
                rw [abs_div, abs_of_pos hp, div_le_one hp]; exact habs
              nlinarith [abs_le.mp hdiv_le]
            _ = (n.choose (k n) : ℝ) := by simp
        have hp_tiny (a : Fin (2 ^ b n)) (ha : a ∈ Ltiny) :
            pA a ≤ Real.exp (-B - Real.sqrt ((n : ℝ) * k n)) := by
          have hAne : ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty :=
            (mem_filter.mp (mem_filter.mp ha).1).2
          have hp : 0 < pA a := div_pos (by exact_mod_cast hAne.card_pos) (by positivity)
          have hgt : B + Real.sqrt ((n : ℝ) * k n) < log (1 / pA a) := not_le.mp (mem_filter.mp ha).2
          rw [one_div, Real.log_inv] at hgt
          have hle : log (pA a) ≤ -B - Real.sqrt ((n : ℝ) * k n) := by linarith
          exact (Real.log_le_iff_le_exp hp).mp hle
        have hcard_tiny : (Ltiny.card : ℝ) ≤ Real.exp B := by
          have h1 : Ltiny.card ≤ Fintype.card (Fin (2 ^ b n)) := card_le_univ _
          have h2 : (Ltiny.card : ℝ) ≤ (2 : ℝ) ^ b n := by simpa using (Nat.cast_le (α := ℝ)).mpr h1
          have h3 : (2 : ℝ) ^ b n = Real.exp B := by
            dsimp [B]; rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
          rwa [h3] at h2
        calc
          ∑ a ∈ Ltiny, pA a * ∑ S ∈ secrets n (k n),
              (indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S / pA a) ^ 2
              ≤ ∑ a ∈ Ltiny, Real.exp (-B - Real.sqrt ((n : ℝ) * k n)) * (n.choose (k n) : ℝ) :=
            sum_le_sum fun a ha => mul_le_mul (hp_tiny a ha) (hcell_le_N a ha)
              (sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
          _ = (Ltiny.card : ℝ) * (Real.exp (-B - Real.sqrt ((n : ℝ) * k n)) * (n.choose (k n) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
          _ ≤ Real.exp B * (Real.exp (-B - Real.sqrt ((n : ℝ) * k n)) * (n.choose (k n) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_tiny (by positivity)
          _ = (n.choose (k n) : ℝ) * Real.exp (-Real.sqrt ((n : ℝ) * k n)) := by
            rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
      · -- Heavy cells bound via gibbs_cell_energy_upper
        have hheavy_cell (a : Fin (2 ^ b n)) (ha : a ∈ Lheavy) :
            ∑ S ∈ secrets n (k n),
              (indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S / pA a) ^ 2 ≤
            z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2)) := by
          have hAne : ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty :=
            (mem_filter.mp (mem_filter.mp ha).1).2
          have hgb := gibbs_cell_energy_upper (k := k n) (hn.1.trans hn.2.1.le) _ hAne hz0 hz1
          have hlogp_le : log (1 / pA a) / (n : ℝ) + z ≤
              B / (n : ℝ) + Real.sqrt ((k n : ℝ) / n) + z := by
            have hle := (mem_filter.mp ha).2
            have h1 := div_le_div_of_nonneg_right hle hn_pos.le
            have hsq : Real.sqrt ((n : ℝ) * k n) / (n : ℝ) = Real.sqrt ((k n : ℝ) / n) := by
              rw [Real.sqrt_div hk_pos.le, Real.sqrt_mul hn_pos.le]
              have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
              field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
              nlinarith [hsqn]
            rw [add_div, hsq] at h1; linarith
          have hmin_le : min (log 2) (log (1 / pA a) / (n : ℝ) + z) ≤
              min (log 2) (B / (n : ℝ) + Real.sqrt ((k n : ℝ) / n) + z) :=
            min_le_min_left (log 2) hlogp_le
          have hp_le1 : pA a ≤ 1 := by
            dsimp [pA]; rw [div_le_one (by positivity)]
            have h1 : ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).card ≤
                Fintype.card (Fin n → Bool) := card_le_univ _
            simpa using (Nat.cast_le (α := ℝ)).mpr h1
          have hlog1p_nn : 0 ≤ log (1 / pA a) := Real.log_nonneg ((one_le_div (div_pos (by exact_mod_cast hAne.card_pos) (by positivity))).2 hp_le1)
          have hf_le : gibbsFInv (min (log 2) (log (1 / pA a) / (n : ℝ) + z)) ≤
              gibbsFInv (min (log 2) (B / (n : ℝ) + Real.sqrt ((k n : ℝ) / n) + z)) :=
            gibbsFInv_mono ⟨le_min hlog2.le (by positivity), min_le_left _ _⟩
              ⟨le_min hlog2.le (by positivity), min_le_left _ _⟩ hmin_le
          have hnz_eq : (n : ℝ) * z = (k n : ℝ) / μ ^ 2 := by
            dsimp [z]; field_simp [hn_pos.ne', (sq_pos_of_pos hμ.1).ne']
          have hexp_le : (n : ℝ) * z *
              (gibbsFInv (min (log 2) (log (1 / pA a) / (n : ℝ) + z)) + Real.sqrt (2 * z)) ≤
              (k n : ℝ) * (1 + ε / 2) := by
            rw [hnz_eq]
            have hsum_le : gibbsFInv (min (log 2) (log (1 / pA a) / (n : ℝ) + z)) + Real.sqrt (2 * z) ≤
                μ ^ 2 * (1 + ε / 2) := by
              dsimp [B, z] at hf_le ⊢
              linarith [hf_le, hf_lt, hsq_lt]
            have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hk_pos.le (sq_nonneg μ))
            calc
              _ ≤ (k n : ℝ) / μ ^ 2 * (μ ^ 2 * (1 + ε / 2)) := hmul
              _ = (k n : ℝ) * (1 + ε / 2) := by rw [← mul_assoc, div_mul_cancel₀ _ hμ2_pos.ne']
          exact hgb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Real.rpow_nonneg hz0.le _))
        have hsum_p_le1 : ∑ a ∈ Lheavy, pA a ≤ 1 := by
          have hsub : Lheavy ⊆ univ := subset_univ _
          calc
            ∑ a ∈ Lheavy, pA a ≤ ∑ a : Fin (2 ^ b n), pA a :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [pA]; positivity)
            _ = 1 := by
              unfold pA; rw [← sum_div, ← Nat.cast_sum]
              rw [Finset.card_eq_sum_card_fiberwise (f := fun x => M (x, y)) (fun _ _ => mem_univ _) |>.symm]
              simp
        calc
          ∑ a ∈ Lheavy, pA a * ∑ S ∈ secrets n (k n),
              (indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S / pA a) ^ 2
              ≤ ∑ a ∈ Lheavy, pA a * (z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2))) :=
            sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hheavy_cell a ha) (by dsimp [pA]; positivity)
          _ = (∑ a ∈ Lheavy, pA a) * (z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2))) := by rw [← sum_mul]
          _ ≤ 1 * (z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2))) :=
            mul_le_mul_of_nonneg_right hsum_p_le1 (by positivity)
          _ = z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2)) := one_mul _
    -- Combine both y-slices via fourierEnergy_le_reveal_label
    have hF_ub : F n (k n) (b n) ≤
        (n.choose (k n) : ℝ) * Real.exp (-Real.sqrt ((n : ℝ) * k n)) +
          z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2)) := by
      rw [← hM]
      calc
        fourierEnergy (k n) M
            ≤ (1 / 2 : ℝ) * ∑ y : Bool, _ := fourierEnergy_le_reveal_label M
        _ ≤ (1 / 2 : ℝ) * ∑ _y : Bool, ((n.choose (k n) : ℝ) * Real.exp (-Real.sqrt ((n : ℝ) * k n)) +
              z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hslice y) (by norm_num)
        _ = _ := by rw [Fintype.sum_bool]; ring
    -- Compare the two terms: tiny term ≤ heavy term (since -√(nk) ≤ 2 k log μ and N ≤ (en/k)^k)
    have htiny_le_heavy :
        (n.choose (k n) : ℝ) * Real.exp (-Real.sqrt ((n : ℝ) * k n)) ≤
          z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2)) := by
      have hN_le : (n.choose (k n) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ^ k n := by
        have hfac_pos : (0 : ℝ) < (k n).factorial := by exact_mod_cast Nat.factorial_pos (k n)
        have h1 : (n.choose (k n) : ℝ) * ((k n).factorial : ℝ) ≤ (n : ℝ) ^ k n := by
          have hnat : n.choose (k n) * (k n).factorial = n.descFactorial (k n) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
          exact_mod_cast hnat ▸ Nat.descFactorial_le_pow n (k n)
        have h2 : (k n : ℝ) ^ k n / ((k n).factorial : ℝ) ≤ Real.exp (k n : ℝ) := by
          have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (k n)) (k n + 1)
          have hterm := single_le_sum (s := range (k n + 1))
            (f := fun j => (k n : ℝ) ^ j / (j.factorial : ℝ))
            (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_self _))
          exact hterm.trans hsum
        rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, le_div_iff₀ (pow_pos hk_pos _)]
        have h3 : (n.choose (k n) : ℝ) * (k n : ℝ) ^ k n ≤
            ((n : ℝ) ^ k n / ((k n).factorial : ℝ)) * (k n : ℝ) ^ k n :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hfac_pos).mpr h1) (pow_nonneg hk_pos.le _)
        calc
          (n.choose (k n) : ℝ) * (k n : ℝ) ^ k n
              ≤ (n : ℝ) ^ k n * ((k n : ℝ) ^ k n / ((k n).factorial : ℝ)) := by
                have heq : (n : ℝ) ^ k n / ((k n).factorial : ℝ) * (k n : ℝ) ^ k n =
                    (n : ℝ) ^ k n * ((k n : ℝ) ^ k n / ((k n).factorial : ℝ)) := by ring
                exact h3.trans_eq heq
          _ ≤ (n : ℝ) ^ k n * Real.exp (k n : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hn_pos.le _)
          _ = Real.exp (k n : ℝ) * (n : ℝ) ^ k n := mul_comm _ _
      have hsq_eq : Real.sqrt ((n : ℝ) * k n) = (k n : ℝ) * Real.sqrt ((n : ℝ) / k n) := by
        rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
        have hsqk : Real.sqrt (k n : ℝ) * Real.sqrt (k n : ℝ) = k n := Real.mul_self_sqrt hk_pos.le
        field_simp [(Real.sqrt_pos.mpr hk_pos).ne']; nlinarith [hsqk]
      have hexp_tiny : Real.exp (-Real.sqrt ((n : ℝ) * k n)) ≤ μ ^ (2 * k n) := by
        rw [hsq_eq, ← Real.rpow_natCast μ (2 * k n), Real.rpow_def_of_pos hμ.1]
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_mul, Nat.cast_ofNat]
        nlinarith [htiny_ge, hk_pos]
      have hheavy_eq : z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2)) =
          μ ^ (2 * k n) * (Real.exp 1 * n / k n) ^ k n * Real.exp ((k n : ℝ) * (ε / 2)) := by
        have h1 : z ^ (-(k n : ℝ)) = (μ ^ 2 * (n : ℝ) / k n) ^ k n := by
          rw [Real.rpow_neg hz0.le, Real.rpow_natCast, ← inv_pow]
          congr 1; dsimp [z]; field_simp [hn_pos.ne', hk_pos.ne', (sq_pos_of_pos hμ.1).ne']
        have h2 : Real.exp ((k n : ℝ) * (1 + ε / 2)) = Real.exp 1 ^ k n * Real.exp ((k n : ℝ) * (ε / 2)) := by
          rw [mul_add, mul_one, Real.exp_add, ← Real.exp_nat_mul, mul_one]
        rw [h1, h2, mul_div_assoc, mul_pow, ← pow_mul, mul_comm 2 (k n)]
        rw [mul_div_assoc, mul_pow]
        ring
      rw [hheavy_eq]
      have hge1 : 1 ≤ Real.exp ((k n : ℝ) * (ε / 2)) := Real.one_le_exp (by positivity)
      calc
        (n.choose (k n) : ℝ) * Real.exp (-Real.sqrt ((n : ℝ) * k n))
            ≤ (Real.exp 1 * n / k n) ^ k n * μ ^ (2 * k n) :=
          mul_le_mul hN_le hexp_tiny (Real.exp_pos _).le (by positivity)
        _ ≤ μ ^ (2 * k n) * (Real.exp 1 * n / k n) ^ k n * Real.exp ((k n : ℝ) * (ε / 2)) := by
          nlinarith [mul_nonneg (pow_nonneg hμ.1.le (2 * k n)) (pow_nonneg (by positivity : 0 ≤ Real.exp 1 * n / k n) (k n))]
    -- Hence F ≤ 2 * z^(-k) * exp(k * (1 + ε / 2))
    have hF_2 : F n (k n) (b n) ≤ 2 * (z ^ (-(k n : ℝ)) * Real.exp ((k n : ℝ) * (1 + ε / 2))) := by
      linarith [hF_ub, htiny_le_heavy]
    have hlogF_le : log (F n (k n) (b n)) ≤
        log 2 + 2 * (k n : ℝ) * log μ + (k n : ℝ) * log (Real.exp 1 * n / k n) + (k n : ℝ) * (ε / 2) := by
      have h1 := Real.log_le_log hF_pos hF_2
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hz0, Real.log_exp] at h1
      have hlogz : -(k n : ℝ) * log z = 2 * (k n : ℝ) * log μ + (k n : ℝ) * log ((n : ℝ) / k n) := by
        dsimp [z]
        rw [Real.log_div hk_pos.ne' (mul_pos hn_pos (sq_pos_of_pos hμ.1)).ne',
          Real.log_mul hn_pos.ne' (sq_pos_of_pos hμ.1).ne', Real.log_pow,
          Real.log_div hn_pos.ne' hk_pos.ne']
        push_cast; ring
      have hlogen : log (Real.exp 1 * n / k n) = 1 + log ((n : ℝ) / k n) := by
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      rw [hlogz] at h1; rw [hlogen]; linarith
    have hlogN_ge := log_choose_lower hn.1 hn.2.1
    rw [Real.log_div hF_pos.ne' hN_pos.ne', one_div_mul_eq_div, div_lt_iff₀ hk_pos]
    have hlk' : log ((k n : ℝ) + 1) + 1 + log 2 < (ε / 4) * k n := (div_lt_iff₀ hk_pos).mp hlk_lt
    nlinarith [hlogF_le, hlogN_ge, hlk', hl1m_gt, hk_pos]
  -- Combine hlb_ev and hub_ev
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hlb_ev.and hub_ev)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hlb, hub⟩ := hN0 n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Corollary 2 (Linear-Rate Blackboard Threshold):
Under the hypotheses of Theorem 4, for fixed `η ∈ (0, 1/2)` and `ln ln n = o(k(n))`,
both the Theorem 2 interactive lower bound and the Theorem 1 simultaneous upper bound
satisfy `(1 / k(n)) ln m → 2 ln(1 / μ)`. -/
theorem linear_rate_blackboard_threshold {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (b k : ℕ → ℕ)
    (hvalid : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n ∧ 1 ≤ b n)
    (hb_rate : Tendsto (fun n => (b n : ℝ) / n) atTop (nhds δ))
    (hk_inf : Tendsto (fun n => (k n : ℝ)) atTop atTop)
    (hk_o : Tendsto (fun n => (k n : ℝ) / n) atTop (nhds 0))
    (hk_loglog : Tendsto (fun n : ℕ => log (log (n : ℝ)) / (k n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n =>
        (1 / (k n : ℝ)) * log (binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) /
          reversePenalty (1 - 2 * η) * ((n.choose (k n) : ℝ) / F n (k n) (b n))))
      atTop (nhds (2 * log (1 / muOfDelta δ))) ∧
    Tendsto (fun n =>
        (1 / (k n : ℝ)) * log (8 * log (3 * ((n.choose (k n) : ℝ) - 1)) / (1 - 2 * η) ^ 2 *
          ((n.choose (k n) : ℝ) / F n (k n) (b n))))
      atTop (nhds (2 * log (1 / muOfDelta δ))) := by
  have hbase := linear_rate_F_asymp hδ0 hδ1 b k hvalid hb_rate hk_inf hk_o
  have hμ := muOfDelta_mem_Ioo hδ0 hδ1
  have hneg : Tendsto (fun n => (1 / (k n : ℝ)) * log ((n.choose (k n) : ℝ) / F n (k n) (b n)))
      atTop (nhds (2 * log (1 / muOfDelta δ))) := by
    have h1 := hbase.neg
    have hlim : -(2 * log (muOfDelta δ)) = 2 * log (1 / muOfDelta δ) := by
      rw [one_div, Real.log_inv]; ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [hvalid] with n hn
    have hN : (0 : ℝ) < n.choose (k n) := by exact_mod_cast Nat.choose_pos hn.2.1.le
    have hF : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
    rw [Real.log_div hF.ne' hN.ne', Real.log_div hN.ne' hF.ne']; ring
  have hρ : 1 - 2 * η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
  have hpen_pos : 0 < reversePenalty (1 - 2 * η) := reversePenalty_pos hρ
  have hN_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n.choose (k n) := by
    filter_upwards [hvalid, eventually_ge_atTop 2] with n hn hn2
    rcases n with _ | m
    · omega
    · rcases hk : k (m + 1) with _ | r
      · omega
      · rw [Nat.choose_succ_succ]
        have h1 : 1 ≤ m.choose r := Nat.choose_pos (by omega)
        have h2 : 1 ≤ m.choose r.succ := Nat.choose_pos (by omega)
        omega
  constructor
  · have hpref : Tendsto (fun n => (1 / (k n : ℝ)) *
        log (binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) / reversePenalty (1 - 2 * η)))
        atTop (nhds 0) := by
      have hlo : Tendsto (fun n => log (0.0588 / reversePenalty (1 - 2 * η)) / (k n : ℝ))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hk_inf
      have hhi : Tendsto (fun n => log (log 3 / reversePenalty (1 - 2 * η)) / (k n : ℝ))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hk_inf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hvalid, hN_ge2] with n hn hN2
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have hd_gt : (0.0588 : ℝ) < binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) :=
          reverseGuessing_two_gt.trans_le (reverseGuessing_ge_two hN2R)
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hd_gt.le hpen_pos.le)) (Nat.cast_nonneg _)
      · filter_upwards [hvalid, hN_ge2] with n hn hN2
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have hd_pos : 0 < binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) :=
          (by norm_num : (0 : ℝ) < 0.0588).trans (reverseGuessing_two_gt.trans_le (reverseGuessing_ge_two hN2R))
        have hd_le : binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) ≤ log 3 := by
          unfold binaryDivergence
          have hNpos : (0 : ℝ) < n.choose (k n) := by linarith
          have h1 : (1 / (n.choose (k n) : ℝ)) / (2 / 3 : ℝ) ≤ 1 := by
            rw [div_le_one (by norm_num), div_le_iff₀ hNpos]; linarith
          have h2 : (1 - 1 / (n.choose (k n) : ℝ)) / (1 - 2 / 3 : ℝ) ≤ 3 := by
            rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, div_le_iff₀ (by norm_num)]
            have : 0 ≤ 1 / (n.choose (k n) : ℝ) := by positivity
            linarith
          have hlog1 := Real.log_nonpos (by positivity) h1
          have hlog2' := Real.log_le_log (by
            have : 1 / (n.choose (k n) : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hNpos (by norm_num)).2 (by linarith)
            exact div_pos (by linarith) (by norm_num)) h2
          have h1m_le1 : 1 - 1 / (n.choose (k n) : ℝ) ≤ 1 := by linarith [show 0 ≤ 1 / (n.choose (k n) : ℝ) by positivity]
          have h1m_nn : 0 ≤ 1 - 1 / (n.choose (k n) : ℝ) := by
            have : 1 / (n.choose (k n) : ℝ) ≤ 1 := (div_le_one hNpos).2 (by linarith); linarith
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / (n.choose (k n) : ℝ)) hlog1,
            Real.log_pos (by norm_num : (1 : ℝ) < 3)]
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos hd_pos hpen_pos) (div_le_div_of_nonneg_right hd_le hpen_pos.le)) (Nat.cast_nonneg _)
    have hsum := hpref.add hneg
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hvalid, hN_ge2] with n hn hN2
    have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
    have hd_pos : 0 < binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) :=
      (by norm_num : (0 : ℝ) < 0.0588).trans (reverseGuessing_two_gt.trans_le (reverseGuessing_ge_two hN2R))
    have hF : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
    rw [Real.log_mul (div_pos hd_pos hpen_pos).ne' (div_pos (by linarith) hF).ne', mul_add]
  · have hpref : Tendsto (fun n => (1 / (k n : ℝ)) *
        log (8 * log (3 * ((n.choose (k n) : ℝ) - 1)) / (1 - 2 * η) ^ 2)) atTop (nhds 0) := by
      have hlo : Tendsto (fun n => log (8 * log 3 / (1 - 2 * η) ^ 2) / (k n : ℝ))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hk_inf
      have hhi : Tendsto (fun n =>
          (log (16 / (1 - 2 * η) ^ 2) + log (k n : ℝ) + log (log (n : ℝ))) / (k n : ℝ))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n => log (16 / (1 - 2 * η) ^ 2) / (k n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hk_inf
        have h2 : Tendsto (fun n => log (k n : ℝ) / (k n : ℝ)) atTop (nhds 0) := by
          have h0 : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          exact h0.comp hk_inf
        simpa [add_div] using (h1.add h2).add hk_loglog
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hvalid, hN_ge2] with n hn hN2
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have h1 : log 3 ≤ log (3 * ((n.choose (k n) : ℝ) - 1)) := Real.log_le_log (by norm_num) (by linarith)
        rw [one_div_mul_eq_div]
        have hden : 0 < (1 - 2 * η) ^ 2 := pow_pos hρ.1 2
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hden)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hden.le))
          (Nat.cast_nonneg _)
      · filter_upwards [hvalid, hN_ge2, eventually_ge_atTop 3] with n hn hN2 hn3
        have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
        have hN_le : (n.choose (k n) : ℝ) ≤ (n : ℝ) ^ k n := by
          exact_mod_cast (Nat.descFactorial_le_pow n (k n) |> le_trans (by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))
        have hlog_le : log (3 * ((n.choose (k n) : ℝ) - 1)) ≤ 2 * ((k n : ℝ) * log (n : ℝ)) := by
          have h1 : 3 * ((n.choose (k n) : ℝ) - 1) ≤ 3 * (n : ℝ) ^ k n := by linarith
          have h2 := Real.log_le_log (by linarith) h1
          have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k n := pow_pos (by exact_mod_cast (by omega : 0 < n)) _
          conv_rhs at h2 => rw [Real.log_mul (by norm_num) hn_pow_pos.ne', Real.log_pow]
          have h3 : log 3 ≤ (k n : ℝ) * log (n : ℝ) := by
            have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hn3 : (3 : ℝ) ≤ n)
            have hk1 : (1 : ℝ) ≤ k n := by exact_mod_cast hn.1
            nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
          linarith
        have hpos_l : 0 < log (3 * ((n.choose (k n) : ℝ) - 1)) := Real.log_pos (by linarith)
        have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hk_pos : (0 : ℝ) < k n := by exact_mod_cast (show 0 < k n by omega)
        have hden : 0 < (1 - 2 * η) ^ 2 := pow_pos hρ.1 2
        have hlog_prod : log (16 / (1 - 2 * η) ^ 2 * ((k n : ℝ) * log (n : ℝ))) =
            log (16 / (1 - 2 * η) ^ 2) + log (k n : ℝ) + log (log (n : ℝ)) := by
          rw [Real.log_mul (div_pos (by norm_num) hden).ne' (mul_pos hk_pos hlogn_pos).ne',
            Real.log_mul hk_pos.ne' hlogn_pos.ne']
          ring
        rw [one_div_mul_eq_div, ← hlog_prod]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (mul_pos (by norm_num) hpos_l) hden) (by
            have hmul : 8 * log (3 * ((n.choose (k n) : ℝ) - 1)) / (1 - 2 * η) ^ 2 ≤
                16 / (1 - 2 * η) ^ 2 * ((k n : ℝ) * log (n : ℝ)) := by
              have h1 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 8)) hden.le
              have heq : 8 * (2 * ((k n : ℝ) * log (n : ℝ))) / (1 - 2 * η) ^ 2 =
                  16 / (1 - 2 * η) ^ 2 * ((k n : ℝ) * log (n : ℝ)) := by ring
              linarith
            exact hmul)) (Nat.cast_nonneg _)
    have hsum := hpref.add hneg
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hvalid, hN_ge2] with n hn hN2
    have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
    have hpos_l : 0 < log (3 * ((n.choose (k n) : ℝ) - 1)) := Real.log_pos (by linarith)
    have hF : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2)
    rw [Real.log_mul (div_pos (by positivity) (pow_pos hρ.1 2)).ne' (div_pos (by linarith) hF).ne', mul_add]

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
