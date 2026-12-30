import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Energy

/-! The dense-regime lower bound of Theorem 1(a). -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-! ### Elementary estimates -/

/-- Lipschitz bound for the log-odds on a good stage. -/
theorem abs_logOdds_sub_le {p q : ℝ} (hp : 0 < p) (hhalf : p ≤ 1 / 2) (hq : |q - p| ≤ p / 2) :
    |logOdds q - logOdds p| ≤ 8 / (3 * p) * |q - p| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hq
  have hconv := (convex_Icc (p / 2) (3 * p / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logOdds) (f' := fun t => 1 / (t * (1 - t))) (C := 8 / (3 * p)) (x := p) (y := q)
    (fun t ht => (logOdds_hasDerivAt (x := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
    (fun t ht => by
      have h3 : 0 < t := by linarith [ht.1]
      have h4 : 0 < 1 - t := by linarith [ht.2]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_nonneg.mpr ht.1) (show 0 ≤ 1 - 2 * p by linarith),
        mul_nonneg hp.le (show 0 ≤ 1 - 2 * p by linarith)])
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  simpa [Real.norm_eq_abs] using hconv

theorem dictatorConstant_le_add {p q : ℝ} (hp : 0 < p) (hhalf : p ≤ 1 / 2) (hq : |q - p| ≤ p / 2) :
    dictatorConstant p ≤ dictatorConstant q + 32 / 3 * (|q - p| / p) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hq
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have hq' : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hl := abs_log_dictatorConstant_sub_le hp' hq'
  have hd := abs_logOdds_sub_le hp hhalf hq
  rw [abs_sub_comm] at hd
  have c1 := one_le_dictatorConstant hp'
  have c2 := one_le_dictatorConstant hq'
  have c3 := dictatorConstant_le_two hp'
  have h3 := one_sub_inv_le_log_of_pos (show 0 < dictatorConstant p / dictatorConstant q by positivity)
  rw [log_div (by positivity) (by positivity), inv_div] at h3
  have h4 := le_abs_self (log (dictatorConstant p) - log (dictatorConstant q))
  have h5 : 1 - dictatorConstant q / dictatorConstant p ≤ 2 * (8 / (3 * p) * |q - p|) := by
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ dictatorConstant p by linarith)
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)] at h6
  have h7 : dictatorConstant p * (2 * (8 / (3 * p) * |q - p|)) ≤
      2 * (2 * (8 / (3 * p) * |q - p|)) :=
    mul_le_mul_of_nonneg_right c3 (by positivity)
  have h8 : 2 * (2 * (8 / (3 * p) * |q - p|)) = 32 / 3 * (|q - p| / p) := by field_simp; ring
  linarith

theorem half_add_log_le_sqrt {x : ℝ} (hx : 1 ≤ x) : 1 / 2 + log x ≤ √x := by
  have hs : 0 < √x := sqrt_pos.mpr (by linarith)
  have h1 : log x = 2 * log (√x) := by rw [log_sqrt (by linarith)]; ring
  have h2 := log_le_sub_one_of_pos (show 0 < √x / 2 by positivity)
  rw [log_div hs.ne' (by norm_num)] at h2
  linarith [log_two_bounds.2]

theorem sum_inv_sqrt_le (n : ℕ) (hn : 1 ≤ n) : ∑ m ∈ Icc 2 n, 1 / √(m : ℝ) ≤ 2 * √n - 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : 0 < √((n + 1 : ℕ) : ℝ) := sqrt_pos.mpr (by positivity)
    have h2 : 0 < √(n : ℝ) := sqrt_pos.mpr (by exact_mod_cast hn)
    have h3 : √((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by rw [sq_sqrt (by positivity)]; push_cast; ring
    have h4 : √(n : ℝ) ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
    have h5 : 1 / √((n + 1 : ℕ) : ℝ) ≤ 2 * (√((n + 1 : ℕ) : ℝ) - √(n : ℝ)) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((n + 1 : ℕ) : ℝ) - √(n : ℝ))]
    linarith

theorem sum_large_inv_le {n k : ℕ} (hn : 0 < n) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ (Icc 2 N).filter (fun m => ¬ m * k < n), 1 / (m : ℝ) ≤
      if N * k < n then 0 else 1 / 2 + log ((N : ℝ) * k / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [show Icc 2 1 = (∅ : Finset ℕ) from rfl, Finset.filter_empty, Finset.sum_empty]
    split_ifs with h
    · exact le_rfl
    · have : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) * k / n := by
        rw [le_div_iff₀ hn']; push_neg at h; exact_mod_cast (by omega : 1 * n ≤ 1 * k)
      linarith [log_nonneg this]
  | succ N hN ih =>
    have hins : Icc 2 (N + 1) = insert (N + 1) (Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.filter_insert]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    by_cases h1 : (N + 1) * k < n
    · have h2 : N * k < n := lt_of_le_of_lt (Nat.mul_le_mul_right k (by omega)) h1
      simp only [h1, h2, not_true_eq_false, if_false, if_true] at ih ⊢
      exact ih
    · simp only [h1, not_false_eq_true, if_true, if_false]
      rw [Finset.sum_insert (by simp)]
      have h1' : (n : ℝ) ≤ ((N : ℝ) + 1) * k := by exact_mod_cast not_lt.mp h1
      have hk0 : (0 : ℝ) < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1; omega
        · exact_mod_cast h
      push_cast
      by_cases h2 : N * k < n
      · rw [if_pos h2] at ih
        have h3 : 0 ≤ log (((N : ℝ) + 1) * k / n) := log_nonneg ((one_le_div hn').mpr h1')
        have h4 : 1 / ((N : ℝ) + 1) ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        linarith
      · rw [if_neg h2] at ih
        have h3 := one_sub_inv_le_log_of_pos (show 0 < ((N : ℝ) + 1) / N by positivity)
        have h4 : 1 - (((N : ℝ) + 1) / N)⁻¹ = 1 / ((N : ℝ) + 1) := by field_simp; ring
        have h5 : log (((N : ℝ) + 1) * k / n) = log (((N : ℝ) + 1) / N) + log ((N : ℝ) * k / n) := by
          rw [← log_mul (by positivity) (by positivity)]
          congr 1; field_simp
        linarith

/-! ### One stage -/

section stage
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The stagewise inequality, valid on good, bad and forced stages. -/
theorem stage_inequality {p : ℝ} (hp : 0 < p) (hhalf : p ≤ 1 / 2) (hm : 2 ≤ Fintype.card ι)
    (P : ProbDist (SliceOn ι k)) (hP : ∀ s, 0 < P.pmf s) :
    dictatorConstant p * (marginalKL P / Fintype.card ι) ≤
      swapEnergy P / Fintype.card ι +
        32 / 3 * (|(k : ℝ) / Fintype.card ι - p| / p * (marginalKL P / Fintype.card ι)) +
        136 / (Fintype.card ι * p) * (marginalKL P / Fintype.card ι) +
        272 * √(covEnergy P * (marginalKL P / Fintype.card ι / p)) := by
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hA := marginalKL_nonneg' P hP
  have hI := swapEnergy_nonneg P hP
  have hT := covEnergy_nonneg P
  set q : ℝ := (k : ℝ) / m with hqdef
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have hc2 := dictatorConstant_le_two hp'
  by_cases hbad : p / 2 < |q - p|
  · have h1 : 1 / 2 ≤ |q - p| / p := by rw [le_div_iff₀ hp]; linarith
    have h2 : dictatorConstant p * (marginalKL P / m) ≤
        32 / 3 * (|q - p| / p * (marginalKL P / m)) := by
      have : 0 ≤ marginalKL P / m := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 this, mul_le_mul_of_nonneg_right hc2 this]
    have h3 : 0 ≤ swapEnergy P / m := by positivity
    have h4 : 0 ≤ 136 / (m * p) * (marginalKL P / m) := by positivity
    have h5 : 0 ≤ 272 * √(covEnergy P * (marginalKL P / m / p)) := by positivity
    linarith
  push Not at hbad
  by_cases hf : k = 0 ∨ k = Fintype.card ι
  · rw [marginalKL_forced P hf]
    simp only [zero_div, mul_zero, add_zero, sqrt_zero]
    positivity
  push Not at hf
  have hk : 0 < k := Nat.pos_of_ne_zero hf.1
  have hkn : k < Fintype.card ι := lt_of_le_of_ne (slice_le_card P) hf.2
  have hloc := local_slice_inequality_on hm hk hkn P hP
  rw [← hmdef, ← hqdef] at hloc
  obtain ⟨g1, g2⟩ := abs_le.mp hbad
  have hqt : p / 2 ≤ min q (1 - q) := le_min (by linarith) (by linarith)
  have hqt0 : 0 < min q (1 - q) := by linarith
  have hc := dictatorConstant_le_add hp hhalf hbad
  have t1 : 68 * marginalKL P / (m * min q (1 - q)) ≤ 136 * marginalKL P / (m * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hm0.le hA, mul_nonneg (mul_nonneg hm0.le hA) (sub_nonneg.mpr hqt)]
  have t2 : 136 * √2 * √(m * marginalKL P * covEnergy P / min q (1 - q)) ≤
      m * (272 * √(covEnergy P * (marginalKL P / m / p))) := by
    have e1 : m * marginalKL P * covEnergy P / min q (1 - q) ≤
        2 * (m ^ 2 * (covEnergy P * (marginalKL P / m / p))) := by
      have : 2 * (m ^ 2 * (covEnergy P * (marginalKL P / m / p))) =
          m * marginalKL P * covEnergy P / (p / 2) := by field_simp
      rw [this]
      gcongr
    have e2 := sqrt_le_sqrt e1
    rw [sqrt_mul (by norm_num), sqrt_mul (by positivity), sqrt_sq hm0.le] at e2
    have e3 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    calc _ ≤ 136 * √2 * (√2 * (m * √(covEnergy P * (marginalKL P / m / p)))) := by gcongr
      _ = 136 * (√2 * √2) * (m * √(covEnergy P * (marginalKL P / m / p))) := by ring
      _ = _ := by rw [e3]; ring
  have hmain : dictatorConstant p * marginalKL P ≤ swapEnergy P +
      32 / 3 * (|q - p| / p) * marginalKL P + 136 * marginalKL P / (m * p) +
      m * (272 * √(covEnergy P * (marginalKL P / m / p))) := by
    have := mul_le_mul_of_nonneg_right hc hA
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain hm0.le
  have e1 : dictatorConstant p * marginalKL P / m = dictatorConstant p * (marginalKL P / m) := by
    ring
  have e2 : (swapEnergy P + 32 / 3 * (|q - p| / p) * marginalKL P +
      136 * marginalKL P / (m * p) + m * (272 * √(covEnergy P * (marginalKL P / m / p)))) / m =
      swapEnergy P / m + 32 / 3 * (|q - p| / p * (marginalKL P / m)) +
        136 / (m * p) * (marginalKL P / m) +
        272 * √(covEnergy P * (marginalKL P / m / p)) := by
    generalize √(covEnergy P * (marginalKL P / m / p)) = R
    field_simp
  rwa [e1, e2] at hdiv

/-! ### Summation over the stages -/

variable {P : ProbDist (SliceOn ι k)} (hP : ∀ s, 0 < P.pmf s)
include hP

theorem hyp_deviation (hk : 0 < k) (hhalf : 2 * k ≤ Fintype.card ι) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card ι) (hlarge : Fintype.card ι ≤ m * k) :
    hypExp (k - 1) (Fintype.card ι - k - 1) (m - 2)
      (fun h => |((1 + h : ℕ) : ℝ) / m - (k : ℝ) / Fintype.card ι|) ≤
        2 * √((m : ℝ) * ((k : ℝ) / Fintype.card ι)) / m := by
  have _ := hP
  set n := Fintype.card ι with hn
  set p : ℝ := (k : ℝ) / n with hpdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmp : 1 ≤ (m : ℝ) * p := by
    rw [hpdef, ← mul_div_assoc, le_div_iff₀ hn0, one_mul]; exact_mod_cast hlarge
  have e (h : ℕ) : |((1 + h : ℕ) : ℝ) / m - p| = 1 / (m : ℝ) * |(h : ℝ) - (m * p - 1)| := by
    rw [show ((1 + h : ℕ) : ℝ) / m - p = 1 / (m : ℝ) * ((h : ℝ) - (m * p - 1)) by
      push_cast; field_simp; ring, abs_mul, abs_of_pos (show 0 < 1 / (m : ℝ) by positivity)]
  simp_rw [e]
  rw [hypExp_const_mul]
  have h1 := hypExp_abs_sub_le (a := k - 1) (b := n - k - 1) (q := m - 2) (by omega) (m * p - 1)
  have hcast : (((m - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) / (((k - 1 : ℕ) : ℝ) + ((n - k - 1 : ℕ) : ℝ))) =
      ((m : ℝ) - 2) * ((k : ℝ) - 1) / ((n : ℝ) - 2) := by
    rw [← Nat.cast_add, show k - 1 + (n - k - 1) = n - 2 by omega]
    push_cast [Nat.cast_sub hm, Nat.cast_sub (show 1 ≤ k from hk), Nat.cast_sub (show 2 ≤ n by omega)]
    ring
  rw [hcast] at h1
  have h2 : |((m : ℝ) - 2) * ((k : ℝ) - 1) / ((n : ℝ) - 2) - (m * p - 1)| ≤ 1 ∧
      ((m : ℝ) - 2) * ((k : ℝ) - 1) / ((n : ℝ) - 2) ≤ m * p := by
    rcases (show n = 2 ∨ 3 ≤ n by omega) with h | h
    · have hk1 : k = 1 := by omega
      have hm2 : m = 2 := by omega
      rw [hpdef, h, hk1, hm2]; norm_num
    · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
      have h4 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hhalf' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hhalf
      have e1 : ((m : ℝ) - 2) * ((k : ℝ) - 1) / ((n : ℝ) - 2) - (m * p - 1) =
          (((n : ℝ) - 2 * k) / n) * (((n : ℝ) - m) / ((n : ℝ) - 2)) := by
        rw [hpdef]; field_simp; ring
      have a1 : 0 ≤ ((n : ℝ) - 2 * k) / n := div_nonneg (by linarith) hn0.le
      have a2 : ((n : ℝ) - 2 * k) / n ≤ 1 := (div_le_one hn0).mpr (by linarith)
      have a3 : 0 ≤ ((n : ℝ) - m) / ((n : ℝ) - 2) := div_nonneg (by linarith) h4.le
      have a4 : ((n : ℝ) - m) / ((n : ℝ) - 2) ≤ 1 := (div_le_one h4).mpr (by linarith)
      constructor
      · rw [e1, abs_of_nonneg (mul_nonneg a1 a3)]
        exact mul_le_one₀ a2 a3 a4
      · rw [hpdef, ← mul_div_assoc, div_le_div_iff₀ h4 hn0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr hhalf'),
          mul_nonneg (show (0 : ℝ) ≤ n by linarith) (sub_nonneg.mpr hk1),
          mul_nonneg hm0.le (sub_nonneg.mpr hhalf')]
  have h5 : (1 : ℝ) ≤ √((m : ℝ) * p) := by rw [← sqrt_one]; exact sqrt_le_sqrt hmp
  have h6 := sqrt_le_sqrt h2.2
  rw [div_mul_eq_mul_div, one_mul]
  gcongr
  linarith [h2.1]

/-- The dense lower bound with its explicit constant. -/
theorem dense_bound [Nonempty (SliceOn ι k)] (hk : 0 < k) (hhalf : 2 * k ≤ Fintype.card ι) :
    dictatorConstant ((k : ℝ) / Fintype.card ι) * klNats P uniformSlice ≤
      (1 + (4 + 256 / 3 + 272 + 272 * √2) / √k) * swapEnergy P := by
  set n := Fintype.card ι with hn
  set p : ℝ := (k : ℝ) / n with hpdef
  have hn2 : 2 ≤ n := by omega
  have hkn : k < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : 0 < p := by positivity
  have hp2 : p ≤ 1 / 2 := by
    rw [hpdef, div_le_div_iff₀ hn0 (by norm_num)]
    have : 2 * (k : ℝ) ≤ n := by exact_mod_cast hhalf
    linarith
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hc2 := dictatorConstant_le_two hp'
  have hc1 := one_le_dictatorConstant hp'
  have hI := swapEnergy_nonneg P hP
  have hnp : (n : ℝ) * p = k := by rw [hpdef]; field_simp
  set I := swapEnergy P with hIdef
  have hsk : 0 < √(k : ℝ) := sqrt_pos.mpr hk0
  have hsk1 : 1 ≤ √(k : ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt hk1
  have hsksq : √(k : ℝ) * √(k : ℝ) = k := mul_self_sqrt hk0.le
  let EA : ℕ → ℝ := fun m => stageExp P m fun U S => marginalKL (condLaw P hP U S) / m
  let ET : ℕ → ℝ := fun m => stageExp P m fun U S => covEnergy (condLaw P hP U S)
  have hEA : ∀ m ∈ Icc 2 n, EA m ≤ 2 * I / n := fun m hm =>
    stage_marginalKL_le' hP hk hkn (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hET0 : ∀ m, 0 ≤ ET m := fun m => stageExp_nonneg P m fun U _ S => covEnergy_nonneg _
  -- small stages
  have hsmall : ∑ m ∈ (Icc 2 n).filter (fun m => m * k < n), dictatorConstant p * EA m ≤
      4 * I / √k := by
    have h1 : ∑ m ∈ (Icc 2 n).filter (fun m => m * k < n), dictatorConstant p * EA m ≤
        ((Icc 2 n).filter (fun m => m * k < n)).card • (4 * I / n) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
      have h2 := hEA m (Finset.mem_filter.mp hm).1
      calc _ ≤ 2 * (2 * I / n) := mul_le_mul hc2 h2
            (stageExp_nonneg P m fun U _ S =>
              div_nonneg (marginalKL_nonneg' _ (condLaw_pos hP U S)) (Nat.cast_nonneg m)) (by norm_num)
        _ = _ := by ring
    have hcard : (((Icc 2 n).filter (fun m => m * k < n)).card : ℝ) ≤ (n : ℝ) / k := by
      have h2 : (Icc 2 n).filter (fun m => m * k < n) ⊆ Icc 1 (n / k) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        exact ⟨by omega, (Nat.le_div_iff_mul_le hk).mpr hm.2.le⟩
      have h3 := Finset.card_le_card h2
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h3
      exact (Nat.cast_le.mpr h3).trans Nat.cast_div_le
    rw [nsmul_eq_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    have : (n : ℝ) / k * (4 * I / n) = 4 * I / k := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_left (by positivity) hsk
    nlinarith
  -- large stages
  have hlarge : ∀ m ∈ (Icc 2 n).filter (fun m => ¬ m * k < n), dictatorConstant p * EA m ≤
      I / ((n : ℝ) - 1) + 128 / 3 * I / (n * √p) * (1 / √(m : ℝ)) + 272 * I / k * (1 / m) +
        272 * ((√(2 * n / p) * ET m + (1 / √(2 * n / p)) * (EA m / p)) / 2) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm2', hmn⟩ := Finset.mem_Icc.mp hm1
    push Not at hm2
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm2'
    have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) < m := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    set lam : ℝ := √(2 * n / p) with hlam
    have hlam0 : 0 < lam := sqrt_pos.mpr (by positivity)
    have hstage : dictatorConstant p * EA m ≤ stageExp P m fun U S =>
        (1 / (m : ℝ)) * swapEnergy (condLaw P hP U S) +
        ((64 / 3) / (m * p) * (swapEnergy (condLaw P hP U S) *
          |((S.val ∩ U).card : ℝ) / m - p|) +
        (136 / (m * p) * (marginalKL (condLaw P hP U S) / m) +
        (136 * lam * covEnergy (condLaw P hP U S) +
          136 / (lam * p) * (marginalKL (condLaw P hP U S) / m)))) := by
      rw [← stageExp_const_mul]
      refine stageExp_mono P m fun U hU S => ?_
      have h1 := stage_inequality hp0 hp2 (by rw [Fintype.card_coe, hU]; exact hm2')
        (condLaw P hP U S) (condLaw_pos hP U S)
      rw [Fintype.card_coe, hU] at h1
      have hA := marginalKL_nonneg' _ (condLaw_pos hP U S)
      have hA2 := marginalKL_le_two_swapEnergy' _ (condLaw_pos hP U S)
      have hT := covEnergy_nonneg (condLaw P hP U S)
      have h2 : 32 / 3 * (|((S.val ∩ U).card : ℝ) / m - p| / p *
          (marginalKL (condLaw P hP U S) / m)) ≤
          (64 / 3) / (m * p) * (swapEnergy (condLaw P hP U S) *
            |((S.val ∩ U).card : ℝ) / m - p|) := by
        calc _ = 32 / 3 / (m * p) * |((S.val ∩ U).card : ℝ) / m - p| *
              marginalKL (condLaw P hP U S) := by field_simp
          _ ≤ 32 / 3 / (m * p) * |((S.val ∩ U).card : ℝ) / m - p| *
              (2 * swapEnergy (condLaw P hP U S)) := by gcongr
          _ = _ := by ring
      have h3 : 272 * √(covEnergy (condLaw P hP U S) * (marginalKL (condLaw P hP U S) / m / p)) ≤
          136 * lam * covEnergy (condLaw P hP U S) +
            136 / (lam * p) * (marginalKL (condLaw P hP U S) / m) := by
        set a := covEnergy (condLaw P hP U S)
        set b := marginalKL (condLaw P hP U S) / m / p with hb
        have hb0 : 0 ≤ b := by positivity
        have h4 : √(a * b) ≤ (lam * a + b / lam) / 2 := by
          apply sqrt_le_iff.mpr
          constructor
          · positivity
          · have : a * b = (lam * a) * (b / lam) := by field_simp
            rw [this]
            nlinarith [sq_nonneg (lam * a - b / lam)]
        have h5 : 136 / (lam * p) * (marginalKL (condLaw P hP U S) / m) = 136 * (b / lam) := by
          rw [hb]; field_simp
        rw [h5]; linarith
      have h4 : swapEnergy (condLaw P hP U S) / m = 1 / (m : ℝ) * swapEnergy (condLaw P hP U S) := by
        ring
      rw [h4] at h1
      linarith
    rw [stageExp_add, stageExp_add, stageExp_add, stageExp_add, stageExp_const_mul,
      stageExp_const_mul, stageExp_const_mul, stageExp_const_mul, stageExp_const_mul,
      stage_energy hP hk hkn hm2' hmn,
      energy_reweight hP hk hkn hm2' hmn (fun r => |(r : ℝ) / m - p|)] at hstage
    have hdev := hyp_deviation hP hk hhalf hm2' hmn hm2
    rw [← hn, ← hpdef] at hdev
    have hfrac : ((m : ℝ) - 1) / (m * ((n : ℝ) - 1)) ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have t1 : 1 / (m : ℝ) * (((m : ℝ) - 1) / ((n : ℝ) - 1) * I) ≤ I / ((n : ℝ) - 1) := by
      have : 1 / (m : ℝ) * (((m : ℝ) - 1) / ((n : ℝ) - 1) * I) =
          (((m : ℝ) - 1) / m) * (I / ((n : ℝ) - 1)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hm0).mpr (by linarith))
    have t2 : 64 / 3 / ((m : ℝ) * p) * (((m : ℝ) - 1) / ((n : ℝ) - 1) * I *
        hypExp (k - 1) (n - k - 1) (m - 2) (fun h => |((1 + h : ℕ) : ℝ) / m - p|)) ≤
        128 / 3 * I / (n * √p) * (1 / √(m : ℝ)) := by
      have hsm : 0 < √(m : ℝ) := sqrt_pos.mpr hm0
      have hsp : 0 < √p := sqrt_pos.mpr hp0
      have es : √((m : ℝ) * p) = √(m : ℝ) * √p := sqrt_mul hm0.le p
      have hm1' : 0 ≤ (m : ℝ) - 1 := by linarith
      calc _ ≤ 64 / 3 / ((m : ℝ) * p) * (((m : ℝ) - 1) / ((n : ℝ) - 1) * I *
            (2 * √((m : ℝ) * p) / m)) := by gcongr
        _ = 128 / 3 * I * (((m : ℝ) - 1) / (m * ((n : ℝ) - 1))) * (√((m : ℝ) * p) / (m * p)) := by
            field_simp; ring
        _ ≤ 128 / 3 * I * (1 / n) * (√((m : ℝ) * p) / (m * p)) := by gcongr
        _ = _ := by
            have e5 : √(m : ℝ) * √p / (m * p) = 1 / (√(m : ℝ) * √p) := by
              rw [div_eq_div_iff (by positivity) (by positivity)]
              linear_combination (√p * √p) * mul_self_sqrt hm0.le + (m : ℝ) * mul_self_sqrt hp0.le
            rw [es, e5]
            field_simp
    have hEAm := hEA m hm1
    have t3 : 136 / ((m : ℝ) * p) * EA m ≤ 272 * I / k * (1 / m) := by
      calc _ ≤ 136 / ((m : ℝ) * p) * (2 * I / n) := by gcongr
        _ = _ := by rw [← hnp]; field_simp; ring
    have t4 : 136 * lam * ET m + 136 / (lam * p) * EA m =
        272 * ((lam * ET m + (1 / lam) * (EA m / p)) / 2) := by field_simp; ring
    change _ ≤ 1 / (m : ℝ) * (((m : ℝ) - 1) / ((n : ℝ) - 1) * I) +
      (64 / 3 / ((m : ℝ) * p) * (((m : ℝ) - 1) / ((n : ℝ) - 1) * I *
        hypExp (k - 1) (n - k - 1) (m - 2) (fun h => |((1 + h : ℕ) : ℝ) / m - p|)) +
      (136 / ((m : ℝ) * p) * EA m + (136 * lam * ET m + 136 / (lam * p) * EA m))) at hstage
    linarith
  have hchain : klNats P uniformSlice = ∑ m ∈ Icc 2 n, EA m := kl_chain_rule hP (by omega)
  rw [hchain, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun m => m * k < n)]
  have hsum := Finset.sum_le_sum hlarge
  set F := (Icc 2 n).filter (fun m => ¬ m * k < n) with hF
  have hFsub : F ⊆ Icc 2 n := Finset.filter_subset _ _
  have e1 : ∑ _m ∈ F, I / ((n : ℝ) - 1) = (F.card : ℝ) * (I / ((n : ℝ) - 1)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have e4 : ∑ m ∈ F, 272 * ((√(2 * n / p) * ET m + (1 / √(2 * n / p)) * (EA m / p)) / 2) =
      272 * ((√(2 * n / p) * ∑ m ∈ F, ET m +
        1 / √(2 * n / p) * ((∑ m ∈ F, EA m) / p)) / 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e4, e1,
    ← Finset.mul_sum (f := fun m : ℕ => 1 / √(m : ℝ)),
    ← Finset.mul_sum (f := fun m : ℕ => 1 / (m : ℝ))] at hsum
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hcardI : ((Icc 2 n).card : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.card_Icc, show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega)]; simp
  have s1 : (F.card : ℝ) * (I / ((n : ℝ) - 1)) ≤ I := by
    have : (F.card : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← hcardI]; exact_mod_cast Finset.card_le_card hFsub
    calc _ ≤ ((n : ℝ) - 1) * (I / ((n : ℝ) - 1)) := by gcongr
      _ = I := by field_simp
  have s2 : 128 / 3 * I / (n * √p) * ∑ m ∈ F, 1 / √(m : ℝ) ≤ 256 / 3 * I / √k := by
    have h1 : ∑ m ∈ F, 1 / √(m : ℝ) ≤ 2 * √n := by
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hFsub
        (f := fun m : ℕ => 1 / √(m : ℝ)) fun m _ _ => by positivity
      linarith [sum_inv_sqrt_le n (by omega)]
    have h3 : √(k : ℝ) = √n * √p := by rw [← sqrt_mul hn0.le, hnp]
    have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn0
    have hsp : 0 < √p := sqrt_pos.mpr hp0
    calc _ ≤ 128 / 3 * I / (n * √p) * (2 * √n) := by gcongr
      _ = _ := by
        rw [h3]
        nth_rewrite 1 [← mul_self_sqrt hn0.le]
        field_simp; ring
  have s3 : 272 * I / k * ∑ m ∈ F, 1 / (m : ℝ) ≤ 272 * I / √k := by
    have h1 := sum_large_inv_le (n := n) (k := k) (by omega) n (by omega)
    rw [ite_eq_right (by nlinarith)] at h1
    have h2 : (n : ℝ) * k / n = k := by field_simp
    rw [h2] at h1
    have h3 := h1.trans (half_add_log_le_sqrt hk1)
    calc _ ≤ 272 * I / k * √k := by gcongr
      _ = _ := by nth_rewrite 1 [← hsksq]; field_simp
  have s4 : 272 * ((√(2 * n / p) * ∑ m ∈ F, ET m +
      1 / √(2 * n / p) * ((∑ m ∈ F, EA m) / p)) / 2) ≤ 272 * √2 * I / √k := by
    have h1 : ∑ m ∈ F, ET m ≤ I / n :=
      (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun m _ _ => hET0 m).trans
        (sum_stage_cov_le hP hk hkn)
    have h2 : ∑ m ∈ F, EA m ≤ 2 * I := by
      have h3 := Finset.sum_le_card_nsmul F EA (2 * I / n) fun m hm => hEA m (hFsub hm)
      rw [nsmul_eq_mul] at h3
      have h4 : (F.card : ℝ) ≤ n := by
        have : (F.card : ℝ) ≤ (n : ℝ) - 1 := by
          rw [← hcardI]; exact_mod_cast Finset.card_le_card hFsub
        linarith
      calc _ ≤ (n : ℝ) * (2 * I / n) := h3.trans (by gcongr)
        _ = _ := by field_simp
    have hs2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
    have h2s : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
    have hlam : √(2 * n / p) = √2 * n / √k := by
      rw [eq_div_iff hsk.ne', ← sqrt_mul (by positivity)]
      have : 2 * (n : ℝ) / p * k = 2 * n ^ 2 := by rw [← hnp]; field_simp
      rw [this, sqrt_mul (by norm_num), sqrt_sq hn0.le]
    rw [hlam]
    calc _ ≤ 272 * ((√2 * n / √k * (I / n) + 1 / (√2 * n / √k) * (2 * I / p)) / 2) := by gcongr
      _ = _ := by
        have h5 : 1 / (√2 * n / √k) * (2 * I / p) = √2 * I / √k := by
          have : p = √k * √k / n := by rw [hsksq]
          rw [this]
          nth_rewrite 2 [← h2s]
          field_simp
        rw [h5]; field_simp; ring
  have hfinal : (1 + (4 + 256 / 3 + 272 + 272 * √2) / √k) * I =
      4 * I / √k + (I + 256 / 3 * I / √k + 272 * I / √k + 272 * √2 * I / √k) := by ring
  rw [hfinal]
  linarith

end stage

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
