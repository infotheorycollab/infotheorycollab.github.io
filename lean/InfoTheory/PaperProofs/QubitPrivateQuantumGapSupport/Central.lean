import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Cells

/-! The constant and the regime around `m = 2`, where the scalar inequality is tight. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Real InfoTheory.PaperProofs.IntervalCert

lemma exists_p0 : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧ hb p + p = 1 := by
  have hc : ContinuousOn (fun p => hb p + p) (Set.Icc 0 (1/2)) :=
    (hb_cont.add continuous_id).continuousOn
  have h0 : hb 0 + 0 = 0 := by simp [hb]
  have h1 := hb_half
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) hc
    (show (1:ℝ) ∈ Set.Icc (hb 0 + 0) (hb (1/2) + 1/2) by rw [h0, h1]; constructor <;> norm_num)
  exact ⟨p, hp.1, hp.2, he⟩

/-- The solution of `h(p) + p = 1` in `[0, 1/2]`. -/
def p0 : ℝ := Classical.choose exists_p0

lemma p0_spec : 0 ≤ p0 ∧ p0 ≤ 1/2 ∧ hb p0 + p0 = 1 := Classical.choose_spec exists_p0

/-- The solution is unique. -/
lemma p0_unique {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/2) (h : hb p + p = 1) : p = p0 := by
  obtain ⟨a, b, c⟩ := p0_spec
  rcases le_total p p0 with hp | hp
  · have := hb_mono h0 hp b; linarith
  · have := hb_mono a hp h1; linarith

def x0 : ℝ := (3 - sqrt 5) / 4

/-- The ceiling constant. -/
def Cstar : ℝ := (1/3 - p0) * sl x0

lemma hb_logs (p : ℝ) : hb p = (-(p * log p) - (1 - p) * log (1 - p)) / log 2 := by
  rw [hb, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  congr 1; ring

lemma sl_anti {p q : ℝ} (h0 : 0 < p) (h : p ≤ q) (h1 : q < 1) : sl q ≤ sl p := by
  unfold sl
  apply div_le_div_of_nonneg_right _ log2_pos.le
  have a := log_le_log h0 h
  have b := log_le_log (by linarith : 0 < 1 - q) (by linarith : 1 - q ≤ 1 - p)
  linarith

lemma log2_encl : (69314718055994530/100000000000000000 : ℝ) ≤ log 2 ∧ log 2 ≤ (69314718055994531/100000000000000000 : ℝ) := by
  have h := log_encl 2 (69314718055994530/100000000000000000) (69314718055994531/100000000000000000) (by decide +kernel)
  push_cast at h
  exact h

lemma p0_low : (22709219521934/100000000000000 : ℝ) < p0 := by
  obtain ⟨l2, l3⟩ := log2_encl
  have h1 := log_encl (22709219521934/100000000000000) (-148239919761512943/100000000000000000) (-148239919761512942/100000000000000000) (by decide +kernel)
  have h2 := log_encl (77290780478066/100000000000000) (-25759550687312370/100000000000000000) (-25759550687312369/100000000000000000) (by decide +kernel)
  push_cast at h1 h2
  by_contra! hc
  have hm := hb_mono p0_spec.1 hc (by norm_num)
  have hs := p0_spec.2.2
  have hv : hb (22709219521934/100000000000000) + 22709219521934/100000000000000 < 1 := by
    rw [hb_logs, show (1:ℝ) - 22709219521934/100000000000000 = 77290780478066/100000000000000 by norm_num,
      ← lt_sub_iff_add_lt, div_lt_iff₀ log2_pos]
    linarith
  linarith

lemma p0_high : p0 < (22709219521935/100000000000000 : ℝ) := by
  obtain ⟨l2, l3⟩ := log2_encl
  have h1 := log_encl (22709219521935/100000000000000) (-148239919761508540/100000000000000000) (-148239919761508539/100000000000000000) (by decide +kernel)
  have h2 := log_encl (77290780478065/100000000000000) (-25759550687313663/100000000000000000) (-25759550687313662/100000000000000000) (by decide +kernel)
  push_cast at h1 h2
  by_contra! hc
  have hm := hb_mono (by norm_num) hc p0_spec.2.1
  have hs := p0_spec.2.2
  have hv : 1 < hb (22709219521935/100000000000000) + 22709219521935/100000000000000 := by
    rw [hb_logs, show (1:ℝ) - 22709219521935/100000000000000 = 77290780478065/100000000000000 by norm_num,
      ← sub_lt_iff_lt_add, lt_div_iff₀ log2_pos]
    linarith
  linarith

lemma p0_lower : (2270919/10000000 : ℝ) < p0 := by linarith [p0_low]
lemma p0_upper : p0 < (2270925/10000000 : ℝ) := by linarith [p0_high]

lemma x0_fine : (19098300562505/100000000000000 : ℝ) < x0 ∧ x0 < (19098300562506/100000000000000 : ℝ) := by
  unfold x0
  constructor
  · have : sqrt 5 < 3 - 4 * (19098300562505/100000000000000) := by
      rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have : (3 - 4 * (19098300562506/100000000000000) : ℝ) < sqrt 5 := by
      rw [lt_sqrt (by norm_num)]; norm_num
    linarith

lemma x0_bounds : (1909830/10000000 : ℝ) < x0 ∧ x0 < (1909831/10000000 : ℝ) := by
  obtain ⟨a, b⟩ := x0_fine
  constructor <;> linarith

lemma x0_eq : 8 * x0 * (1 - x0)^2 = 1 := by
  have h : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  unfold x0
  linear_combination (1/8 - sqrt 5 / 8) * h

lemma x0_pos : 0 < x0 := by linarith [x0_bounds.1]
lemma x0_lt : x0 < 1/3 := by linarith [x0_bounds.2]

/-- The chord from `(x0, h(x0))` to `(1/3, 1)` is tangent at `x0`. -/
lemma x0_tangent : 1 - hb x0 = (1/3 - x0) * sl x0 := by
  have hx := x0_pos
  have h1 : 0 < 1 - x0 := by linarith [x0_lt]
  have h := congrArg log x0_eq
  rw [log_one, log_mul (by positivity) (by positivity), log_mul (by norm_num) hx.ne', log_pow,
    show (8:ℝ) = 2^3 by norm_num, log_pow] at h
  push_cast at h
  rw [hb_logs, sl]
  have l2 := log2_pos.ne'
  field_simp
  linear_combination h

lemma sl_x0_fine : (208272574089178/100000000000000 : ℝ) < sl x0 ∧ sl x0 < (208272574089188/100000000000000 : ℝ) := by
  obtain ⟨l2, l3⟩ := log2_encl
  obtain ⟨a, b⟩ := x0_fine
  constructor
  · refine lt_of_lt_of_le ?_ (sl_anti x0_pos b.le (by norm_num))
    have h1 := log_encl (19098300562506/100000000000000) (-165557083067911334/100000000000000000) (-165557083067911333/100000000000000000) (by decide +kernel)
    have h2 := log_encl (80901699437494/100000000000000) (-21193535550035104/100000000000000000) (-21193535550035103/100000000000000000) (by decide +kernel)
    push_cast at h1 h2
    rw [sl, show (1:ℝ) - 19098300562506/100000000000000 = 80901699437494/100000000000000 by norm_num, lt_div_iff₀ log2_pos]
    linarith
  · refine lt_of_le_of_lt (sl_anti (by norm_num) a.le (by linarith [x0_lt])) ?_
    have h1 := log_encl (19098300562505/100000000000000) (-165557083067916570/100000000000000000) (-165557083067916569/100000000000000000) (by decide +kernel)
    have h2 := log_encl (80901699437495/100000000000000) (-21193535550033868/100000000000000000) (-21193535550033867/100000000000000000) (by decide +kernel)
    push_cast at h1 h2
    rw [sl, show (1:ℝ) - 19098300562505/100000000000000 = 80901699437495/100000000000000 by norm_num, div_lt_iff₀ log2_pos]
    linarith

lemma sl_x0_bounds : (20827/10000 : ℝ) < sl x0 ∧ sl x0 < (208273/100000 : ℝ) := by
  obtain ⟨a, b⟩ := sl_x0_fine
  constructor <;> linarith

/-- Twelve-digit rational enclosure of the constant. -/
theorem Cstar_bracket : (221271153091/1000000000000 : ℝ) < Cstar ∧
    Cstar < (221271153092/1000000000000 : ℝ) := by
  have h1 := p0_low
  have h2 := p0_high
  obtain ⟨h3, h4⟩ := sl_x0_fine
  unfold Cstar
  constructor
  · calc (221271153091/1000000000000 : ℝ) < (1/3 - 22709219521935/100000000000000) * (208272574089178/100000000000000) := by norm_num
      _ ≤ (1/3 - p0) * sl x0 := mul_le_mul (by linarith) h3.le (by norm_num) (by linarith)
  · calc (1/3 - p0) * sl x0 ≤ (1/3 - 22709219521934/100000000000000) * (208272574089188/100000000000000) :=
          mul_le_mul (by linarith) h4.le (by linarith) (by norm_num)
      _ < (221271153092/1000000000000 : ℝ) := by norm_num

theorem Cstar_bounds : (22127/100000 : ℝ) < Cstar ∧ Cstar < (221272/1000000 : ℝ) := by
  obtain ⟨a, b⟩ := Cstar_bracket
  constructor <;> linarith

lemma sl_p0_bounds : (1766/1000 : ℝ) < sl p0 ∧ sl p0 < (1768/1000 : ℝ) := by
  have l2 := Real.log_two_gt_d9
  have l3 := Real.log_two_lt_d9
  constructor
  · refine lt_of_lt_of_le ?_ (sl_anti (by linarith [p0_lower]) p0_upper.le (by norm_num))
    have h1 := log_encl (2270925/10000000) (-14823978556/10000000000) (-14823978555/10000000000)
      (by decide +kernel)
    have h2 := log_encl (7729075/10000000) (-2575959013/10000000000) (-2575959012/10000000000)
      (by decide +kernel)
    push_cast at h1 h2
    rw [sl, show (1:ℝ) - 2270925/10000000 = 7729075/10000000 by norm_num, lt_div_iff₀ log2_pos]
    linarith
  · refine lt_of_le_of_lt (sl_anti (by norm_num) p0_lower.le (by linarith [p0_upper])) ?_
    have h1 := log_encl (2270919/10000000) (-14824004977/10000000000) (-14824004976/10000000000)
      (by decide +kernel)
    have h2 := log_encl (7729081/10000000) (-2575951250/10000000000) (-2575951249/10000000000)
      (by decide +kernel)
    push_cast at h1 h2
    rw [sl, show (1:ℝ) - 2270919/10000000 = 7729081/10000000 by norm_num, div_lt_iff₀ log2_pos]
    linarith

/-- Ratio in which the target line divides the chord. -/
def bb : ℝ := (p0 - x0) / (1/3 - x0)

lemma bb_eq : bb * (1/3 - x0) = p0 - x0 := by
  have := x0_lt; unfold bb; exact div_mul_cancel₀ _ (by linarith)

lemma bb_bounds : (253/1000 : ℝ) < bb ∧ bb < (254/1000 : ℝ) := by
  have h := bb_eq
  have h1 := p0_lower
  have h2 := p0_upper
  obtain ⟨h3, h4⟩ := x0_bounds
  constructor <;> by_contra! hc <;> nlinarith

/-- The tight regime. `B` is an upper bound for the tail entropy. -/
theorem central {q : Tail} {B : ℝ} (hB : q.H ≤ B) (h1 : q.A * (1 + q.m) = 1)
    (hAl : 3011/10000 ≤ q.A) (hBl : x0 * B ≤ Cstar)
    (hkey : (sl p0 + 1) * bb * (q.A - 1/3) + (x0 + bb * (q.A - x0)) * (B - 1) ≤ 0)
    (hsl : (1/3 - x0) * sl x0 ≤ (sl (x0 + bb * (q.A - x0)) + B) * (q.A - x0)) :
    Good Cstar q := by
  have hA := q.A_le
  obtain ⟨b1, b2⟩ := bb_bounds
  obtain ⟨x1, x2⟩ := x0_bounds
  have hd : 0 < q.A - x0 := by linarith
  have hp1 : p0 < 1 := by linarith [p0_upper]
  have hp : 0 < p0 := by linarith [p0_lower]
  set u := x0 + bb * (q.A - x0) with hu
  have hxu : x0 < u := by rw [hu]; nlinarith
  have huA : u < q.A := by rw [hu]; nlinarith
  have hdiff : u - p0 = bb * (q.A - 1/3) := by rw [hu]; linear_combination bb_eq
  refine scalar_test (D := q.A) (B := B) (L := (1/3 - x0) * sl x0 / (q.A - x0)) (x := x0) (u := u)
    (by linarith) hxu huA hA le_rfl hB hBl ?_ ?_ ?_ ?_
  · have ht := hb_tangent (by linarith [x0_pos]) (by linarith : u < 1) hp hp1
    have hs := p0_spec.2.2
    rw [hdiff] at ht
    nlinarith
  · rw [div_le_iff₀ hd]; exact hsl
  · rw [x0_tangent, div_mul_cancel₀ _ hd.ne']
  · have : (q.A - u) = (1 - bb) * (q.A - x0) := by rw [hu]; ring
    rw [this, Cstar]
    have e : (1 - bb) * (q.A - x0) * ((1/3 - x0) * sl x0 / (q.A - x0)) =
        (1 - bb) * ((1/3 - x0) * sl x0) := by field_simp
    rw [e]
    apply le_of_eq
    linear_combination (-sl x0) * bb_eq

lemma sl_low : (143/100 : ℝ) < sl (2705/10000) := by
  have l3 := Real.log_two_lt_d9
  have h1 := log_encl (2705/10000) (-13074832/10000000) (-13074831/10000000) (by decide +kernel)
  have h2 := log_encl (7295/10000) (-31540/100000) (-31539/100000) (by decide +kernel)
  push_cast at h1 h2
  rw [sl, show (1:ℝ) - 2705/10000 = 7295/10000 by norm_num, lt_div_iff₀ log2_pos]
  norm_num at h1 h2 ⊢
  linarith

/-- Tails with `m` at most two. -/
theorem good_low {q : Tail} (hm : q.m ≤ 2) : Good Cstar q := by
  have hm1 := q.m_ge
  have hA := q.A_eq
  have hA2 := q.A_le
  obtain ⟨b1, b2⟩ := bb_bounds
  obtain ⟨x1, x2⟩ := x0_bounds
  obtain ⟨s1, s2⟩ := sl_x0_bounds
  obtain ⟨s3, s4⟩ := sl_p0_bounds
  have l2 := Real.log_two_gt_d9
  have l3 := Real.log_two_lt_d9
  have hA3 : 1/3 ≤ q.A := by nlinarith [q.A_pos]
  set g := (2 * log 2)⁻¹ with hg
  have hg0 : g * (2 * log 2) = 1 := inv_mul_cancel₀ (by linarith)
  have g1 : (721/1000 : ℝ) < g := by nlinarith
  have g2 : g < (722/1000 : ℝ) := by nlinarith
  have hB : q.H ≤ 1 + (q.m - 2) * g := by
    refine q.H_le_log.trans ?_
    rw [div_le_iff₀ log2_pos]
    have h := log_le_sub_one_of_pos (show 0 < q.m / 2 by linarith)
    rw [log_div (by linarith) (by norm_num)] at h
    have e : (1 + (q.m - 2) * g) * log 2 = log 2 + (q.m - 2) / 2 := by
      linear_combination (q.m - 2) / 2 * hg0
    rw [e]; linarith
  have hu1 : p0 ≤ x0 + bb * (q.A - x0) := by
    have : x0 + bb * (q.A - x0) - p0 = bb * (q.A - 1/3) := by linear_combination bb_eq
    nlinarith
  have hu2 : x0 + bb * (q.A - x0) ≤ 2705/10000 := by nlinarith
  refine central hB hA (by linarith) ?_ ?_ ?_
  · nlinarith [Cstar_bounds.1, mul_nonneg x0_pos.le (mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ g))]
  · -- `A - 1/3 = (2 - m) A / 3`
    have e : q.A - 1/3 = (2 - q.m) * (q.A / 3) := by linear_combination hA / 3
    rw [e]
    have h3 : (sl p0 + 1) * bb * (q.A / 3) ≤ (x0 + bb * (q.A - x0)) * g := by
      have c1 : (sl p0 + 1) * bb ≤ 2768/1000 * (254/1000) := by nlinarith
      have c2 : (sl p0 + 1) * bb * (q.A / 3) ≤ 2768/1000 * (254/1000) * (1/6) := by
        have : 0 ≤ (sl p0 + 1) * bb := by nlinarith
        nlinarith
      have c3 : (227/1000 : ℝ) * (721/1000) ≤ (x0 + bb * (q.A - x0)) * g := by
        have := p0_lower
        exact mul_le_mul (by linarith) g1.le (by norm_num) (by linarith)
      linarith
    have e2 : (sl p0 + 1) * bb * ((2 - q.m) * (q.A / 3)) +
        (x0 + bb * (q.A - x0)) * (1 + (q.m - 2) * g - 1) =
        -((2 - q.m) * ((x0 + bb * (q.A - x0)) * g - (sl p0 + 1) * bb * (q.A / 3))) := by ring
    rw [e2, neg_nonpos]
    exact mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h3)
  · have hs := sl_anti (by linarith [p0_lower] : 0 < x0 + bb * (q.A - x0)) hu2 (by norm_num)
    have h5 := sl_low
    have hk : (1/3 - x0) * sl x0 ≤ 2965/10000 := by nlinarith
    refine hk.trans ?_
    have hd : 0 < q.A - x0 := by linarith
    rcases le_total q.m (174/100) with h | h
    · have hA4 : 3649/10000 ≤ q.A := by nlinarith
      have hBl : (2775/10000 : ℝ) ≤ 1 + (q.m - 2) * g := by
        have : (2 - q.m) * g ≤ 1 * g := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      calc (2965/10000 : ℝ) ≤ (17075/10000) * (3649/10000 - 1909831/10000000) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    · have hBl : (812/1000 : ℝ) ≤ 1 + (q.m - 2) * g := by
        have : (2 - q.m) * g ≤ (26/100) * g := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      calc (2965/10000 : ℝ) ≤ (2242/1000) * (1/3 - 1909831/10000000) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)

lemma Bt_excess {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 17/100) :
    1 ≤ Bt t ∧ Bt t - 1 ≤ t * (5574/10000) := by
  have l2 := Real.log_two_gt_d9
  have l3 := Real.log_two_lt_d9
  have hw : 0 < 2 + t^2 := by positivity
  -- entropy excess
  have hlogt : -(t * log t) ≤ 17/100 + 772/1000 * t := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; norm_num
    have h2 := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 17/100) h)
    rw [log_div (by norm_num) h.ne'] at h2
    have h3 := log_encl (17/100) (-177196/100000) (-177195/100000) (by decide +kernel)
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_left h2 h.le
    have h5 : t * (17/100 / t - 1) = 17/100 - t := by field_simp
    rw [h5] at h4
    nlinarith [h3.1]
  have hBt : (Bt t - 1) * log 2 ≤ t * (3863/10000) := by
    have e : (Bt t - 1) * log 2 = log (2 + t^2) - log 2 - 2 * t^2 * log t / (2 + t^2) := by
      rw [Bt, sub_mul, div_mul_cancel₀ _ log2_pos.ne', one_mul]; ring
    rw [e]
    have h2 := log_le_sub_one_of_pos (div_pos hw (by norm_num : (0:ℝ) < 2))
    rw [log_div hw.ne' (by norm_num)] at h2
    have h3 : -(2 * t^2 * log t / (2 + t^2)) ≤ t * (-(t * log t)) := by
      have hn : 0 ≤ -(t * log t) := by
        rcases h0.eq_or_lt with h | h
        · rw [← h]; simp
        · have := log_nonpos h0 (by linarith : t ≤ 1); nlinarith
      have e2 : -(2 * t^2 * log t / (2 + t^2)) = t * (-(t * log t)) * (2 / (2 + t^2)) := by ring
      rw [e2]
      refine mul_le_of_le_one_right (mul_nonneg h0 hn) ?_
      rw [div_le_one hw]; linarith [sq_nonneg t]
    have h4 := mul_le_mul_of_nonneg_left hlogt h0
    nlinarith
  have hBt0 : 1 ≤ Bt t := by
    rw [Bt, le_div_iff₀ log2_pos, one_mul]
    have h2 := log_le_log (by norm_num) (show (2:ℝ) ≤ 2 + t^2 by linarith [sq_nonneg t])
    have h3 : 2 * t^2 * log t / (2 + t^2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (log_nonpos h0 (by linarith))) hw.le
    linarith
  have hBe : Bt t - 1 ≤ t * (5574/10000) := by
    have : (Bt t - 1) * (6931/10000) ≤ (Bt t - 1) * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  exact ⟨hBt0, hBe⟩

/-- Tails with parameter at most `17/100`. -/
theorem good_mid {q : Tail} {t : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t) (h0 : 0 ≤ t)
    (h1 : t ≤ 17/100) : Good Cstar q := by
  have hA := q.A_eq
  obtain ⟨b1, b2⟩ := bb_bounds
  obtain ⟨x1, x2⟩ := x0_bounds
  obtain ⟨s1, s2⟩ := sl_x0_bounds
  obtain ⟨s3, s4⟩ := sl_p0_bounds
  have l2 := Real.log_two_gt_d9
  have l3 := Real.log_two_lt_d9
  have hw : 0 < 2 + t^2 := by positivity
  have hm2 : q.m - 2 = t * (4 - t) / (2 + t^2) := by
    rw [hm, mt]; field_simp; ring
  have hAt : q.A = (2 + t^2) / (6 + 4 * t + 2 * t^2) := by
    rw [eq_div_iff (by positivity)]
    have : (1 + q.m) * (2 + t^2) = 6 + 4 * t + 2 * t^2 := by
      rw [hm, mt]; field_simp; ring
    linear_combination (-q.A) * this + (2 + t^2) * hA
  have hA3 : q.A ≤ 1/3 := by rw [hAt, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hA4 : 3011/10000 ≤ q.A := by
    rw [hAt, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨hBt0, hBe⟩ := Bt_excess h0 h1
  have hudiff : x0 + bb * (q.A - x0) - p0 = bb * (q.A - 1/3) := by linear_combination bb_eq
  have hu1 : x0 + bb * (q.A - x0) ≤ p0 := by nlinarith
  have hu0 : x0 < x0 + bb * (q.A - x0) := by nlinarith
  refine central hH hA hA4 ?_ ?_ ?_
  · nlinarith [Cstar_bounds.1, x0_pos]
  · have e : 1/3 - q.A = t * ((4 - t) / (6 * (3 + 2 * t + t^2))) := by
      rw [hAt]; field_simp; ring
    have hr : (1894/10000 : ℝ) ≤ (4 - t) / (6 * (3 + 2 * t + t^2)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : t * (1894/10000) ≤ 1/3 - q.A := by
      rw [e]; exact mul_le_mul_of_nonneg_left hr h0
    have c1 : 2766/1000 * (253/1000) ≤ (sl p0 + 1) * bb := by nlinarith
    have c2 : (x0 + bb * (q.A - x0)) * (Bt t - 1) ≤ 2271/10000 * (t * (5574/10000)) := by
      have := p0_upper
      apply mul_le_mul (by linarith) hBe (by linarith) (by norm_num)
    have c3 : 2766/1000 * (253/1000) * (t * (1894/10000)) ≤ (sl p0 + 1) * bb * (1/3 - q.A) := by
      apply mul_le_mul c1 h2 (by positivity) (by nlinarith)
    nlinarith
  · have hs := sl_anti (by linarith [x0_pos] : 0 < x0 + bb * (q.A - x0)) hu1 (by linarith [p0_upper])
    have hk : (1/3 - x0) * sl x0 ≤ 2965/10000 := by nlinarith
    refine hk.trans ?_
    calc (2965/10000 : ℝ) ≤ (2766/1000) * (3011/10000 - 1909831/10000000) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)

lemma Good.mono {c d : ℝ} {q : Tail} (h : Good c q) (hcd : c ≤ d) : Good d q := by
  intro p p0 pA
  rcases h p p0 pA with h1 | h1 | ⟨x, h1, h2, h3⟩
  · exact Or.inl (h1.trans hcd)
  · exact Or.inr (Or.inl (h1.trans hcd))
  · exact Or.inr (Or.inr ⟨x, h1, h2, h3.trans hcd⟩)

/-- The scalar inequality with the exact constant. -/
theorem scalar_bound : ScalarBound Cstar := by
  refine ⟨by linarith [Cstar_bounds.1], fun q => ?_⟩
  rcases le_total q.m 2 with h | h
  · exact good_low h
  obtain ⟨t, h0, h1, hm, hH⟩ := q.H_le_Bt h
  rcases le_total t (17/100) with ht | ht
  · exact good_mid hm hH h0 ht
  · exact (cells_cover hm hH ht h1).mono (by linarith [Cstar_bounds.1])

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
