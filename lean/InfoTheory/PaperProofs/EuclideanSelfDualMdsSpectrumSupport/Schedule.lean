module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Moment
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Adaptive

open Real Cuts

/-- Write S = √q, H = log q, L = log H. These deliberately conservative
conditions are used only for the uniform asymptotic, never for examples. -/
structure Large (S H L : ℝ) : Prop where
  big : 1024 ≤ L
  loglog : exp L = H
  log : exp (H/2) = S
  room : 1000000*L^2 ≤ H
  margin : H^6 ≤ S

variable {S H L N R T : ℝ}

theorem Large.lower (h : Large S H L) : 1024 ≤ H ∧ L ≤ H ∧ 1024 ≤ S ∧ H ≤ S := by
  have h0 := h.big
  have h1 := h.room
  have h2 : 1024 ≤ H := by nlinarith
  have h3 : H ≤ S := (le_self_pow₀ (by linarith : 1 ≤ H) (by norm_num : (6:ℕ) ≠ 0)).trans h.margin
  exact ⟨h2,by nlinarith,by linarith,h3⟩

theorem Large.slack (h : Large S H L) : 512*H^5 ≤ S := by
  have := h.lower.1
  exact le_trans (by rw [pow_succ]; nlinarith [show 0 ≤ H^5 by positivity] :
    512*H^5 ≤ H^6) h.margin

theorem Large.powers (h : Large S H L) :
    512*H^2 ≤ S ∧ 512*H^3 ≤ S ∧ 512*H ≤ S := by
  have hh : 1 ≤ H := by linarith [h.lower.1]
  have hm (i : ℕ) (hi : i ≤ 5) := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh hi) (by norm_num : (0:ℝ) ≤ 512)) h.slack
  exact ⟨hm 2 (by decide),hm 3 (by decide),by simpa using hm 1 (by decide)⟩

theorem large_of_log (q : ℝ) (hq : 1 < q) (hl : 10000000 ≤ log (log q)) :
    Large (√q) (log q) (log (log q)) := by
  have hh := log_pos hq
  have he : exp (log q / 2) = √q := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by linarith : 0 < q)]; congr 1; ring
  refine ⟨by linarith,exp_log hh,he,?_,?_⟩
  · have hu := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ log (log q)) 3
    rw [exp_log hh] at hu
    norm_num [Nat.factorial] at hu
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log (log q)))]
  · have hu := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ log q / 2) 7
    rw [he] at hu
    norm_num [Nat.factorial] at hu
    have hl' : 645120 ≤ log q := by linarith [log_le_sub_one_of_pos hh]
    linarith [mul_le_mul_of_nonneg_right hl' (show 0 ≤ log q ^ 6 by positivity)]

theorem choose_exp (n r : ℕ) (hr : 0 < (r:ℝ)) :
    (n.choose r : ℝ) ≤ (exp 1*n/r)^r := by
  refine (Nat.choose_le_pow_div r n).trans ?_
  have hh := Real.pow_div_factorial_le_exp _ hr.le r
  rw [show exp (r:ℝ) = exp 1 ^ r by rw [← exp_nat_mul,mul_one]] at hh
  calc
    _ = ((r:ℝ)^r/r.factorial) * ((n:ℝ)/r)^r := by rw [div_pow]; field_simp
    _ ≤ exp 1 ^ r * ((n:ℝ)/r)^r := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← mul_pow,mul_div_assoc]

/-- A cut-dependent moment schedule with enough slack at 1/(4e). -/
structure Window (S H L N R T : ℝ) : Prop extends Large S H L where
  length : 4*exp 1*N*L ≤ S*H
  half : 2*R ≤ N
  tail : S ≤ 16*R
  low : 2*R*(L-2) ≤ T*H
  high : T*H ≤ 2*R*(L-2)+H

variable (w : Window S H L N R T)

theorem Window.positive (w : Window S H L N R T) : 0 < N ∧ 0 < R ∧ 0 < T := by
  have hs := w.lower.2.2.1
  have hr : 0 < R := by linarith [w.tail]
  have ht := w.low
  have hl := w.big
  have hh := w.lower.1
  exact ⟨by linarith [w.half],hr,pos_of_mul_pos_left
    ((show 0 < 2*R*(L-2) by exact mul_pos (by positivity) (by linarith)).trans_le ht)
    (by linarith)⟩

theorem e_bounds : 2 ≤ exp 1 ∧ exp 1 ≤ 3 := by
  constructor <;> linarith [exp_one_gt_d9,exp_one_lt_d9]

theorem Large.length (h : Large S H L) (hn : 0 < N) (hl : 4*exp 1*N*L ≤ S*H) : N ≤ S*H := by
  have hu : 1 ≤ 4*exp 1*L := by nlinarith [h.big,e_bounds.1]
  linarith [mul_le_mul_of_nonneg_right hu hn.le]

theorem Window.sizes (w : Window S H L N R T) :
    2*T ≤ S ∧ R ≤ S*H ∧ 16*T*L ≤ R ∧ 4*H*L ≤ R := by
  obtain ⟨hn,hr,ht⟩ := w.positive
  have hh : 0 < H := by linarith [w.lower.1]
  have hl : 0 < L := by linarith [w.big]
  have h4 : 4*H*L ≤ R := by
    linarith [mul_le_mul_of_nonneg_left w.lower.2.1 hh.le,w.powers.1,w.tail,sq_nonneg H]
  have hrl : 16*R*L ≤ S*H := by
    have h1 := mul_le_mul_of_nonneg_right e_bounds.1 (mul_nonneg hn.le hl.le)
    linarith [w.length,mul_le_mul_of_nonneg_right w.half hl.le]
  refine ⟨?_,by linarith [w.half,w.toLarge.length hn w.length],?_,h4⟩
  · apply le_of_mul_le_mul_right _ hh
    linarith [w.high,mul_le_mul_of_nonneg_right (show 1024 ≤ S by exact w.lower.2.2.1) hh.le]
  · apply le_of_mul_le_mul_right _ hh
    linarith [mul_le_mul_of_nonneg_right w.high hl.le,
      mul_le_mul_of_nonneg_right w.room hr.le,mul_le_mul_of_nonneg_right h4 hh.le,
      mul_nonneg hr.le (sq_nonneg L),mul_nonneg hr.le hl.le,mul_le_mul_of_nonneg_left w.lower.1 hr.le,
      mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ 4 by norm_num)]

theorem Window.factor (w : Window S H L N R T) :
    exp 1*N/R ≤ H ∧ exp 1*N/R ≤ exp (L-4) := by
  obtain ⟨hn,hr,ht⟩ := w.positive
  have hh : 0 < H := by linarith [w.lower.1]
  have hl : 0 < L := by linarith [w.big]
  have hb : exp 1*N/R * L ≤ 4*H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith [w.length,mul_le_mul_of_nonneg_right w.tail hh.le]
  have hB : 0 < exp 1*N/R := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left w.big hB.le]
  rw [exp_sub,w.loglog,le_div_iff₀ (exp_pos _)]
  have he : exp 4 ≤ 81 := by
    have := pow_le_pow_left₀ (exp_pos _).le e_bounds.2 4
    rw [← exp_nat_mul] at this
    norm_num at this
    exact this
  linarith [mul_le_mul_of_nonneg_left w.big hB.le,mul_le_mul_of_nonneg_left he hB.le]


theorem Window.denominator (w : Window S H L N R T) :
    S^2/2 ≤ S^2-2*T-R+1 ∧ 8*L*(2*T+R) ≤ S^2 := by
  obtain ⟨hn,hr,ht⟩ := w.positive
  have hs : 0 < S := by linarith [w.lower.2.2.1]
  have hh : 0 < H := by linarith [w.lower.1]
  have hu : 8*L*(2*T+R) ≤ S^2 := by
    have h1 := mul_le_mul w.lower.2.1
      (add_le_add w.sizes.1 w.sizes.2.1) (by positivity) hh.le
    linarith [mul_le_mul_of_nonneg_right w.powers.1 hs.le,
      mul_le_mul_of_nonneg_right w.powers.2.2 hs.le,mul_pos hs hh]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right w.big (show 0 ≤ 2*T+R by positivity)],hu⟩

theorem Window.product_main (w : Window S H L N R T) :
    L*(exp 1*N/R)*(2*T*S/(S^2-2*T-R+1)) ≤ L-3/2 := by
  obtain ⟨hn,hr,ht⟩ := w.positive
  have hh : 0 < H := by linarith [w.lower.1]
  have hl : 0 < L := by linarith [w.big]
  have hs : 0 < S := by linarith [w.lower.2.2.1]
  have hd : 0 < S^2-2*T-R+1 := by linarith [w.denominator.1,sq_pos_of_pos hs]
  let B := exp 1*N/R
  have hb : 0 < B := by unfold B; positivity
  have he : 4*L*B*R ≤ S*H := by
    rw [mul_assoc _ B R,show B*R=exp 1*N from div_mul_cancel₀ _ hr.ne']
    linarith [w.length]
  have hmax : L*B*(2*T*S) ≤ (L-2)*S^2 + 2*L*B*S := by
    apply le_of_mul_le_mul_right _ hh
    linarith [mul_le_mul_of_nonneg_right w.high (show 0 ≤ 2*L*B*S by positivity),
      mul_le_mul_of_nonneg_right he (mul_nonneg (show 0 ≤ L-2 by linarith [w.big]) hs.le)]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  change L*B*_ ≤ _
  have h1 := mul_le_mul w.lower.2.1 w.factor.1 hb.le hh.le
  linarith [mul_le_mul_of_nonneg_right h1 hs.le,
    mul_le_mul_of_nonneg_right w.powers.1 hs.le,w.denominator.2,w.big,
    mul_pos hs hh,sq_nonneg S]

theorem Window.product_sampling (w : Window S H L N R T) :
    L*(exp 1*N/R)*√(R/(S^2-2*T-R+1)) ≤ 1/2 := by
  obtain ⟨hn,hr,ht⟩ := w.positive
  have hh : 0 < H := by linarith [w.lower.1]
  have hl : 0 < L := by linarith [w.big]
  have hs : 0 < S := by linarith [w.lower.2.2.1]
  have hd : 0 < S^2-2*T-R+1 := by linarith [w.denominator.1,sq_pos_of_pos hs]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hd]
  have hb := mul_le_mul w.lower.2.1 w.factor.1 (by positivity) hh.le
  have he := mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2) w.sizes.2.1 hr.le (by positivity)
  linarith [w.denominator.1,mul_le_mul_of_nonneg_right w.slack hs.le,
    mul_nonneg (show 0 ≤ H^5 by positivity) hs.le]

theorem Window.log_square (w : Window S H L N R T) :
    R*(L-4) + T*(8-H/2) ≤ -(2*H) := by
  obtain ⟨hn,hr,ht⟩ := w.positive
  linarith [w.low,w.sizes.2.2.1,w.sizes.2.2.2,
    mul_le_mul_of_nonneg_left w.big ht.le,mul_le_mul_of_nonneg_left w.big
      (show 0 ≤ H by linarith [w.lower.1])]

theorem Window.log_other (w : Window S H L N R T) :
    R*(-1/L) + 8*T ≤ -(2*H) := by
  apply le_of_mul_le_mul_right _ (show 0 < L by linarith [w.big])
  rw [add_mul,mul_assoc R,div_mul_cancel₀ _ (by linarith [w.big] : L ≠ 0)]
  linarith [w.sizes.2.2.1,w.sizes.2.2.2]

theorem Window.base (w : Window S H L N R T) :
    exp 1*N/R * (2*T*S/(S^2-2*T-R+1) + √(R/(S^2-2*T-R+1))) ≤ exp (-1/L) := by
  have hl : 0 < L := by linarith [w.big]
  apply le_trans _ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_right _ hl
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  linarith [w.product_main,w.product_sampling]

theorem exp_eight : (16:ℝ)^2 ≤ exp 8 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) e_bounds.1 8
  rw [← exp_nat_mul] at h
  norm_num at h ⊢
  exact h

theorem weighted {q n r t : ℕ} (hq : 1 < (q:ℝ))
    (w : Window (√q) (log q) L n r t) :
    (n.choose r:ℝ)*((2*t / ((1/16:ℝ)^2 * q))^t + ((1/16:ℝ)^(2*t))⁻¹ *
      momentBase q t r ^ r) ≤ 2/(q:ℝ)^2 := by
  obtain ⟨hn,hr,ht⟩ := w.positive
  have hq' : 0 < (q:ℝ) := by linarith
  have hs : 0 < √(q:ℝ) := by positivity
  have hd := w.denominator.1
  rw [sq_sqrt hq'.le] at hd
  have hp : 0 < (q:ℝ)-2*t-r+1 := by linarith
  have hm : 0 ≤ momentBase q t r := by unfold momentBase; positivity
  have he := choose_exp n r hr
  have h1 : (n.choose r:ℝ)*(2*t / ((1/16:ℝ)^2 * q))^t ≤ exp (-(2*log q)) := by
    have hB : (2*t / ((1/16:ℝ)^2 * q)) ≤ exp (8-log q/2) := by
      rw [exp_sub,w.log,div_le_div_iff₀ (by positivity) hs]
      have h8 := mul_le_mul_of_nonneg_right exp_eight hq'.le
      linarith [mul_le_mul_of_nonneg_right w.sizes.1 hs.le,sq_sqrt hq'.le]
    refine (mul_le_mul (he.trans (pow_le_pow_left₀ (by positivity) w.factor.2 _))
      (pow_le_pow_left₀ (by positivity) hB t) (by positivity) (by positivity)).trans ?_
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
    exact Real.exp_le_exp.mpr w.log_square
  have h2 : (n.choose r:ℝ)*(((1/16:ℝ)^(2*t))⁻¹ * momentBase q t r ^ r) ≤ exp (-(2*log q)) := by
    have hB := w.base
    rw [sq_sqrt hq'.le] at hB
    change _ * momentBase q t r ≤ _ at hB
    have hi : ((1/16:ℝ)^(2*t))⁻¹ ≤ exp (8*t) := by
      rw [← inv_pow,one_div,inv_inv,pow_mul,mul_comm (8:ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) exp_eight _
    rw [mul_left_comm]
    have hu : (n.choose r:ℝ)*momentBase q t r ^ r ≤ exp (-1/L)^r := by
      refine (mul_le_mul_of_nonneg_right he (pow_nonneg hm r)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hB r
    refine (mul_le_mul hi hu (by positivity) (by positivity)).trans ?_
    rw [← exp_nat_mul,← exp_add,add_comm]
    exact Real.exp_le_exp.mpr w.log_other
  rw [mul_add]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [exp_neg,show (2:ℝ) * log q = (2:ℕ) * log q by norm_num,exp_nat_mul,exp_log hq']
  ring

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Adaptive
