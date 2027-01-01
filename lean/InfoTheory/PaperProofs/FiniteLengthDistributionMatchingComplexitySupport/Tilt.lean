module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Laplace

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite.Laplace
open Real Finset

variable {α : Type*} [Fintype α] {P Y : α → ℝ} {δ M : ℝ}

def normZ (P Y : α → ℝ) (δ : ℝ) := ∑ x, P x * exp (δ*Y x)
def unscaled (P Y : α → ℝ) (δ : ℝ) (i : ℕ) := ∑ x, P x * exp (δ*Y x) * (Y x)^i
def law (P Y : α → ℝ) (δ : ℝ) (x : α) := P x * exp (δ*Y x) / normZ P Y δ

theorem series (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hm : ∑ x, P x*Y x = 0) (hv : ∑ x, P x*(Y x)^2 = 1)
    (hd : 0 ≤ δ) (hM : ∀ x, |Y x| ≤ M) (hl : δ*M ≤ 1) :
    1 ≤ normZ P Y δ ∧ normZ P Y δ ≤ 1+δ^2 ∧
    |normZ P Y δ - 1 - δ^2/2| ≤ δ^3*M ∧
    |unscaled P Y δ 1 - δ| ≤ δ^2*M ∧
    |unscaled P Y δ 2 - 1| ≤ 2*δ*M := by
  have hδ (x) : |δ*Y x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left (hM x) hd).trans hl
  have h (x) : P x + δ*(P x*Y x) ≤ P x*exp (δ*Y x) ∧
      P x*exp (δ*Y x) ≤ P x + δ*(P x*Y x)+δ^2*(P x*(Y x)^2) := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (δ*Y x)) (hp x).le]
    linarith only [mul_le_mul_of_nonneg_left
      (abs_le.mp (abs_exp_sub_one_sub_id_le (hδ x))).2 (hp x).le]
  have h₀ := sum_le_sum (s := univ) fun x _ => (h x).1
  have h₁ := sum_le_sum (s := univ) fun x _ => (h x).2
  simp only [sum_add_distrib,←mul_sum,hm,hv,hs,mul_zero,mul_one,add_zero] at h₀ h₁
  have h₃ (x) : |Y x|^3 ≤ M*(Y x)^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)
  have h₂ (x) : |P x * exp (δ*Y x) - P x - δ*(P x*Y x) -
      δ^2 / 2 * (P x*(Y x)^2)| ≤ δ^3*M*(P x*(Y x)^2) := by
    have ht := Real.exp_bound (hδ x) (by decide : 0 < 3)
    rw [abs_mul,abs_of_nonneg hd] at ht
    norm_num [sum_range_succ,Nat.factorial] at ht
    rw [show P x * exp (δ*Y x) - P x - δ*(P x*Y x) - δ^2 / 2 * (P x*(Y x)^2) =
      P x*(exp (δ*Y x)-(1+δ*Y x + (δ*Y x)^2/2)) by ring,abs_mul,abs_of_pos (hp x)]
    have hu := mul_le_mul_of_nonneg_left ht (hp x).le
    have ht' : 0 ≤ P x*δ^3*|Y x|^3 := mul_nonneg (mul_nonneg (hp x).le (by positivity)) (by positivity)
    linarith only [hu,ht',mul_le_mul_of_nonneg_left (h₃ x) (mul_nonneg (hp x).le
      (show 0 ≤ δ^3 by positivity))]
  have h₄ (x) : |P x * exp (δ*Y x) * Y x - P x*Y x - δ*(P x*(Y x)^2)| ≤
      δ^2*M * (P x*(Y x)^2) := by
    rw [show P x * exp (δ*Y x) * Y x - P x*Y x - δ*(P x*(Y x)^2) =
      P x*(exp (δ*Y x)-1-δ*Y x)*Y x by ring,abs_mul,abs_mul,abs_of_pos (hp x)]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_exp_sub_one_sub_id_le (hδ x)) (hp x).le) (abs_nonneg _))
    apply le_trans (mul_le_mul_of_nonneg_left (hM x) (mul_nonneg (hp x).le (sq_nonneg _)))
    exact le_of_eq (by ring)
  have h₅ (x) : |P x*exp (δ*Y x)*(Y x)^2-P x*(Y x)^2| ≤ 2*δ*M*(P x*(Y x)^2) := by
    rw [show P x*exp (δ*Y x)*(Y x)^2-P x*(Y x)^2 =
        (exp (δ*Y x)-1)*(P x*(Y x)^2) by ring,abs_mul,abs_of_nonneg
          (mul_nonneg (hp x).le (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hp x).le (sq_nonneg _))
    apply le_trans (abs_exp_sub_one_le (hδ x))
    rw [abs_mul,abs_of_nonneg hd,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM x) (by positivity)
  have h₆ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun x _ => h₂ x)
  have h₇ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun x _ => h₄ x)
  have h₈ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun x _ => h₅ x)
  simp only [sum_sub_distrib,←mul_sum,hm,hv,hs,sub_zero,mul_one,mul_zero] at h₆ h₇ h₈
  refine ⟨h₀,h₁,h₆,?_,h₈⟩
  simpa only [unscaled,pow_one] using h₇

theorem log_error {Z : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hz : 1 ≤ Z)
    (hz' : Z ≤ 1+δ^2) (he : |Z-1-δ^2/2| ≤ δ^3*M) :
    |log Z - δ^2/2| ≤ δ^3*(M+1) := by
  have hp : 0 < Z := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have h₁ : Z-1-log Z ≤ (Z-1)^2 := by
    have hu : 1-Z⁻¹ ≤ log Z := by linarith
    have h₂ : Z-1-(1-Z⁻¹) = (Z-1)^2/Z := by field_simp
    linarith [div_le_self (sq_nonneg (Z-1)) hz]
  have h₂ : (Z-1)^2 ≤ δ^3 := calc
    _ ≤ (δ^2)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ δ^3 := by nlinarith only [mul_le_mul_of_nonneg_left hd' (pow_nonneg hd 3)]
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos hp,(abs_le.mp he).1,(abs_le.mp he).2,
    pow_nonneg hd 3]

theorem divided {A Z u c e : ℝ} (hz : 1 ≤ Z) (hz' : Z ≤ 1+e)
    (hu : 0 ≤ u) (ha : |A-u| ≤ c) : |A/Z-u| ≤ c+e*u := by
  have hp : 0 < Z := by linarith
  have he : 0 ≤ e := by linarith
  have hc : 0 ≤ c := (abs_nonneg _).trans ha
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [(abs_le.mp ha).1,mul_le_mul_of_nonneg_right hz' hu,
      le_mul_of_one_le_right (show 0 ≤ c+e*u by positivity) hz]
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith only [(abs_le.mp ha).2,le_mul_of_one_le_right (show 0 ≤ c+e*u+u by positivity) hz,
    mul_nonneg he hu]

theorem variance {Q : α → ℝ} (hs : ∑ x,Q x = 1) (Y : α → ℝ) :
    (∑ x,Q x*(Y x-∑ y,Q y*Y y)^2) = (∑ x,Q x*(Y x)^2)-(∑ x,Q x*Y x)^2 := by
  simp only [sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,hs,one_mul,
    show ∀ x, Q x*(2*Y x*(∑ y,Q y*Y y)) = (Q x*Y x)*(2*(∑ y,Q y*Y y)) from
      fun x => by ring]
  ring

/-- A small tilt changes variance by at most a linear error. All constants
depend only on a bound for the standardized one-letter variable. -/
theorem stats (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hm : ∑ x, P x*Y x = 0) (hv : ∑ x, P x*(Y x)^2 = 1)
    (hd : 0 ≤ δ) (hM : ∀ x, |Y x| ≤ M) (hM' : 1 ≤ M) (hl : δ*M ≤ 1/16) :
    let Q := law P Y δ
    let μ := ∑ x,Q x*Y x
    let V := ∑ x,Q x*(Y x-μ)^2
    (∀ x, 0 < Q x) ∧ (∑ x,Q x) = 1 ∧
    (∀ x,Q x = P x * exp (δ*Y x-log (normZ P Y δ))) ∧
    |log (normZ P Y δ)-δ^2/2| ≤ δ^3*(M+1) ∧
    |μ-δ| ≤ δ^2*(M+1) ∧ |V-1| ≤ 7*δ*M ∧
    1/2 ≤ V ∧ V ≤ 2 ∧ (∑ x,Q x*|Y x-μ|^3) ≤ (M+2)^3 := by
  intro Q μ V
  obtain ⟨hz,hz',hZ,ha,hb⟩ := series hp hs hm hv hd hM (by linarith)
  have hz₀ : 0 < normZ P Y δ := by linarith
  have hd' : δ ≤ 1 := by nlinarith
  have hq (x) : 0 < Q x := div_pos (mul_pos (hp x) (exp_pos _)) hz₀
  have hq' : ∑ x,Q x = 1 := by
    unfold Q law
    rw [← sum_div]
    exact div_self hz₀.ne'
  refine ⟨hq,hq',?_,log_error hd hd' hz hz' hZ,?_⟩
  · intro x
    rw [exp_sub,exp_log hz₀,← mul_div_assoc]
    rfl
  have he : μ = unscaled P Y δ 1/normZ P Y δ := by
    simp only [μ,Q,law,unscaled,pow_one,div_mul_eq_mul_div,←sum_div]
  have hμ : |μ-δ| ≤ δ^2*(M+1) := by
    rw [he]
    exact (divided hz hz' hd ha).trans (by nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg δ)])
  have hμ' : |μ| ≤ 2*δ := by
    have hu : δ^2*(M+1) ≤ δ := by
      have hh : δ*(M+1) ≤ 1 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hh hd]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hμ).1,(abs_le.mp hμ).2]
  have he' : V = unscaled P Y δ 2/normZ P Y δ - μ^2 := by
    unfold V μ
    rw [variance hq']
    simp only [Q,law,unscaled,div_mul_eq_mul_div,←sum_div]
  have hh : |V-1| ≤ 7*δ*M := by
    have h₁ := divided hz hz' zero_le_one hb
    have h₂ : μ^2 ≤ (2*δ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg μ) hμ' 2
    have h₃ : δ^2 ≤ δ*M := by nlinarith
    rw [he',abs_le]
    constructor <;> nlinarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,h₂,h₃,sq_nonneg μ,sq_nonneg δ]
  refine ⟨hμ,hh,by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2],?_⟩
  calc
    _ ≤ ∑ x, Q x*(M+2)^3 := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (hq x).le
      exact (abs_sub _ _).trans (by linarith [hM x])
    _ = _ := by rw [← sum_mul,hq',one_mul]

/-- Uniform constants after extracting the exponential factor. -/
theorem normalize {a b σ ε K y L p e r : ℝ}
    (hy : 1 ≤ y) (hσ : 1/2 ≤ σ) (hσ' : σ ≤ 2) (hb : b = y*σ)
    (hε : 0 ≤ ε) (hε' : ε*y^3 ≤ 1) (ha : |y*a| ≤ 1)
    (hσ₀ : |σ-1| *y^2 ≤ 1) (hK : 0 < K) (hL : 0 < L)
    (hK' : |L*K-1| *y^2 ≤ 1) (hr : 0 < r)
    (hp : K*(density/b*(1-a^2-6/b^2)-2*ε) ≤ p)
    (hp' : p ≤ K*(density/b+2*ε))
    (he : e ≤ K*(r*σ)*(2/b*(density/(b/2)+2*ε))) :
    |y*L*p-density| *y^2 ≤ 104*density+16 ∧ L*(e/r)*y^2 ≤ 16*density+8 := by
  subst b
  have hd := density_pos
  have hs : 0 < σ := by linarith
  have hy' : 0 < y := by linarith
  have h₀ : L*K ≤ 2 := by
    have ht := le_mul_of_one_le_right (abs_nonneg (L*K-1)) (show 1 ≤ y^2 by nlinarith)
    linarith [(abs_le.mp (ht.trans hK')).2]
  have ht : |L*K-σ| *y^2 ≤ 2 := by
    have hu := mul_le_mul_of_nonneg_right (abs_sub_le (L*K) 1 σ) (sq_nonneg y)
    rw [abs_sub_comm 1 σ] at hu
    linarith
  have ht' := mul_le_mul_of_nonneg_left ht hd.le
  rw [← abs_of_pos hd,← abs_of_nonneg (sq_nonneg y),← abs_mul,← abs_mul] at ht'
  rw [abs_of_pos hd] at ht'
  have h₁ : 2*(L*K)*σ*(ε*y^3) ≤ 2*2*2*1 := by gcongr
  have h₂ : 6/σ^2 ≤ 24 := by rw [div_le_iff₀ (by positivity)];nlinarith
  have h₃ : (y*a)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₄ : L*K*density*((y*a)^2+6/σ^2) ≤ 2*density*25 := by
    gcongr
    linarith
  constructor
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < σ)
    rw [← abs_of_pos hs,← abs_of_nonneg (sq_nonneg y),← abs_mul,← abs_mul,abs_of_pos hs,abs_le]
    have hh : (104*density+16)/2 ≤ σ*(104*density+16) := by
      nlinarith
    have hl := mul_le_mul_of_nonneg_left hp (show 0 ≤ σ*y^3*L by positivity)
    have hu := mul_le_mul_of_nonneg_left hp' (show 0 ≤ σ*y^3*L by positivity)
    have hl' : σ*y^3*L*(K*(density/(y*σ)*(1-a^2-6/(y*σ)^2)-2*ε)) =
        L*K*density*y^2-L*K*density*((y*a)^2+6/σ^2)-2*(L*K)*σ*(ε*y^3) := by
      field_simp
      ring
    have hu' : σ*y^3*L*(K*(density/(y*σ)+2*ε)) =
        L*K*density*y^2+2*(L*K)*σ*(ε*y^3) := by field_simp
    rw [hl'] at hl
    rw [hu'] at hu
    constructor <;> linarith only [hl,hu,(abs_le.mp ht').1,(abs_le.mp ht').2,hh,h₄,h₁,hd]
  have h₅ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hr.le)
    (show 0 ≤ L*y^2 by positivity)
  have h₆ : K*(r*σ)*(2/(y*σ)*(density/(y*σ/2)+2*ε))/r*(L*y^2) =
      4*(L*K)*(density/σ+ε*y) := by field_simp;ring
  rw [h₆] at h₅
  rw [mul_comm L,mul_assoc]
  apply h₅.trans
  have h₇ : ε*y ≤ 1 := (mul_le_mul_of_nonneg_left
    (show y ≤ y^3 from le_self_pow₀ hy (by decide)) hε).trans hε'
  have h₈ : density/σ ≤ 2*density := by rw [div_le_iff₀ hs];nlinarith
  calc
    _ ≤ 4*2*(2*density+1) := by gcongr
    _ = _ := by ring

def margin (M : ℝ) := 240*(M+2)^3 + 16*M + 4

theorem small {r y : ℝ} (hM : 1 ≤ M) (hy : 1 ≤ y) (hr : 0 < r)
    (hl : margin M*y^5 ≤ r) :
    y/r*M ≤ 1/16 ∧ 7*(y/r)*M*y^2 ≤ 1 ∧ 4*y^3*(M+1) ≤ r ∧
    4*y^5*(M+1) ≤ r ∧ 240*(M+2)^3*y^3 ≤ r := by
  have hM₀ : 0 ≤ margin M := by unfold margin;positivity
  have hu : 0 ≤ (M+2)^3 := by positivity
  have h₁ : y ≤ y^5 := le_self_pow₀ hy (by decide)
  have h₂ : y^3 ≤ y^5 := pow_le_pow_right₀ hy (by decide)
  have h₃ : 16*M*y ≤ r := (show 16*M*y ≤ margin M*y^5 by
    gcongr
    unfold margin
    linarith).trans hl
  have h₄ : 7*M*y^3 ≤ r := (show 7*M*y^3 ≤ margin M*y^5 by
    gcongr
    unfold margin
    linarith).trans hl
  refine ⟨by field_simp;linarith,by field_simp;linarith,?_,?_,?_⟩
  · rw [mul_comm,← mul_assoc]
    apply le_trans _ hl
    gcongr
    unfold margin
    linarith
  · rw [mul_comm,← mul_assoc]
    apply le_trans _ hl
    gcongr
    unfold margin
    linarith
  apply le_trans _ hl
  gcongr
  unfold margin
  linarith

theorem scaling {r y μ V Λ T u : ℝ} (hshift : |u| *y^3 ≤ r/4) (hM : 1 ≤ M) (hy : 1 ≤ y) (hr : 0 < r)
    (hl : margin M*y^5 ≤ r)
    (hΛ : |Λ-(y/r)^2/2| ≤ (y/r)^3*(M+1))
    (hμ : |μ-y/r| ≤ (y/r)^2*(M+1))
    (hv : |V-1| ≤ 7*(y/r)*M) (hv' : 1/2 ≤ V) (hv'' : V ≤ 2)
    (ht : T ≤ (M+2)^3) :
    1/2 ≤ √V ∧ √V ≤ 2 ∧
    (30*(r^2*T)/(r*√V)^3)*y^3 ≤ 1 ∧
    |y*((r*y+u-r^2*μ)/(r*√V))| ≤ 1 ∧ |√V-1| *y^2 ≤ 1 ∧
    |exp (y^2/2)*exp (r^2*Λ-y/r*(r*y+u))-1| *y^2 ≤ 1 := by
  obtain ⟨_,h₀,h₁,h₂,h₃⟩ := small hM hy hr hl
  have hp : 0 < V := by linarith
  have hσ := sq_sqrt hp.le
  have hs : 1/2 ≤ √V := by nlinarith [sqrt_nonneg V]
  have hu : √V ≤ 2 := by nlinarith
  refine ⟨hs,hu,?_,?_,?_,?_⟩
  · have h₄ : 1/8 ≤ √V^3 := by
      convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs 3 using 1
      norm_num
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith : 0 ≤ y) 3),
      h₃,mul_le_mul_of_nonneg_right h₄ hr.le]
  · rw [show y*((r*y+u-r^2*μ)/(r*√V)) =
        (y*u/r-y*r*(μ-y/r))/√V by field_simp;ring,abs_div,abs_of_pos (sqrt_pos.mpr hp),
        div_le_iff₀ (sqrt_pos.mpr hp)]
    apply le_trans (abs_sub _ _)
    rw [abs_div,abs_of_pos hr,abs_mul,abs_mul,abs_of_pos (show 0 < y by positivity),
      abs_of_pos (show 0 < y*r by positivity)]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ
      (show 0 ≤ y*r by positivity)))
    have ht' := mul_le_mul_of_nonneg_left (show y ≤ y^3 from le_self_pow₀ hy (by decide))
      (abs_nonneg u)
    field_simp
    linarith only [h₁,ht',hshift,mul_le_mul_of_nonneg_right hs hr.le]
  · apply le_trans _ h₀
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply le_trans _ hv
    apply le_trans (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ |√V+1| by
      linarith [le_abs_self (√V+1)]))
    rw [← abs_mul,show (√V-1)*(√V+1) = V-1 by nlinarith]
  rw [← exp_add,show y^2/2+(r^2*Λ-y/r*(r*y+u)) = r^2*(Λ-(y/r)^2/2)-y*u/r by field_simp;ring]
  have h₄ : 2*|r^2*(Λ-(y/r)^2/2)-y*u/r| *y^2 ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_sub _ _) (show 0 ≤ (2:ℝ) by norm_num)) (sq_nonneg y))
    rw [abs_mul,abs_of_nonneg (sq_nonneg r),abs_div,abs_mul,abs_of_pos hr,
      abs_of_pos (show 0 < y by positivity)]
    calc
      _ ≤ 2*(r^2*((y/r)^3*(M+1))+y*|u|/r)*y^2 := by gcongr
      _ ≤ 1 := by field_simp;linarith
  apply le_trans _ h₄
  have h₅ := le_mul_of_one_le_right (show 0 ≤ 2*|r^2*(Λ-(y/r)^2/2)-y*u/r| by positivity)
    (show 1 ≤ y^2 by nlinarith)
  exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_le (by linarith)) (sq_nonneg y)

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite.Laplace
