module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Spiked
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Pivot
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

/-! ## Sections -/

/-! ## GrowthBounds -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
namespace Sections

def root (n : ℕ) := √(√(Real.log n))
def first (n : ℕ) : ℕ := 2^⌈√(Real.log n)⌉₊
def last (n : ℕ) : ℕ := 2^⌈(Real.log n)^((3:ℝ)/4)⌉₊
def rank (e : ℝ) (n : ℕ) := ⌈4*Real.log (first n)/e⌉₊
def count (e : ℝ) (n : ℕ) := ⌊2*rank e n/e⌋₊

variable {n : ℕ} {e : ℝ}

theorem root_limit : Tendsto root atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem identities (hn : 1 ≤ (n:ℝ)) :
    root n^2 = √(Real.log n) ∧ root n^3 = (Real.log n)^((3:ℝ)/4) ∧
    root n^4 = Real.log n := by
  have hp := Real.log_nonneg hn
  have hh : root n^2 = √(Real.log n) := Real.sq_sqrt (Real.sqrt_nonneg _)
  refine ⟨hh,?_,?_⟩
  · unfold root
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp,← Real.rpow_mul_natCast hp]
    norm_num
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,hh,Real.sq_sqrt hp]

theorem log_powers {x : ℝ} (hx : 1 ≤ x) :
    x/2 ≤ Real.log (((2^⌈x⌉₊:ℕ):ℝ)) ∧ Real.log (((2^⌈x⌉₊:ℕ):ℝ)) ≤ 2*x := by
  have hh := Nat.le_ceil x
  have hv := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hw := Stage.Pivot.logtwo
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  constructor <;> nlinarith

theorem scales (hn : 1 ≤ (n:ℝ)) (ht : 2 ≤ root n) :
    Real.log (first n) ∈ Set.Icc (root n^2/2) (2*root n^2) ∧
    Real.log (last n) ∈ Set.Icc (root n^3/2) (2*root n^3) := by
  obtain ⟨h₁,h₂,_⟩ := identities hn
  unfold first last
  rw [← h₁,← h₂]
  have hx : 1 ≤ root n := by linarith
  exact ⟨log_powers (one_le_pow₀ hx),log_powers (one_le_pow₀ hx)⟩

theorem subpower (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Real.log (first n) ≤ a*Real.log n ∧
      Real.log (last n) ≤ a*Real.log n := by
  filter_upwards [large 1,root_limit.eventually (eventually_ge_atTop 2),
    root_limit.eventually (eventually_ge_atTop (2/a))] with n hn ht hv
  obtain ⟨h₁,h₂⟩ := scales hn ht
  have hh := (div_le_iff₀ ha).mp hv
  have hi : 2*root n^3 ≤ a*Real.log n := by
    rw [← (identities hn).2.2]
    have ht' : 0 < root n := by linarith
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ root n^3 by positivity)]
  exact ⟨h₁.2.trans (le_trans (by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (root n))]
    : 2*root n^2 ≤ 2*root n^3) hi),h₂.2.trans hi⟩

theorem count_bound (he : 0 < e) (hu : e ≤ 1/20)
    (hn : 1 ≤ (n:ℝ)) (ht : 2 ≤ root n) :
    (rank e n:ℝ) ≤ 9*root n^2/e ∧ (count e n:ℝ) ≤ 18*root n^2/e^2 ∧
      2 ≤ (rank e n:ℝ) ∧ √(Real.log n) ≤ (rank e n:ℝ) := by
  have hs := (scales hn ht).1
  have hb : 0 < Real.log (first n) := by nlinarith [hs.1]
  have hh : 4*Real.log (first n) ≤ rank e n*e := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hv : (rank e n:ℝ) ≤ 9*root n^2/e := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ 4*Real.log (first n)/e by positivity)).le.trans ?_
    field_simp
    nlinarith [hs.2]
  refine ⟨hv,?_,?_,?_⟩
  · refine (Nat.floor_le (by positivity : 0 ≤ 2*rank e n/e)).trans ?_
    field_simp at hv ⊢
    linarith
  · nlinarith [hs.1]
  rw [← (identities hn).1]
  nlinarith [hs.1,Nat.cast_nonneg (α:=ℝ) (rank e n)]

theorem rank_margin (he : 0 < e) (hu : e ≤ 1/20) (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C*(rank e n:ℝ) ≤ Real.log (last n) ∧
      C*(count e n:ℝ) ≤ Real.log (last n) := by
  have hp : 0 < C := by linarith
  filter_upwards [large 1,root_limit.eventually (eventually_ge_atTop 2),
    root_limit.eventually (eventually_ge_atTop (36*C/e^2))] with n hn ht hv
  obtain ⟨ha,hb,_⟩ := count_bound he hu hn ht
  have hh : C*(18*root n^2/e^2) ≤ Real.log (last n) := by
    refine le_trans ?_ (scales hn ht).2.1
    field_simp at hv ⊢
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (root n))]
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ha hp.le) (le_trans ?_ hh),
    le_trans (mul_le_mul_of_nonneg_left hb hp.le) hh⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (root n))]

end Sections
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Margins -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections
variable {n k : ℕ} {e : ℝ}

instance : NeZero (last n) := ⟨by unfold last;positivity⟩
instance : NeZero (first n) := ⟨by unfold first;positivity⟩

structure Margin (e : ℝ) (n : ℕ) : Prop where
  dim : 2 ≤ (n:ℝ)
  small₁ : (first n:ℝ) ≤ n
  small₂ : (last n:ℝ) ≤ n
  ranklow : 2 ≤ (rank e n:ℝ)
  grid : √(Real.log n) ≤ (rank e n:ℝ)
  large : 10000 ≤ Real.log (last n)
  tiny : (count e n:ℝ) ≤ n
  rate : 4000*(rank e n:ℝ) ≤ Real.log (last n)*e^3
  uniform : (count e n:ℝ)*Real.log 9 ≤ e^3*Real.log (last n)/10000
  schur : (count e n:ℝ)*Real.log 65 ≤ Real.log (last n)/2000
  schur' : (count e n:ℝ) ≤ Real.log (last n)/10

theorem margin (he : 0 < e) (hu : e ≤ 1/20) : ∀ᶠ n : ℕ in atTop, Margin e n := by
  have hv : e^3 ≤ 1 := pow_le_one₀ he.le (by linarith)
  filter_upwards [large 2,subpower 1 zero_lt_one,
    rank_margin he hu (1000000/e^3) ((le_div_iff₀ (by positivity)).mpr (by linarith)),
    root_limit.eventually (eventually_ge_atTop 2)] with n hn hs hr ht
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨_,_,h₂,h₃⟩ := count_bound he hu (by linarith) ht
  obtain ⟨h₄,h₅⟩ := hr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₄ h₅
  obtain ⟨ha,hb⟩ := hs
  rw [one_mul] at ha hb
  have hx : 1000000*(rank e n:ℝ) ≤ Real.log (last n) := h₄.trans
    (mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (last n))))) hv)
  have hw : 1000000*(count e n:ℝ) ≤ Real.log (last n) := h₅.trans
    (mul_le_of_le_one_right (by linarith) hv)
  have ht' := Real.log_le_sub_one_of_pos hp
  have hi (B : ℕ) [NeZero B] : 0 < (B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  refine ⟨hn,(Real.log_le_log_iff (hi _) hp).mp ha,(Real.log_le_log_iff (hi _) hp).mp hb,
    h₂,h₃,by linarith,by linarith,by linarith,?_,?_,by linarith⟩
  · linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9))
      (Nat.cast_nonneg (α:=ℝ) (count e n))]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<65))
    (Nat.cast_nonneg (α:=ℝ) (count e n))]

theorem Margin.lu (h : Margin e n) (hk : k ≤ count e n) :
    (Block.copies k (last n)).real {w | ¬ Block.Verified (Real.log (last n)) w} ≤
      2*(last n:ℝ)^(-(1:ℝ)/200) := by
  have hb : 0 < (last n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hk' : (k:ℝ) ≤ count e n := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hb,show Real.log (last n)*(-(1:ℝ)/200) = -Real.log (last n)/200 by ring]
  exact Block.projected_tail h.large (Real.exp_log hb).symm
    ((mul_le_mul_of_nonneg_right hk' (Real.log_nonneg (by norm_num))).trans h.schur)
    (hk'.trans h.schur')

theorem Margin.op (h : Margin e n) (hk : k ≤ count e n) (he : 0 < e)
    {l : ℕ} {p : ℝ} {a : Fin l → ℝ}
    (hp : 0 < p) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p)
    (ht : (∑ i, a i) ≤ 2*p*rank e n) :
    (rows l k).real {Z | ¬ Uniform a Z (e^3*Real.log (last n)/100*p)} ≤
      Real.exp (-e^3*Real.log (last n)/2500) :=
  uniform_tail ha hp he (by linarith [h.large]) ht h.rate
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ count e n)
      (Real.log_nonneg (by norm_num))).trans h.uniform)

theorem Margin.rounding (h : Margin e n) (he : 0 < e) (hu : e ≤ 1/20) :
    (first n:ℝ)*((n:ℝ)^45)⁻¹ ≤ 1/(n:ℝ)^10 ∧
    2*(first n:ℝ)*resolution n ≤ 1/(n:ℝ)^10 ∧
    (count e n:ℝ)*last n*((n:ℝ)^45)⁻¹ ≤ Real.exp (-e^3*Real.log (last n)/400)/n ∧
    (last n:ℝ)^2*resolution n ≤ Real.exp (-e^3*Real.log (last n)/400)/n := by
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hp : 0 < (n:ℝ) := by linarith
  have ht : Real.sqrt n ≤ n := by
    apply le_of_sq_le_sq _ hp.le
    rw [Real.sq_sqrt hp.le];nlinarith
  have hs : 1/(n:ℝ)^2 ≤ Real.exp (-e^3*Real.log (last n)/400)/n := by
    have hb : 0 < (last n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [show 1/(n:ℝ)^2 = (n:ℝ)⁻¹/n by field_simp]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_inv,Real.log_exp]
    linarith [mul_le_mul_of_nonneg_right (pow_le_one₀ he.le (by linarith) (n:=3))
      (by linarith [h.large] : 0 ≤ Real.log (last n)),Real.log_le_log hb h.small₂,h.large]
  have hd : resolution n ≤ 1/(n:ℝ)^14 := by
    unfold resolution;field_simp
    exact ht
  refine ⟨?_,?_,le_trans ?_ hs,le_trans ?_ hs⟩
  · rw [← div_eq_mul_inv]
    field_simp
    exact h.small₁.trans (le_self_pow₀ hn (by decide))
  · refine (mul_le_mul (show 2*(first n:ℝ) ≤ n*n from
      mul_le_mul h.dim h.small₁ (by positivity) hp.le) hd
      (by unfold resolution; positivity) (by positivity)).trans ?_
    field_simp
    nlinarith
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul h.tiny h.small₂
      (by positivity) hp.le) (by positivity : 0 ≤ ((n:ℝ)^45)⁻¹)).trans ?_
    field_simp
    exact one_le_pow₀ hn
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h.small₂ 2) hd
    (by unfold resolution; positivity) (by positivity)).trans ?_
  field_simp
  exact one_le_pow₀ hn

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections

/-! ## Storage -/

/-! ## Storage -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections

def step (e : ℝ) (n : ℕ) := 2*(1-8*e)*Real.log (first n)/n
def steps (L e : ℝ) (n : ℕ) := ⌈L/step e n⌉₊+1
def pad (L e : ℝ) (n : ℕ) := ⌈e*steps L e n⌉₊
def pool (L e : ℝ) (n : ℕ) := steps L e n + pad L e n
def mass (η : ℝ) (n : ℕ) := (n:ℝ)^2*Real.log (128*(n:ℝ)^3/η)
def zeroMass (L : ℝ) (n : ℕ) := L*(n:ℝ)^3
def copies₁ (L e X d : ℝ) (n : ℕ) := ⌈X/(d*pad L e n*Real.log n)⌉₊
def copies₂ (e X : ℝ) (n : ℕ) := ⌈5000*X/(e^3*Real.log (last n))⌉₊
def exact₁ (L e : ℝ) (n : ℕ) :=
  ⌈12*L*(n:ℝ)^3/(e*pad L e n*(first n:ℝ)^(e/2))⌉₊
def exact₂ (L e : ℝ) (n : ℕ) := ⌈800*L*(n:ℝ)^3/(e^3*Real.log (last n))⌉₊
def entries (L e : ℝ) (n m₁ m₂ : ℕ) :=
  n*(m₁*pool L e n*first n + m₂*count e n*last n)

variable {n m₁ m₂ : ℕ} {L e X d η : ℝ}

structure Sized (L e X : ℝ) (n : ℕ) : Prop extends Margin e n where
  t : 2 ≤ root n
  Lpos : 0 < L
  pos : 0 < e
  small : e ≤ 1/20
  floor : 2*L*n + 3*root n^2 ≤ X
  growth : (n:ℝ) ≤ X

theorem Sized.limits (h : Sized L e X n) :
    0 < (pad L e n:ℝ) ∧ (pad L e n:ℝ)*root n^2 ≤ X ∧
      (pool L e n:ℝ)*e ≤ 2*pad L e n ∧ root n^3 ≤ X ∧ (first n:ℝ) ≤ last n := by
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hn' : 0 < (n:ℝ) := by linarith
  have he := h.pos
  have hu := h.small
  have ht := h.t
  have ht' : 0 < root n := by linarith
  have hl := h.Lpos
  obtain ⟨h₁,h₂⟩ := scales hn ht
  have hd : root n^2/(2*n) ≤ step e n := by
    unfold step;field_simp
    nlinarith [h₁.1,mul_le_mul_of_nonneg_right hu (by nlinarith [h₁.1] : 0 ≤ Real.log (first n))]
  have hd' := (show 0 < root n^2/(2*n) by positivity).trans_le hd
  have hm : 0 < (steps L e n:ℝ) := by unfold steps; positivity
  have hp : e*steps L e n ≤ pad L e n := Nat.le_ceil _
  have hs : 0 < (pad L e n:ℝ) := (mul_pos he hm).trans_le hp
  have hb : (steps L e n:ℝ) ≤ L/(root n^2/(2*n))+2 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ L/step e n)
    rw [steps,Nat.cast_add,Nat.cast_one]
    linarith [div_le_div_of_nonneg_left hl.le (by positivity) hd]
  refine ⟨hs,?_,?_,?_,?_⟩
  · have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ e*steps L e n)
    change (pad L e n:ℝ) < _ at hh
    have hv : (pad L e n:ℝ) ≤ L/(root n^2/(2*n))+3 := by
      nlinarith
    refine le_trans ?_ h.floor
    exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)
  · rw [pool,Nat.cast_add]
    nlinarith
  · have hv := Real.log_le_sub_one_of_pos hn'
    rw [← (identities hn).2.2] at hv
    linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ root n^3),h.growth]
  rw [first,last]
  push_cast
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.ceil_mono
  rw [← (identities hn).1,← (identities hn).2.1]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (root n))]

def Fit (L e X : ℝ) (n m₁ m₂ : ℕ) :=
  (m₁:ℝ)*pad L e n*root n^2 ≤ 49*X/e^2 ∧ (m₂:ℝ)*root n^3 ≤ 10001*X/e^3

theorem Sized.fit (h : Sized L e X n) (hd : 1/2 ≤ d) :
    Fit L e X n (copies₁ L e X d n) (copies₂ e X n) := by
  obtain ⟨hs,hs',_,hh,_⟩ := h.limits
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hx : 0 < X := by linarith [h.growth]
  have ht : 0 < root n := by linarith [h.t]
  have he := h.pos
  have hu : e ≤ 1 := by linarith [h.small]
  have hv := (scales hn h.t).2.1
  have hb : 0 < Real.log (last n) := by linarith [h.large]
  have hl : 0 < Real.log n := by rw [← (identities hn).2.2];positivity
  have hd' : 0 < d := by linarith
  constructor
  · have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ X/(d*pad L e n*Real.log n))
    have h₂ : X/(d*pad L e n*Real.log n) ≤ 2*X/(pad L e n*root n^2) := by
      rw [← (identities hn).2.2]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (root n)),h.t]
    have h₃ : (copies₁ L e X d n:ℝ)*pad L e n*root n^2 ≤ 3*X := by
      have hi := mul_le_mul_of_nonneg_right
        ((h₁.trans_le (add_le_add_left h₂ _)).le) (show 0 ≤ pad L e n*root n^2 by positivity)
      rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at hi
      unfold copies₁;linarith
    refine h₃.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (pow_le_one₀ he.le hu (n:=2)) hx.le]
  have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 5000*X/(e^3*Real.log (last n)))
  have h₂ : 5000*X/(e^3*Real.log (last n))*root n^3 ≤ 10000*X/e^3 := by
    field_simp;linarith
  have h₃ := mul_le_mul_of_nonneg_right h₁.le (by positivity : 0 ≤ root n^3)
  rw [add_mul,one_mul] at h₃
  have h₄ : X ≤ X/e^3 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hx.le (pow_le_one₀ he.le hu)
  exact (h₃.trans (add_le_add h₂ (hh.trans h₄))).trans_eq (by ring)

theorem Sized.exact (h : Sized L e (zeroMass L n) n) :
    Fit L e (zeroMass L n) n (exact₁ L e n) (exact₂ L e n) := by
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hn' : 0 < (n:ℝ) := by linarith
  have ht : 0 < root n := by linarith [h.t]
  have he := h.pos
  have hu : e ≤ 1 := by linarith [h.small]
  have hl := h.Lpos
  have hb : 0 < (first n:ℝ) := by unfold first; positivity
  have hc : 0 < Real.log (last n) := by linarith [h.large]
  obtain ⟨hs,hs',_⟩ := h.limits
  constructor
  · have hv : e*root n^2/4 ≤ (first n:ℝ)^(e/2) := by
      rw [Real.rpow_def_of_pos hb]
      linarith [Real.add_one_le_exp (Real.log (first n)*(e/2)),
        mul_le_mul_of_nonneg_left (scales hn h.t).1.1 he.le]
    have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤
      12*L*(n:ℝ)^3/(e*pad L e n*(first n:ℝ)^(e/2)))
    have h₂ : 12*L*(n:ℝ)^3/(e*pad L e n*(first n:ℝ)^(e/2))*(pad L e n*root n^2)
        ≤ 48*zeroMass L n/e^2 := by unfold zeroMass;field_simp;linarith
    have h₃ := mul_le_mul_of_nonneg_right h₁.le (by positivity : 0 ≤ pad L e n*root n^2)
    rw [add_mul,one_mul] at h₃
    have h₄ : zeroMass L n ≤ zeroMass L n/e^2 := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (by unfold zeroMass;positivity) (pow_le_one₀ he.le hu)
    rw [mul_assoc]
    exact (h₃.trans (add_le_add h₂ (hs'.trans h₄))).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (show (exact₂ L e n:ℝ) ≤ copies₂ e (zeroMass L n) n by
    apply Nat.cast_le.mpr
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold zeroMass
    linarith [mul_pos hl (pow_pos hn' 3)]) (by positivity : 0 ≤ root n^3)).trans
      (h.fit (d:=1) (by norm_num)).2

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections

/-! ## EntryCount -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections
variable {n m₁ m₂ : ℕ} {L e X η : ℝ}

theorem Sized.cost (h : Sized L e X n) (hf : Fit L e X n m₁ m₂) :
    (entries L e n m₁ m₂:ℝ) ≤ 200000*X*n*last n/(e^5*root n) := by
  obtain ⟨hs,_,hh,_,hb⟩ := h.limits
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hx : 0 < X := by linarith [h.growth]
  have ht : 0 < root n := by linarith [h.t]
  have he := h.pos
  have hu : e ≤ 1 := by linarith [h.small]
  have ha : (m₁:ℝ)*pool L e n*first n ≤ 98*X*last n/(e^5*root n) := by
    have h₁ := (le_div_iff₀ (by positivity)).mp hf.1
    have h₂ : (m₁:ℝ)*pool L e n*e^5*root n ≤ 98*X := by
      have hi : e^4*root n ≤ e^2*root n^2 := by
        rw [show e^4 = e^2*e^2 by ring,mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [h.t,pow_le_one₀ he.le hu (n:=2)]) (sq_nonneg _)
      refine le_trans (le_of_eq (show (m₁:ℝ)*pool L e n*e^5*root n =
        m₁*(pool L e n*e)*(e^4*root n) by ring)) ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (m₁:ℝ))) hi
        (by positivity) (by positivity)).trans ?_
      linarith
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul h₂ hb (by positivity) (by positivity)]
  have hd : (m₂:ℝ)*count e n*last n ≤ 180018*X*last n/(e^5*root n) := by
    have h₁ : (m₂:ℝ) ≤ 10001*X/e^3/root n^3 :=
      (le_div_iff₀ (by positivity)).mpr hf.2
    have hh' := mul_le_mul h₁ (count_bound he h.small hn h.t).2.1 (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℝ) (last n))).trans_eq
      (by field_simp;ring)
  unfold entries
  push_cast
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hd) (Nat.cast_nonneg (α:=ℝ) n)).trans ?_
  field_simp
  linarith

theorem eventually_sized (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Sized L e (mass η n) n ∧ Sized L e (zeroMass L n) n := by
  filter_upwards [margin he hu,root_limit.eventually (eventually_ge_atTop 2),
    large (2*L+3),large (1/L)] with n h ht hv hw
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hp : 0 < (n:ℝ) := by linarith
  have ht' : root n^2 ≤ n := by
    have hh := Real.log_le_sub_one_of_pos hp
    rw [← (identities hn).2.2] at hh
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ root n^2 by nlinarith) (sq_nonneg (root n))]
  have hm : (n:ℝ)^2 ≤ mass η n := by
    apply le_mul_of_one_le_right (sq_nonneg _)
    rw [Real.le_log_iff_exp_le (by positivity)]
    have ha := Real.exp_one_lt_d9
    rw [le_div_iff₀ hη]
    linarith [one_le_pow₀ hn (n:=3),mul_le_of_le_one_right (Real.exp_pos 1).le hη']
  have hz : (n:ℝ)^2 ≤ zeroMass L n := by
    unfold zeroMass
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mp hw) (sq_nonneg (n:ℝ))]
  have hh : 2*L*n+3*root n^2 ≤ (n:ℝ)^2 := by nlinarith
  exact ⟨⟨h,ht,hL,he,hu,hh.trans hm,by nlinarith⟩,⟨h,ht,hL,he,hu,hh.trans hz,by nlinarith⟩⟩

def codeBits (n : ℕ) := 1 + Stage.Pivot.width (11*(n:ℝ)^16)

theorem mesh_storage (hn : 1 ≤ (n:ℝ)) (x : ℝ) :
    let y := max (-cutoff n) (min (cutoff n) x)
    let m := round (y/(1/(n:ℝ)^15))
    |(m:ℝ)| < (2:ℝ)^(codeBits n - 1) ∧
      Stage.roundTo (1/(n:ℝ)^15) y = (1/(n:ℝ)^15)*m := by
  intro y m
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 0 ≤ cutoff n := by unfold cutoff; positivity
  have hl : |y| ≤ 10*n := by
    have hv : cutoff n ≤ 10*n := by
      unfold cutoff
      gcongr
      apply le_of_sq_le_sq _ hp.le
      rw [Real.sq_sqrt (Real.log_nonneg hn)]
      nlinarith [Real.log_le_sub_one_of_pos hp]
    unfold y
    rw [abs_le]
    exact ⟨le_max_of_le_left (by linarith),max_le (by linarith) ((min_le_left _ _).trans hv)⟩
  have hi : |y/(1/(n:ℝ)^15)| ≤ 10*(n:ℝ)^16 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 1/(n:ℝ)^15)]
    exact (div_le_div_of_nonneg_right hl (by positivity)).trans_eq (by field_simp)
  have hu := abs_sub_round (y/(1/(n:ℝ)^15))
  rw [abs_le] at hu hi
  change -_ ≤ _ - (m:ℝ) ∧ _ - (m:ℝ) ≤ _ at hu
  refine ⟨?_,rfl⟩
  rw [codeBits,Nat.add_sub_cancel_left]
  apply lt_of_lt_of_le _ (Stage.Pivot.width_bound (by positivity)).1
  rw [abs_lt]
  constructor <;> linarith [one_le_pow₀ hn (n:=16)]

theorem bits_bound (hn : 1 ≤ (n:ℝ)) : (codeBits n:ℝ) ≤ 30+32*Real.log n := by
  have hp : 0 < (n:ℝ) := by linarith
  have hx := Real.log_le_log (by positivity : 0 < 11*(n:ℝ)^16+1)
    (show 11*(n:ℝ)^16+1 ≤ 12*(n:ℝ)^16 by linarith [one_le_pow₀ hn (n:=16)])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hx
  norm_num at hx
  have hl := Stage.Pivot.logtwo
  have hu := (Stage.Pivot.width_bound (by positivity : 0 ≤ 11*(n:ℝ)^16)).2
  have hi : Real.log (11*(n:ℝ)^16+1)/Real.log 2 ≤ 26+32*Real.log n := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.log_nonneg hn,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  rw [codeBits,Nat.cast_add,Nat.cast_one]
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections

/-! ## Description -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections
variable {n m₁ m₂ : ℕ} {L e X η C δ : ℝ}

theorem subpoly (C : ℝ) (k : ℕ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log n)^k * last n ≤ (n:ℝ)^δ := by
  let a := δ/2
  have ha : 0 < a := half_pos hd
  have ht : Tendsto (fun n : ℕ => a*Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul (C/a^k)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    subpower a ha,large 1] with n hn hs hn'
  change C/a^k*((a*Real.log n)^k*Real.exp (-(a*Real.log n))) < 1 at hn
  rw [Real.exp_neg,mul_pow,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    ← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at hn
  have hb : 0 < (last n:ℝ) := by unfold last; positivity
  have hl := (Real.log_le_iff_le_exp hb).mp hs.2
  exact (mul_le_mul hn.le hl hb.le (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add,Real.rpow_def_of_pos (by linarith)]; congr 1; unfold a;ring)

theorem stored (h : Sized L e X n) (hf : Fit L e X n m₁ m₂)
    (hl : 1 ≤ Real.log n) (hc : 0 < C) (d : ℕ)
    (hx : X ≤ C*(n:ℝ)^d*Real.log n)
    (hu : 12400000*C/e^5*Real.log n^2 * last n ≤ (n:ℝ)^δ) :
    (codeBits n:ℝ)*entries L e n m₁ m₂ ≤ (n:ℝ)^(d+1+δ) := by
  have he := h.pos
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 0 < root n := by linarith [h.t]
  have hb : 0 < Real.log n := by linarith
  have hh : (entries L e n m₁ m₂:ℝ) ≤ 200000*(C*n^d*Real.log n)*n*last n/e^5 := by
    refine (h.cost hf).trans ?_
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith [h.t]))
  refine (mul_le_mul (show (codeBits n:ℝ) ≤ 62*Real.log n from by linarith [bits_bound hn])
    hh (by positivity) (by positivity)).trans ?_
  rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_natCast,Real.rpow_one]

  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)^d*n))

theorem description (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20)
    (hη : 0 < η) (hη' : η ≤ 1) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (∀ a : ℝ, 1/2 ≤ a → (codeBits n:ℝ)*
        entries L e n (copies₁ L e (mass η n) a n) (copies₂ e (mass η n) n)
          ≤ (n:ℝ)^(3+δ)) ∧
      (codeBits n:ℝ)*entries L e n (copies₁ L e (zeroMass L n) (1/2) n)
        (copies₂ e (zeroMass L n) n) ≤ (n:ℝ)^(4+δ) ∧
      (codeBits n:ℝ)*entries L e n (exact₁ L e n) (exact₂ L e n) ≤ (n:ℝ)^(4+δ) := by
  let C := Real.log (128/η)+3
  have hc : 0 ≤ Real.log (128/η) := Real.log_nonneg ((one_le_div hη).mpr (by linarith))
  have hc' : 0 < C := by unfold C;linarith
  filter_upwards [eventually_sized hL he hu hη hη',subpoly (12400000*C/e^5) 2 hd,
    subpoly (12400000*L/e^5) 2 hd,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n h hi hj hl
  change 1 ≤ Real.log n at hl
  have hn : 0 < (n:ℝ) := by linarith [h.1.dim]
  have hx : mass η n ≤ C*(n:ℝ)^2*Real.log n := by
    rw [mass,show 128*(n:ℝ)^3/η=128/η*(n:ℝ)^3 by ring,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    unfold C
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hc hl) (sq_nonneg (n:ℝ))]
  have hy : zeroMass L n ≤ L*(n:ℝ)^3*Real.log n :=
    le_mul_of_one_le_right (by unfold zeroMass;positivity) hl
  refine ⟨fun a ha => ?_,?_,?_⟩
  · convert stored h.1 (h.1.fit ha) hl hc' 2 hx hi using 1
    norm_num
  · convert stored h.2 (h.2.fit (d:=1/2) le_rfl) hl hL 3 hy hj using 1
    norm_num
  convert stored h.2 h.2.exact hl hL 3 hy hj using 1
  norm_num

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sections

/-! ## Cholesky -/

/-! ## Cholesky -/

open Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

variable {k : ℕ}

def value (A : Mat k) (x : Vec k) := ∑ i, ∑ j, x i * x j * A i j
def PSD (A : Mat k) := ∀ x, 0 ≤ value A x
def Sym (A : Mat k) := ∀ i j, A i j = A j i
def tailBlock (A : Mat (k+1)) : Mat k := Matrix.of (fun i j => A i.succ j.succ)
def rowDot (A : Mat (k+1)) (x : Vec k) := ∑ i, x i * A 0 i.succ
def schur (A : Mat (k+1)) : Mat k :=
  Matrix.of fun i j => A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0

theorem split (A : Mat (k+1)) (h : Sym A) (x : Vec (k+1)) :
    value A x = x 0 ^ 2 * A 0 0 + 2*x 0 * rowDot A (fun i => x i.succ)
       + value (tailBlock A) (fun i => x i.succ) := by
  unfold value rowDot tailBlock
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [of_apply,Fin.sum_univ_succ,Finset.sum_add_distrib]
  have hx : ∑ i : Fin k, x i.succ * x 0 * A i.succ 0 =
      ∑ i : Fin k, x 0 * x i.succ * A 0 i.succ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h i.succ 0,mul_comm (x i.succ)]
  rw [hx]
  simp_rw [mul_assoc (x 0),← Finset.mul_sum]
  ring

theorem reduced (A : Mat (k+1)) (x : Vec k) :
    value (schur A) x = value (tailBlock A) x - (rowDot A x)^2/A 0 0 := by
  unfold value schur tailBlock rowDot
  simp only [of_apply,mul_sub,Finset.sum_sub_distrib,sq,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem split_cons (A : Mat (k+1)) (h : Sym A) (x : Vec k) (r : ℝ) :
    value A (Fin.cons r x) = r^2 * A 0 0 + 2*r*rowDot A x + value (tailBlock A) x := by
  simpa using split A h (Fin.cons r x)

theorem reduce_positive (A : Mat (k+1)) (h : Sym A) (hp : 0 < A 0 0) :
    PSD A ↔ PSD (schur A) := by
  constructor
  · intro hh x
    have hx := hh (Fin.cons (-rowDot A x/A 0 0) x)
    rw [split_cons A h] at hx
    rw [reduced]
    convert hx using 1
    field_simp;ring
  intro hh x
  let z := fun i : Fin k => x i.succ
  have hx := hh z
  rw [reduced] at hx
  rw [split A h]
  apply le_trans (add_nonneg hx (div_nonneg (sq_nonneg (x 0*A 0 0 + rowDot A z)) hp.le))
  apply le_of_eq
  unfold z
  field_simp;ring

theorem reduce_zero (A : Mat (k+1)) (h : Sym A) (hz : A 0 0 = 0) :
    PSD A ↔ (∀ i : Fin k, A 0 i.succ = 0) ∧ PSD (tailBlock A) := by
  constructor
  · intro hh
    constructor
    · intro i
      by_contra hx
      let z : Vec k := fun j => if j = i then 1 else 0
      have he : rowDot A z = A 0 i.succ := by simp [rowDot,z]
      have hv := hh (Fin.cons (-(value (tailBlock A) z + 1)/(2*A 0 i.succ)) z)
      rw [split_cons A h,he,hz,mul_zero,zero_add] at hv
      have hu : 2 * (-(value (tailBlock A) z + 1)/(2*A 0 i.succ)) * A 0 i.succ =
          -(value (tailBlock A) z + 1) := by field_simp
      linarith
    intro x
    simpa [split_cons A h] using hh (Fin.cons (0:ℝ) x)
  rintro ⟨ht,hh⟩ x
  rw [split A h]
  simp only [hz,rowDot,ht,mul_zero,Finset.sum_const_zero,zero_add]
  exact hh _

/-- The division-only form of Cholesky. A zero pivot is allowed if its
remaining row vanishes. That branch needs no division. -/
def checkPSD : {k : ℕ} → Mat k → Bool
  | 0, _ => true
  | k+1, A =>
    if A 0 0 < 0 then false else
    if A 0 0 = 0 then
      if ∀ i : Fin k, A 0 i.succ = 0 then checkPSD (tailBlock A) else false
    else checkPSD (schur A)

theorem checker (A : Mat k) (h : Sym A) : checkPSD A = true ↔ PSD A := by
  induction k with
  | zero => simp [checkPSD,PSD,value]
  | succ k ih =>
    rw [checkPSD]
    split_ifs with hn hz hrow
    · simp only [false_iff]
      intro hp
      have hh := hp (Fin.cons (1:ℝ) (0:Vec k))
      rw [split_cons A h] at hh
      simp [rowDot,value] at hh
      linarith
    · rw [reduce_zero A h hz,ih (tailBlock A) (fun i j => h i.succ j.succ),and_iff_right hrow]
    · rw [reduce_zero A h hz];simp [hrow]
    rw [reduce_positive A h (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)),ih]
    intro i j
    simp only [schur,of_apply]
    rw [h i.succ j.succ,mul_comm (A 0 i.succ)]

/-- Worst case in unit-cost real arithmetic. Each trailing entry uses a
product, quotient and subtraction. A pivot takes two comparisons and a row
scan takes at most k further comparisons. -/
def work : ℕ → ℕ
  | 0 => 0
  | k+1 => work k + 3*k^2 + k + 2

theorem work_bound (k : ℕ) : work k ≤ 2*k^3 := by
  induction k with
  | zero => simp [work]
  | succ k ih => rw [work]; nlinarith

def gramGap (t : ℝ) (E : Mat k) : Mat k :=
  Matrix.of fun i j => (if i = j then (t/8)^2 else 0) - ∑ l, E l i * E l j

theorem gram_sym (t : ℝ) (E : Mat k) : Sym (gramGap t E) := by
  intro i j
  simp only [gramGap,of_apply,eq_comm (a:=i)]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem gram_value (t : ℝ) (E : Mat k) (x : Vec k) :
    value (gramGap t E) x = (t/8*len x)^2 - len (E *ᵥ x)^2 := by
  rw [mul_pow,len_sq,len_sq]
  unfold value gramGap
  simp only [of_apply,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_ite,mul_comm,sq]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Matrix.mulVec,dotProduct,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem op_test {t : ℝ} (ht : 0 < t) (E : Mat k) :
    checkPSD (gramGap t E) = true ↔ small E t := by
  rw [checker _ (gram_sym _ _)]
  unfold PSD small
  apply forall_congr'
  intro x
  rw [gram_value,sub_nonneg]
  exact sq_le_sq₀ (len_nonneg _) (mul_nonneg (by positivity) (len_nonneg _))

/-- Dot products for the Gramian take at most 2k operations per entry.
The remaining scans and diagonal shifts take at most ten per entry. -/
theorem cubic (k : ℕ) : work k + k^2*(2*k+10) ≤ 14*k^3 := by
  have hh : k^2 ≤ k^3 := by
    by_cases h : k = 0
    · simp [h]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith [work_bound k]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

/-! ## Payload -/

open Real Filter Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

variable {k : ℕ} {n b p D C e s R : ℝ} {a : Vec k} {G U : Mat k}
  {β y : Vec k} {m r : Fin k → ℤ}

theorem source_norm (h : Params n e D b p a) (hs : Stable G n b)
    (hx : Loss a (G *ᵥ β-y) n ≤ e/64*D) (hn : 1 ≤ n) (hc : 1 ≤ C)
    (hy : len y^2 ≤ n^2*C*D/(e*p)) :
    len β^2 ≤ 3*n^3*C*D/(e*p*b) := by
  have hn' := h.dim
  have hd := h.target
  have he := h.eps
  have hp := h.cost
  have hb := h.budget
  have hh : n*D/(16*p) ≤ n^2*C*D/(e*p) := by
    field_simp
    nlinarith [h.tiny]
  refine (beta_bound h hs hx).trans ?_
  calc
    _ ≤ n/b * (2*(n^2*C*D/(e*p)) + n^2*C*D/(e*p)) :=
      mul_le_mul_of_nonneg_left (add_le_add (by gcongr) hh) (by positivity)
    _ = _ := by ring

/-- A fixed choice of header width for either distortion regime. -/
structure Budget (n e b D C : ℝ) (a : Vec k) : Prop where
  dim : 768 ≤ n
  rank : (k:ℝ) ≤ n
  factor : 1 ≤ C ∧ C ≤ n
  precision : 1/n ≤ e
  sections : 1 ≤ b ∧ b ≤ n
  eigen : ∀ i, |Real.log (a i)| ≤ n^2/8
  distortion : |Real.log D| ≤ n^2/8

theorem A_bounds (h : Params n e D b p a) (u : Budget n e b D C a) :
    1 ≤ A n k C e ∧ Real.log (A n k C e) ≤ 8*Real.log n := by
  have hn : 1 ≤ n := by linarith [u.dim]
  have hn' := h.dim
  have he := h.eps
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < k by exact_mod_cast h.size)
  have hc := u.factor.1
  unfold A
  constructor
  · rw [one_le_div (by positivity)]
    exact (pow_le_one₀ he.le (by linarith [h.tiny])).trans (by
      repeat' apply one_le_mul_of_one_le_of_one_le <;> first | assumption | norm_num
      exact one_le_pow₀ hk)
  rw [show 8*Real.log n = Real.log (n^8) by rw [Real.log_pow];norm_num]
  apply Real.log_le_log (by positivity)
  calc
    _ ≤ n*n*n^3*n/(1/n)^2 := by
      have := u.rank
      have := u.dim
      have := u.precision
      have := u.factor.2
      gcongr
    _ = _ := by field_simp

theorem exp_bounds (h : Params n e D b p a) (u : Budget n e b D C a)
    (i : Fin k) (hu : 0 < U i i) (hl : Real.sqrt b/Real.sqrt n ≤ U i i)
    (hr : U i i ≤ 2*Real.sqrt b/Real.sqrt n) {r : ℤ}
    (hd : (2:ℝ)^r ∈ Set.Ioc (tolerance n e D a i/(4*U i i)) (tolerance n e D a i/(2*U i i))) :
    |(r:ℝ)| ≤ n^2 := by
  have hn := h.dim
  have hh := u.dim
  have he := h.eps
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < k by exact_mod_cast h.size)
  have hk' := h.size
  have ha := h.positive i
  have hb := h.budget
  have hd' := h.target
  have hx := abs_le.mp (u.eigen i)
  have hy := abs_le.mp u.distortion
  have hv : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h₁ := Real.log_le_sub_one_of_pos hn
  have h₂ := Real.log_le_sub_one_of_pos hk'
  have h₃ := Real.log_le_sub_one_of_pos hb
  have h₄ := Real.log_le_log (by positivity) u.precision
  rw [one_div,Real.log_inv] at h₄
  refine exponent_cost (by nlinarith) (by positivity) ?_ ?_ (range_sq h i hu hl hr hd)
  all_goals
    simp (disch:=positivity) only [Real.log_div,Real.log_mul,Real.log_pow,Nat.cast_ofNat]
  · nlinarith [u.rank,u.sections.2,Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 by norm_num)]
  nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 16 by norm_num),Real.log_nonneg hk,
    Real.log_nonneg u.sections.1,Real.log_le_sub_one_of_pos he,h.tiny]

theorem packet (h : Params n e D b p a) (u : Budget n e b D C a)
    (hs : Stable G n b) (hx : Loss a (G *ᵥ β-y) n ≤ e/64*D)
    (hy : len y^2 ≤ n^2*C*D/(e*p)) (hs' : 0 ≤ s)
    (hU : ∀ i, Real.sqrt b/Real.sqrt n ≤ U i i ∧ U i i ≤ 2*Real.sqrt b/Real.sqrt n)
    (hd : ∀ i, (2:ℝ)^(r i) ∈ Set.Ioc (tolerance n e D a i/(4*U i i))
      (tolerance n e D a i/(2*U i i)))
    (hm : ∀ i, β i = (m i:ℝ)*2^r i) (ha : ∀ i, a i/p ≤ 1+s*a i)
    (hR : (∑ i, Real.log (1+s*a i)) ≤ R) (hR' : R ≤ n^2) :
    (∀ i, |(r i:ℝ)| < 2^width (4*n^2) ∧ (payload (m i):ℝ) < 2^width (4*n^2) ∧
      |(m i:ℝ)| < 2^payload (m i)) ∧
    (bitCost (n^2) m:ℝ) ≤ R/(2*Real.log 2) + 30*k*Real.log n := by
  have hn := h.dim
  have hb := h.budget
  have hh := u.dim
  have hu (i : Fin k) : 0 < U i i := lt_of_lt_of_le (by positivity) (hU i).1
  have hβ := source_norm h hs hx (by linarith) u.factor.1 hy
  have he (i : Fin k) := exp_bounds h u i (hu i) (hU i).1 (hU i).2 (hd i)
  have hv (i : Fin k) := magnitude h u.factor.1 hβ i (ha i) (hm i)
    (range_sq h i (hu i) (hU i).1 (hU i).2 (hd i)).1
  have ht (i : Fin k) : 1 ≤ 1+s*a i := le_add_of_nonneg_right (mul_nonneg hs' (h.positive i).le)
  have ht' (i : Fin k) : Real.log (1+s*a i) ≤ n^2 :=
    le_trans (Finset.single_le_sum (f:=fun j => Real.log (1+s*a j))
      (fun j _ => Real.log_nonneg (ht j)) (Finset.mem_univ i)) (hR.trans hR')
  obtain ⟨h₁,h₂⟩ := A_bounds h u
  obtain ⟨h₃,h₄⟩ := bit_cost (show 1 ≤ n^2 by nlinarith) h₁ ht
    (h₂.trans (by nlinarith [Real.log_le_sub_one_of_pos hn])) ht' he hv hR
  refine ⟨h₃,h₄.trans (add_le_add_right ?_ _)⟩
  have hl : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le hn).mpr (by linarith [Real.exp_one_lt_three])
  have hz : Real.log (4*n^2+1) ≤ 3*Real.log n := by
    rw [show 3*Real.log n = Real.log (n^3) by rw [Real.log_pow];norm_num]
    apply Real.log_le_log (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg n)]
  rw [mul_comm (30:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

/-! ## Remainder -/

open Real Filter Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
open Gaussian.Sections
variable {k : ℕ} {C e F δ : ℝ}

theorem eventual_headers (he : 0 < e) (hu : e ≤ 1/20) (hc : 1 ≤ C) (F : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ Gaussian.Sections.count e n →
      30*k*Real.log n ≤ δ*n ∧
      ∀ (a : Vec k) (D : ℝ), D ∈ Set.Icc (Real.exp (-F*n)) (2*n) →
      (∀ i, a i ∈ Set.Icc (Real.exp (-F*n)) (2*n)) →
      Budget n e (Real.log (last n)) D C a := by
  filter_upwards [Gaussian.large 768,Gaussian.large (8*F),Gaussian.large C,Gaussian.large (1/e),
    Gaussian.Sections.margin he hu,subpoly (30/δ) 1 (show (0:ℝ) < 1 by norm_num)] with
    n hn hf hc' he' h hs
  intro k hk
  have hn' : 0 < (n:ℝ) := by linarith
  have hl : 0 < (last n:ℝ) := by unfold last;positivity
  have hb := Real.log_le_sub_one_of_pos hl
  have hh : (k:ℝ) ≤ Gaussian.Sections.count e n := by exact_mod_cast hk
  have hm : (k:ℝ) ≤ last n := by linarith [h.schur',h.large]
  have hw (x : ℝ) (hx : x ∈ Set.Icc (Real.exp (-F*n)) (2*n)) :
      |Real.log x| ≤ (n:ℝ)^2/8 := by
    have hv := Real.log_le_log (Real.exp_pos _) hx.1
    rw [Real.log_exp] at hv
    rw [abs_le]
    constructor
    · nlinarith
    nlinarith [hx.2,Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le hx.1)]
  constructor
  · rw [Real.rpow_one,pow_one] at hs
    field_simp at hs
    have hx : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hm hx]
  intro a D hD ha
  exact ⟨hn,hm.trans h.small₂,⟨hc,hc'⟩,by field_simp at he' ⊢;linarith,
    ⟨by linarith [h.large],by linarith [h.small₂]⟩,fun i => hw _ (ha i),hw _ hD⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
