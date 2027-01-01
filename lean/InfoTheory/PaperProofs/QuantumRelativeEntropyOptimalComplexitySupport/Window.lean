module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Chebyshev

/-! Lemma 1. Exact Fourier law for a uniformly shifted phase readout
and its box-convolution coefficients. The argument also covers a single
eigenphase when one of the good and bad subspaces has zero weight. -/
@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped ComplexConjugate
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Window

variable {L q M N : ℕ}

def size (L q : ℕ) := q*(L-1)+1
abbrev Words (L q : ℕ) := Fin q → Fin L
def score (x : Words L q) := ∑ i, (x i).val
def boxes (L q j : ℕ) : ℝ :=
  ((univ.filter (fun x : Words L q => score x = j)).card:ℝ)

lemma score_bound (x : Words L q) : score x ∈ range (size L q) := by
  rw [mem_range,size,Nat.lt_succ_iff]
  exact (sum_le_sum (s:=univ) (f:=fun i => (x i).val) (g:=fun _ => L-1)
    (fun i _ => by have := (x i).isLt; omega)).trans_eq (by simp)

lemma total (L q : ℕ) : ∑ i ∈ range (size L q), boxes L q i = (L:ℝ)^q := by
  have h := sum_fiberwise_of_maps_to' (s:=univ) (fun x _ => score_bound (L:=L) (q:=q) x)
    (fun _ => (1:ℝ))
  simpa [boxes,Words] using h

def energy (M : ℕ) (b : ℕ → ℝ) := ∑ j ∈ range M, b j ^2

lemma energy_lower (hl : 1 ≤ L) (hq : 1 ≤ q) :
    (L:ℝ)^(2*q) ≤ q*L*energy (size L q) (boxes L q) := by
  have h := sq_sum_le_card_mul_sum_sq (s:=range (size L q)) (f:=boxes L q)
  rw [total,card_range,← pow_mul,Nat.mul_comm q 2] at h
  have hs : size L q ≤ q*L := by
    unfold size
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left q hl
    omega
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sum_nonneg fun _ _ => sq_nonneg _))

lemma energy_pos (hl : 1 ≤ L) (hq : 1 ≤ q) : 0 < energy (size L q) (boxes L q) := by
  exact pos_of_mul_pos_right ((show 0 < (L:ℝ)^(2*q) by positivity).trans_le
    (energy_lower hl hq)) (by positivity)

def z (x : ℝ) := Complex.exp (Complex.I * x)
def poly (M : ℕ) (b : ℕ → ℝ) (w : ℂ) := ∑ j ∈ range M, (b j:ℂ)*w^j
def weight (M : ℕ) (b : ℕ → ℝ) (x : ℝ) := ‖poly M b (z x)‖^2

lemma convolution (L q : ℕ) (w : ℂ) :
    poly (size L q) (boxes L q) w = (∑ j ∈ range L, w^j)^q := by
  have h := sum_fiberwise_of_maps_to' (s:=univ) (fun x _ => score_bound (L:=L) (q:=q) x)
    (fun i => w^i)
  calc
    _ = ∑ x : Words L q, w^score x := by simpa [poly,boxes] using h
    _ = ∏ _ : Fin q, ∑ i : Fin L, w^i.val := by
      rw [Fintype.prod_sum]
      simp [score,Finset.prod_pow_eq_pow_sum]
    _ = _ := by simp [Fin.sum_univ_eq_sum_range (fun i => w^i)]

lemma periodic_z : Function.Periodic z (2*π) := by
  intro x
  simp only [z,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_add,Complex.exp_add]
  rw [mul_comm Complex.I (2*_),Complex.exp_two_pi_mul_I,mul_one]

lemma periodic_weight (M : ℕ) (b : ℕ → ℝ) : Function.Periodic (weight M b) (2*π) :=
  fun x => by simp only [weight,periodic_z x]

lemma norm_z (x : ℝ) : ‖z x‖=1 := by simp [z,mul_comm Complex.I]

lemma even_weight (M : ℕ) (b : ℕ → ℝ) (x : ℝ) : weight M b (-x) = weight M b x := by
  have h : poly M b (z (-x)) = conj (poly M b (z x)) := by
    simp [z,poly,← Complex.exp_conj]
  simp [weight,h]

lemma shifted (hN : 0 < N) (θ : ℝ) (M : ℕ) (b : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2*π)) :
    ∑ j ∈ range N, (∫ φ in (0:ℝ)..2*π,
      let x := (2*π*j/N-θ)-φ
      (f x * weight M b x) / N) =
      ∫ x in -π..π, f x * weight M b x := by
  let g := fun x => f x * weight M b x
  have hp : Function.Periodic g (2*π) := fun x => by simp [g,hf x,periodic_weight M b x]
  have he (a : ℝ) : (∫ φ in (0:ℝ)..2*π, g (a-φ)/N) = (∫ x in -π..π, g x)/N := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left]
    have h := hp.intervalIntegral_add_eq (a-2*π) (-π)
    rw [sub_add_cancel,show -π+2*π=π by ring] at h
    rw [sub_zero,h]
  change ∑ j ∈ range N, (∫ φ in (0:ℝ)..2*π, g ((2*π*j/N-θ)-φ)/N) =
      ∫ x in -π..π, g x
  simp only [he,sum_const,card_range,nsmul_eq_mul]
  field_simp

lemma orthogonal (j k : ℕ) :
    (∫ x in -π..π, z x ^ j * conj (z x ^ k)) = if j=k then ((2*π:ℝ):ℂ) else 0 := by
  let f := fun x => z x ^ j * conj (z x ^ k)
  have hp : Function.Periodic f (2*π) := fun x => by simp [f,periodic_z x]
  have h := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π=π by ring,zero_add] at h
  rw [show (∫ x in -π..π, z x ^ j * conj (z x ^ k)) = _ from h]
  let c := ((j:ℂ)-k)*Complex.I
  have hc (x : ℝ) : f x = Complex.exp (c*x) := by
    unfold f z c
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_conj,← Complex.exp_add]
    simp only [map_mul,map_natCast,Complex.conj_I,Complex.conj_ofReal]
    congr 1
    ring
  simp_rw [hc]
  split
  next he => subst k; simp [c]
  next he =>
    have hn : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hn,← hc]
    simp [f,show z (2*π)=1 by simpa [show z 0=1 by simp [z]] using periodic_z 0]

def cross (M : ℕ) (b : ℕ → ℝ) (a : ℕ) :=
  ∑ j ∈ range M, if j+a<M then b j * b (j+a) else 0

lemma fourier (M : ℕ) (b : ℕ → ℝ) (a : ℕ) :
    (∫ x in -π..π, z x ^ a * (weight M b x:ℂ)) = ((2*π*cross M b a:ℝ):ℂ) := by
  let f := fun j k x => (b j:ℂ)*b k*(z x ^ (j+a) * conj (z x ^ k))
  have hc (j k : ℕ) : Continuous (f j k) := by unfold f z; fun_prop
  have he (x : ℝ) : z x ^ a * (weight M b x:ℂ) =
      ∑ j ∈ range M, ∑ k ∈ range M, f j k x := by
    rw [weight,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum,sum_mul]
    simp only [Finset.mul_sum,map_mul,Complex.conj_ofReal]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold f
    rw [pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f:=fun j x => ∑ k ∈ range M, f j k x)
    (fun j _ => (continuous_finsetSum _ fun k _ => hc j k).intervalIntegrable _ _)]
  rw [cross,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hc j k).intervalIntegrable _ _)]
  simp only [f,intervalIntegral.integral_const_mul,orthogonal,mul_ite,mul_zero]
  simp only [sum_ite_eq,mem_range]
  split <;> simp <;> ring

lemma mass (M : ℕ) (b : ℕ → ℝ) :
    (∫ x in -π..π, weight M b x) = 2*π*energy M b := by
  have h := fourier M b 0
  simp only [pow_zero,one_mul,intervalIntegral.integral_ofReal] at h
  have he : cross M b 0 = energy M b := by
    apply sum_congr rfl
    intro j hj
    simp [mem_range.mp hj,sq]
  rwa [he,Complex.ofReal_inj] at h

lemma fourier_real (M : ℕ) (b : ℕ → ℝ) (α : ℝ) :
    (∫ x in -π..π, cos (α+x)*weight M b x) = cos α*(2*π*cross M b 1) := by
  have h := fourier M b 1
  simp only [pow_one] at h
  have he (x : ℝ) : (z α * (z x * weight M b x)).re = cos (α+x)*weight M b x := by
    rw [← mul_assoc,z,z,← Complex.exp_add,← mul_add,← Complex.ofReal_add,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  have hi : IntervalIntegrable (fun x => z α * (z x * weight M b x)) volume (-π) π := by
    apply Continuous.intervalIntegrable
    unfold weight poly z
    fun_prop
  simp_rw [← he]
  have hr : (∫ x in -π..π, (z α * (z x * weight M b x)).re) =
      (∫ x in -π..π, z α * (z x * weight M b x)).re := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
        intervalIntegral.integral_of_le (by linarith [pi_pos])]
    exact integral_re hi.1
  rw [hr,intervalIntegral.integral_const_mul,h,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,z,mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re]

def C (M : ℕ) (b : ℕ → ℝ) := cross M b 1 / energy M b
def estimate (M : ℕ) (b : ℕ → ℝ) (y : ℝ) := (1-cos y / C M b)/2
lemma unbiased (M : ℕ) (b : ℕ → ℝ) (α : ℝ) (hc : 0 < C M b) :
    (∫ x in -π..π, estimate M b (α+x)*weight M b x) = (1-cos α)/2*(2*π*energy M b) := by
  have h₁ : Continuous (weight M b) := by unfold weight poly z; fun_prop
  have h₂ : Continuous fun x => cos (α+x)*weight M b x/C M b := by fun_prop
  have he (x : ℝ) : estimate M b (α+x)*weight M b x =
      (weight M b x - cos (α+x)*weight M b x/C M b)/2 := by unfold estimate; ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_div,fourier_real,mass]
  have hen : energy M b ≠ 0 := by
    intro hh
    simp [C,hh] at hc
  have hd : cross M b 1 = C M b * energy M b :=
    (div_mul_cancel₀ _ hen).symm
  rw [hd]
  field_simp

lemma window_ratio (L q : ℕ) (x : ℝ) :
    weight (size L q) (boxes L q) x * |sin (x/2)|^(2*q) =
      |sin (L*x/2)|^(2*q) := by
  have hh := congrArg norm (geom_sum_mul (z x) L)
  have he : z x ^ L = z (L*x) := by
    rw [z,z,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
    congr 1
    ring
  rw [he,norm_mul,z,z,Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have ht : ‖∑ i ∈ range L, z x ^i‖ * |sin (x/2)| = |sin (L*x/2)| := by
    unfold z
    linarith
  rw [weight,convolution,norm_pow,← pow_mul,Nat.mul_comm q 2,← mul_pow,ht]

lemma pointwise (L q : ℕ) (x : ℝ) (hx : 0 < x) (hx' : x ≤ π) :
    weight (size L q) (boxes L q) x ≤ (π/x)^(2*q) := by
  have h : x/π ≤ |sin (x/2)| := by
    rw [show x/π=2/π * (x/2) by ring]
    exact (mul_le_sin (by positivity) (by linarith)).trans (le_abs_self _)
  have hw : 0 ≤ weight (size L q) (boxes L q) x := by unfold weight; positivity
  apply le_of_mul_le_mul_right _ (show 0 < (x/π)^(2*q) by positivity)
  rw [← mul_pow,div_mul_div_cancel₀ hx.ne',div_self pi_ne_zero,one_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hw).trans
  rw [window_ratio]
  exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)

def width (L : ℕ) := 2*π*exp 1/L

lemma width_bounds (hl : 70 ≤ L) : 0 < width L ∧ width L < 1/4 := by
  have hl' : 70 ≤ (L:ℝ) := by exact_mod_cast hl
  unfold width
  constructor
  · positivity
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [exp_one_lt_d9,pi_lt_d2,pi_pos]

lemma envelope (hq : 2 ≤ q) (δ x : ℝ) (hd : 0 < δ) (hx : δ ≤ x) :
    (π/x)^(2*q) ≤ (π/δ)^(2*q)*δ^2*x^(-2:ℤ) := by
  have hx' := hd.trans_le hx
  have h := pow_le_pow_of_le_one (show 0 ≤ δ/x by positivity)
    ((div_le_one hx').mpr hx) (show 2 ≤ 2*q by omega)
  calc
    _ = (π/δ)^(2*q) * (δ/x)^(2*q) := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (π/δ)^(2*q))).trans_eq
      simp only [mul_pow,inv_pow,zpow_neg,zpow_ofNat,div_eq_mul_inv,mul_assoc]

open scoped Interval in
lemma tail (hq : 2 ≤ q) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ π) (L : ℕ) :
    (∫ x in δ..π, weight (size L q) (boxes L q) x) ≤ (π/δ)^(2*q)*δ := by
  let k := (π/δ)^(2*q)*δ^2
  have hn : (0:ℝ) ∉ [[δ,π]] := Set.notMem_uIcc_of_lt hd pi_pos
  have hi : IntervalIntegrable (fun x => k*x^(-2:ℤ)) volume δ π := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_id.zpow₀ (-2) (fun x hx => .inl (ne_of_mem_of_not_mem hx hn)))
  have hc : Continuous (weight (size L q) (boxes L q)) := by unfold weight poly z; fun_prop
  apply (intervalIntegral.integral_mono_on hd' (hc.intervalIntegrable _ _) hi
    (fun x hx => (pointwise L q x (hd.trans_le hx.1) hx.2).trans (envelope hq _ _ hd hx.1))).trans
  rw [intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by decide,hn⟩)]
  norm_num
  calc
    _ = k*(δ⁻¹-π⁻¹) := by ring
    _ ≤ k*δ⁻¹ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by unfold k; positivity)
    _ = _ := by unfold k; field_simp

lemma exponential_factor (hq : 2 ≤ q) : 2*exp 1*q ≤ (2:ℝ)^(2*q) := by
  induction q,hq using Nat.le_induction with
  | base => norm_num; linarith [exp_one_lt_d9]
  | succ q hq ih =>
    rw [Nat.cast_succ,Nat.mul_succ,pow_add]
    have ht : 2 ≤ (q:ℝ) := by exact_mod_cast hq
    nlinarith [exp_pos 1]

lemma width_tail (hl : 70 ≤ L) (hq : 2 ≤ q) :
    (∫ x in width L..π, weight (size L q) (boxes L q) x) ≤
      π * energy (size L q) (boxes L q) * exp (-(2*q)) := by
  obtain ⟨hd,hd'⟩ := width_bounds hl
  have hq' : 1 ≤ q := by omega
  have hl' : 1 ≤ L := by omega
  have hδ : π/width L = L/(2*exp 1) := by unfold width; field_simp
  have he : exp (-(2*(q:ℝ))) = ((exp 1)^(2*q))⁻¹ := by
    rw [exp_neg,← exp_nat_mul]
    push_cast
    ring_nf
  apply (tail hq _ hd (by linarith [pi_gt_three]) L).trans
  rw [hδ,he,div_pow,mul_pow,width]
  have hb := energy_lower hl' hq'
  have hpos := energy_pos hl' hq'
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (exponential_factor hq)
    (show 0 ≤ L*energy (size L q) (boxes L q) by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*exp 1 by positivity)]

lemma half_mass (f : ℝ → ℝ) (hc : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ x in -π..π, f x) = 2 * ∫ x in (0:ℝ)..π, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),two_mul]
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=π) f
  simp_rw [he,neg_zero] at h
  rw [h]

lemma C_lower (hl : 70 ≤ L) (hq : 2 ≤ q) :
    1 - (width L)^2/2 - 2*exp (-(2*q)) ≤ C (size L q) (boxes L q) := by
  let M := size L q
  let b := boxes L q
  let w := weight M b
  let δ := width L
  have hw : Continuous w := by unfold w weight poly z; fun_prop
  have hw' (x) : 0 ≤ w x := sq_nonneg _
  have hc : Continuous fun x => cos x * w x := by fun_prop
  have h₁ : (∫ x in (0:ℝ)..π, w x) = π*energy M b := by
    have h := mass M b
    rw [half_mass w hw (even_weight M b)] at h
    linarith
  have h₂ : (∫ x in (0:ℝ)..π, cos x * w x) = π*cross M b 1 := by
    have h := fourier_real M b 0
    simp only [zero_add,cos_zero,one_mul] at h
    rw [half_mass _ hc (fun x => by simp [w,even_weight])] at h
    linarith
  obtain ⟨hd,hd'⟩ := width_bounds hl
  have hπ : δ ≤ π := by unfold δ; linarith [pi_gt_three]
  let c := 1-δ^2/2
  have h₃ : c*(∫ x in (0:ℝ)..δ, w x) ≤ ∫ x in (0:ℝ)..δ, cos x*w x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hd.le
      ((continuous_const.mul hw).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (hw' x)
    have hs : x^2 ≤ δ^2 := pow_le_pow_left₀ hx.1 hx.2 _
    linarith [one_sub_sq_div_two_le_cos (x:=x)]
  have h₄ : (c-2)*(∫ x in δ..π, w x) ≤ ∫ x in δ..π, cos x*w x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hπ
      ((continuous_const.mul hw).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro x _
    apply mul_le_mul_of_nonneg_right _ (hw' x)
    dsimp [c]
    linarith [neg_one_le_cos x,sq_nonneg δ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ δ)
    (hw.intervalIntegrable δ _)] at h₁
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ δ)
    (hc.intervalIntegrable δ _)] at h₂
  have h₅ : (∫ x in δ..π, w x) ≤ π*energy M b*exp (-(2*q)) := width_tail hl hq
  change c-2*exp (-(2*q)) ≤ cross M b 1 / energy M b
  rw [le_div_iff₀ (energy_pos (by omega : 1 ≤ L) (by omega : 1 ≤ q))]
  apply le_of_mul_le_mul_left _ pi_pos
  linear_combination h₃+h₄+2*h₅-c*h₁+h₂

lemma C_upper (M : ℕ) (b : ℕ → ℝ) (hm : 0 < M) (hb : 0 < b 0)
    (hp : 0 < energy M b) : C M b < 1 := by
  have h : 2*cross M b 1 ≤ energy M b + (energy M b - (b 0)^2) := by
    let f := fun j => if j+1<M then (b (j+1))^2 else 0
    have hf : (∑ j ∈ range M, f j) = energy M b - (b 0)^2 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [sum_range_succ,show f k = 0 by simp [f],add_zero,energy,sum_range_succ']
      simp only [add_sub_cancel_right]
      exact sum_congr rfl fun i hi => if_pos (Nat.succ_lt_succ (mem_range.mp hi))
    rw [← hf,energy,cross,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold f
    split <;> nlinarith [sq_nonneg (b j-b (j+1)),sq_nonneg (b j)]
  rw [C,div_lt_iff₀ hp]
  nlinarith

lemma exp_small (hq : 2 ≤ q) : exp (-(2*q)) < 1/40 := by
  have h : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  rw [exp_neg,← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  have h' := exp_le_exp.mpr (show (4:ℕ)*(1:ℝ) ≤ 2*q by norm_num; linarith)
  rw [exp_nat_mul] at h'
  exact lt_of_lt_of_le (lt_of_lt_of_le
    (show (40:ℝ) < (27/10)^4 by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)) h'

lemma C_range (hl : 70 ≤ L) (hq : 2 ≤ q) :
    C (size L q) (boxes L q) ∈ Set.Ioo (0.9:ℝ) 1 := by
  obtain ⟨hd,hd'⟩ := width_bounds hl
  constructor
  · nlinarith [C_lower hl hq,exp_small hq]
  apply C_upper _ _ (by unfold size; omega) _ (energy_pos (by omega) (by omega))
  unfold boxes
  rw [Nat.cast_pos,Finset.card_pos]
  refine ⟨fun _ => ⟨0,by omega⟩,?_⟩
  simp [score]

theorem deviation (hl : 70 ≤ L) (hq : 2 ≤ q) (α x : ℝ) (hx : |x| ≤ width L) :
    let a := (1-cos α)/2
    |estimate (size L q) (boxes L q) (α+x)-a| ≤
      2*width L*√(a*(1-a)) + (width L)^2 + 2*exp (-(2*q)) := by
  intro a
  let c := C (size L q) (boxes L q)
  have h₀ : 0.9 < c := (C_range hl hq).1
  have h₁ : c < 1 := (C_range hl hq).2
  have h₂ : 1-(width L)^2/2-2*exp (-(2*q)) ≤ c := C_lower hl hq
  have h₃ : |sin α| = 2*√(a*(1-a)) := by
    rw [abs_sin_eq_sqrt_one_sub_cos_sq,
      show 1-cos α^2=4*(a*(1-a)) by unfold a;ring,sqrt_mul (by norm_num),show √4=2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
  have hh : |c-cos x| ≤ (width L)^2/2+2*exp (-(2*q)) := by
    have hs : x^2 ≤ (width L)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [abs_le]
    constructor <;> linarith [cos_le_one x,one_sub_sq_div_two_le_cos (x:=x),exp_pos (-(2*q))]
  have hc : 0 < c := by linarith
  have hf : estimate (size L q) (boxes L q) (α+x)-a =
      (cos α*(c-cos x) + sin α*sin x)/(2*c) := by
    change (1-cos (α+x)/c)/2 - (1-cos α)/2 = _
    rw [cos_add]
    field_simp
    ring
  rw [hf,abs_div,abs_of_pos (show 0 < 2*c by positivity),div_le_iff₀ (by positivity)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,h₃]
  have hcc := mul_le_mul (abs_cos_le_one α) hh (abs_nonneg _) zero_le_one
  have hss := mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans hx)
    (by positivity : 0 ≤ 2*√(a*(1-a)))
  have hd := (width_bounds hl).1
  apply (add_le_add hcc hss).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (show 1 ≤ 2*c by linarith) (by positivity))
  nlinarith [sq_nonneg (width L)]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Window
end
