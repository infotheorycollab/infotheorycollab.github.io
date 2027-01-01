module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Concentration
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Huffman

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

def mode (m : ℕ) (y : ℝ) := cos (2*π*m*y)

theorem orthogonal {q : ℕ} (_hq : 0 < q) {y : ℝ} (hy : ∃ k : ℤ, q*y = (k:ℝ)) :
    ((∃ l : ℤ, y = l) → ∑ m ∈ range q, mode m y = q) ∧
    ((¬∃ l : ℤ, y = l) → ∑ m ∈ range q, mode m y = 0) := by
  have h (m : ℕ) : cis (2*π*y)^m = cis (2*π*m*y) := by
    unfold cis
    rw [← Complex.exp_nat_mul]
    congr 1;push_cast;ring
  have hs : ∑ m ∈ range q, mode m y = (∑ m ∈ range q, cis (2*π*y)^m).re := by
    rw [Complex.re_sum]
    exact sum_congr rfl fun m _ => by rw [h,cis,Complex.exp_ofReal_mul_I_re,mode]
  have he (l : ℤ) : cis (2*π*l) = 1 := by
    rw [cis,show ((2*π*(l:ℝ):ℝ):ℂ)*Complex.I = (l:ℂ)*(2*π*Complex.I) by push_cast;ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hs]
  constructor
  · rintro ⟨l,rfl⟩
    simp [he]
  intro hn
  have hneq : cis (2*π*y) ≠ 1 := by
    intro hc
    have ht : cos (2*π*y) = 1 := by
      simpa only [cis,Complex.exp_ofReal_mul_I_re,Complex.one_re] using congrArg Complex.re hc
    obtain ⟨l,hl⟩ := (cos_eq_one_iff _).mp ht
    exact hn ⟨l,mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
  obtain ⟨k,hk⟩ := hy
  have ht : cis (2*π*y)^q = 1 := by
    rw [h,mul_assoc,hk,he]
  rw [geom_sum_eq hneq,ht]
  simp

theorem lattice_index {q : ℕ} (hq : 0 < q) {x u : ℝ}
    (hx : ∃ k : ℤ, q*(x-u) = (k:ℝ)) :
    ∃ j ∈ range q, (∃ l : ℤ, x-(u+j/(q:ℝ)) = l) ∧
      ∀ i ∈ range q, i ≠ j → ¬∃ l : ℤ, x-(u+i/(q:ℝ)) = l := by
  obtain ⟨k,hk⟩ := hx
  have hq' : 0 < (q:ℤ) := by positivity
  let j := (k % q).toNat
  have hj : (j:ℤ) = k % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hj' : j ∈ range q := mem_range.mpr (by
    exact_mod_cast (hj.trans_lt (Int.emod_lt_of_pos _ hq')))
  have h (i : ℕ) (l : ℤ) : x-(u+i/(q:ℝ)) = l ↔ k = (i:ℤ)+q*l := by
    rw [← Int.cast_inj (α := ℝ),← hk]
    push_cast
    rw [← mul_right_inj' (by positivity : (q:ℝ) ≠ 0)]
    field_simp
    constructor <;> intro h <;> linarith
  refine ⟨j,hj',⟨k/q,(h _ _).mpr (by rw [hj,Int.emod_add_mul_ediv])⟩,?_⟩
  rintro i hi hn ⟨l,hl⟩
  have he := (h i l).mp hl
  have hi' : (i:ℤ)<q := by exact_mod_cast mem_range.mp hi
  apply hn
  have h' : (j:ℤ) = i := by
    rw [hj,he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) hi']
  exact_mod_cast h'.symm

theorem inversion {q : ℕ} (hq : 0 < q) {x u : ℝ} (hx : ∃ k : ℤ, q*(x-u) = (k:ℝ))
    {G : ℝ → ℝ} (hg : Function.Periodic G 1) :
    (q:ℝ)*G x = ∑ j ∈ range q, G (u+j/(q:ℝ)) *
      ∑ m ∈ range q, mode m (x-(u+j/(q:ℝ))) := by
  have ho (i : ℕ) := orthogonal hq (y := x-(u+i/(q:ℝ))) (by
    obtain ⟨k,hk⟩ := hx
    refine ⟨k-i,?_⟩
    push_cast
    field_simp
    linarith)
  obtain ⟨j,hj,⟨l,hl⟩,hn⟩ := lattice_index hq hx
  rw [sum_eq_single_of_mem j hj (fun i hi h => by rw [(ho i).2 (hn i hi h),mul_zero]),
    (ho j).1 ⟨_,hl⟩]
  have he := hg.zsmul l (u+j/(q:ℝ))
  rw [zsmul_eq_mul,mul_one,show u+j/(q:ℝ)+l=x by linarith] at he
  rw [he,mul_comm]

open scoped ComplexConjugate
variable [Fintype α]

theorem mode_bound (P Y : α → ℝ) (n m : ℕ) (u : ℝ) :
    |∑ x, joint P n x * mode m (total Y n x - u)| ≤ ‖char P Y (2*π*m)‖^n := by
  let s : ℝ := 2*π*m
  have he : (∑ x, joint P n x * mode m (total Y n x - u)) =
      (char (joint P n) (total Y n) s * conj (cis (s*u))).re := by
    rw [char,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc,← cis_sub,← mul_sub]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      cis,Complex.exp_ofReal_mul_I_re]
    rfl
  rw [he]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [char_joint,norm_mul,norm_pow,Complex.norm_conj,cis,Complex.norm_exp_ofReal_mul_I,mul_one]

def Lattice (Y : α → ℝ) (q : ℕ) (a : ℝ) := ∀ x, ∃ k : ℤ, q*(Y x-a) = (k:ℝ)
def Contract (P Y : α → ℝ) (q : ℕ) (ρ : ℝ) :=
  ∀ m : ℕ, 0 < m → m < q → ‖char P Y (2*π*m)‖ ≤ ρ
def origin (q n : ℕ) (a : ℝ) := Int.fract (q*n*a) / q

omit [Fintype α] in
theorem lattice_joint {Y : α → ℝ} {q : ℕ} (hq : 0 < q) {a : ℝ} (hy : Lattice Y q a)
    (n : ℕ) (x : Fin n → α) :
    ∃ k : ℤ, q*(total Y n x - origin q n a) = (k:ℝ) := by
  choose l hl using hy
  refine ⟨(∑ i, l (x i)) + ⌊q*n*a⌋,?_⟩
  rw [Int.cast_add,Int.cast_sum,origin,Int.fract,total]
  simp_rw [← hl,mul_sub,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem kernel_error {P Y : α → ℝ} (hs : ∑ x, P x = 1)
    {q : ℕ} (hq : 0 < q) {ρ : ℝ} (hp : 0 ≤ ρ) (hr : Contract P Y q ρ)
    (n : ℕ) (u : ℝ) :
    |(∑ x, joint P n x * ∑ m ∈ range q, mode m (total Y n x-u))-1| ≤ q*ρ^n := by
  let g (m : ℕ) := ∑ x, joint P n x * mode m (total Y n x-u)
  have h : g 0 = 1 := by simp [g,mode,joint_sum hs]
  simp_rw [mul_sum]
  rw [sum_comm]
  change |(∑ m ∈ range q, g m)-1| ≤ _
  rw [← add_sum_erase _ _ (mem_range.mpr hq),h,add_comm,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum fun m hm => (mode_bound P Y n m u).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hr m (Nat.pos_of_ne_zero (mem_erase.mp hm).1)
      (mem_range.mp (mem_erase.mp hm).2)) n))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_erase_le.trans (card_range q).le))
    (by positivity)

theorem coset_mixing {P Y : α → ℝ} (hs : ∑ x, P x = 1) {q : ℕ} (hq : 0 < q)
    {a ρ : ℝ} (hy : Lattice Y q a) (hp : 0 ≤ ρ) (hr : Contract P Y q ρ)
    (n : ℕ) {G : ℝ → ℝ} (hg : Function.Periodic G 1)
    {M : ℝ} (hb : ∀ x, |G x| ≤ M) :
    |(∑ x, joint P n x * G (total Y n x)) -
      (∑ j ∈ range q, G (origin q n a + j/(q:ℝ))) / q| ≤ M*(q*ρ^n) := by
  let y := fun j : ℕ => origin q n a + j/(q:ℝ)
  let f := fun j => ∑ x, joint P n x * ∑ m ∈ range q, mode m (total Y n x-y j)
  have he : (q:ℝ)*(∑ x, joint P n x * G (total Y n x)) = ∑ j ∈ range q, G (y j)*f j := by
    rw [mul_sum]
    unfold f
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm,inversion hq (lattice_joint hq hy n x) hg,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_left_comm]
    simp [y,mul_sum]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q:ℝ))
  conv_lhs => lhs;rw [← abs_of_pos (by positivity : 0 < (q:ℝ))]
  rw [← abs_mul,mul_sub,he,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j) : |G (y j)*f j - G (y j)| ≤ M*(q*ρ^n) := by
    rw [← mul_sub_one,abs_mul]
    exact mul_le_mul (hb _) (kernel_error hs hq hp hr n (y j)) (abs_nonneg _)
      ((abs_nonneg (G 0)).trans (hb 0))
  simpa using sum_le_sum (s := range q) (fun j _ => h j)

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}
open Filter Topology InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

def pivot (q : ℕ) (u : ℝ) := theta q - delta q u
def grid (q : ℕ) (u t : ℝ) :=
  1+t + (∑ i ∈ range q, phi (u + i/(q:ℝ)) (1+t)) / q

theorem pivot_shift {q : ℕ} (hq : 0 < q) (u : ℝ) :
    u + ⌊q*(theta q-u)⌋/(q:ℝ) = pivot q u := by
  unfold pivot delta Int.fract
  field_simp
  ring

theorem grid_value {q : ℕ} (hq : 0 < q) (u : ℝ) :
    grid q u (pivot q u) = curve q u := by
  unfold grid pivot
  rw [← add_sub_assoc]
  exact coset hq u

theorem grid_rotate {q : ℕ} (hq : 0 < q) (u t : ℝ) :
    grid q u t = grid q (pivot q u) t := by
  unfold grid
  rw [rotate_int hq u (1+t) ⌊q*(theta q-u)⌋,pivot_shift hq]

theorem delta_bounds {q : ℕ} (hq : 0 < q) (u : ℝ) :
    0 ≤ delta q u ∧ delta q u < 1/(q:ℝ) :=
  ⟨div_nonneg (Int.fract_nonneg _) (by positivity),
    div_lt_div_of_pos_right (Int.fract_lt_one _) (by positivity)⟩

theorem pivot_le {q : ℕ} (hq : 0 < q) (u : ℝ) : pivot q u ≤ 1 := by
  obtain ⟨hr,hrq,_⟩ := ratio_spec hq
  have hh := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ ratio q-1) q
  rw [show 1+(ratio q-1) = ratio q by ring,hrq] at hh
  have h : q*(ratio q-1) ≤ 1 := by linarith
  have hs := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (mul_pos (by positivity) (sub_pos.mpr hr)) h
  rw [logb_one] at hs
  unfold pivot theta
  linarith [(delta_bounds hq u).1]

theorem pivot_mass {q : ℕ} (hq : 0 < q) (u : ℝ) :
    let t := pivot q u
    let K := (∑ i ∈ range q, (2:ℝ)^(t-1) * ratio q^i)
    K ≤ q ∧ (q:ℝ) ≤ K + (2:ℝ)^(t-1) := by
  intro t K
  have hq' : 0 < (q:ℝ) := by positivity
  obtain ⟨hr,hrq,_⟩ := ratio_spec hq
  have hpow : (2:ℝ)^(t-1) = q*(ratio q-1)/(2:ℝ)^delta q u := by
    unfold t pivot theta
    rw [show 1+logb 2 (q*(ratio q-1)) - delta q u - 1 =
      logb 2 (q*(ratio q-1)) - delta q u by ring,
      rpow_sub (by norm_num : (0:ℝ)<2),rpow_logb (by norm_num) (by norm_num)
        (mul_pos hq' (by linarith))]
  have hK : K = q/(2:ℝ)^delta q u := by
    unfold K
    rw [← mul_sum,hpow,geom_sum_eq hr.ne',hrq]
    have : ratio q - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hK,hpow]
  obtain ⟨hd,hd'⟩ := delta_bounds hq u
  constructor
  · exact div_le_self hq'.le (one_le_rpow (by norm_num) hd)
  rw [← add_div,le_div_iff₀ (by positivity)]
  have h : (2:ℝ)^delta q u ≤ ratio q := rpow_le_rpow_of_exponent_le (by norm_num) hd'.le
  nlinarith


theorem slope {q : ℕ} (hq : 0 < q) (x t : ℝ)
    (w : ℕ → ℝ) (h : ∀ i ∈ range q,
      phi (x+i/(q:ℝ)) (1+t) ≤ phi (x+i/(q:ℝ)) (1+x) + w i * (x-t)) :
    grid q x t ≤ grid q x x + (t-x) * (1-(∑ i ∈ range q, w i)/q) := by
  have he := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity : 0 ≤ (q:ℝ))
  rw [sum_add_distrib,← sum_mul,add_div] at he
  unfold grid
  simp only [div_eq_mul_inv] at he ⊢
  linarith

theorem slope_one {q : ℕ} (hq : 0 < q) (x t : ℝ) (i : ℕ) (hi : i ∈ range q) :
    phi (x+i/(q:ℝ)) (1+t) ≤ phi (x+i/(q:ℝ)) (1+x) +
      (2:ℝ)^(x-1) * ratio q^i * (x-t) := by
  refine (optimum _ _ 1).trans_eq ?_
  rw [phase_cost x _ (by positivity)
    ((div_lt_one (by positivity : 0 < (q:ℝ))).mpr (by exact_mod_cast mem_range.mp hi)),
    cost,Int.cast_one,rpow_sub (by norm_num : (0:ℝ)<2),rpow_add (by norm_num : (0:ℝ)<2),
    rpow_one,rpow_sub (by norm_num : (0:ℝ)<2),rpow_one,(ratio_spec hq).2.2]
  ring

theorem grid_max {q : ℕ} (hq : 0 < q) (u t : ℝ) : grid q u t ≤ curve q u := by
  rw [← grid_value hq,grid_rotate hq u t,grid_rotate hq u (pivot q u)]
  let x := pivot q u
  let w (i : ℕ) := (2:ℝ)^(x-1) * ratio q^i
  obtain ⟨hl,hu⟩ := pivot_mass hq u
  have hq' : 0 < (q:ℝ) := by positivity
  rcases le_total t x with ht|ht
  · exact (slope hq x t w (slope_one hq x t)).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
        (sub_nonneg.mpr ((div_le_one hq').mpr hl))))
  let v (i : ℕ) := w i + if i = 0 then (2:ℝ)^(x-1) else 0
  have hv : (q:ℝ) ≤ ∑ i ∈ range q, v i := by
    unfold v
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hq)]
    exact hu
  have he (i : ℕ) (hi : i ∈ range q) :
      phi (x+i/(q:ℝ)) (1+t) ≤ phi (x+i/(q:ℝ)) (1+x) + v i * (x-t) := by
    by_cases hn : i = 0
    · subst i
      refine (optimum _ _ 0).trans_eq ?_
      rw [phase_cost x _ (by simp) (by simp)]
      unfold cost v w
      simp only [Nat.cast_zero,Int.cast_zero,zero_div,pow_zero,mul_one,add_zero,
        sub_zero,ite_true,rpow_zero]
      rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_one]
      ring
    simpa [v,w,hn] using slope_one hq x t i hi
  exact (slope hq x t v he).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht)
      (sub_nonpos.mpr ((one_le_div hq').mpr hv))))

theorem phi_bound {t : ℝ} (ht : t ≤ 1) (x : ℝ) : |phi x (1+t)| ≤ 4 := by
  let m := best x (1+t)
  have h₁ : x-(1+t)+1 ≤ (m:ℝ) := Int.le_ceil _
  have h₂ : (m:ℝ) < x-(1+t)+1+1 := Int.ceil_lt_add_one _
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : x-m ≤ 1)
  rw [rpow_one] at he
  rw [abs_of_neg (phi_neg x (1+t))]
  change -((2:ℝ)^(x-m)*(x-m-(1+t))) ≤ _
  nlinarith [show 0 < (2:ℝ)^(x-m) by positivity]

variable [Fintype α]

theorem lattice_objective {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {q : ℕ} (hq : 0 < q) {a ρ : ℝ} (hy : Lattice (info P) q a)
    (hρ : 0 ≤ ρ) (hr : Contract P (info P) q ρ)
    (n : ℕ) {t : ℝ} (ht : t ≤ 1) :
    |objective (joint P n) t - grid q (origin q n a) t| ≤ 4*(q*ρ^n) := by
  have hφ : Function.Periodic (fun x => phi x (1+t)) 1 := fun x => periodic x _
  have h := coset_mixing hs hq hy hρ hr n hφ (phi_bound ht)
  have he (x) : phi (phase (joint P n x)) (1+t) = phi (total (info P) n x) (1+t) := by
    rw [← info_joint hp n x,phase,info]
    let y := -logb 2 (joint P n x)
    have h' := hφ.zsmul (-⌊y⌋) y
    rw [zsmul_eq_mul,mul_one,Int.cast_neg,← sub_eq_add_neg] at h'
    exact h'
  rw [objective,grid,add_sub_add_left_eq_sub]
  simp_rw [he]
  exact h

/-- The rational lattice law with explicit finite-n constants. The maximum
atom can be replaced by any pointwise bound on P. -/
theorem lattice_law {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {p : ℝ} (hp' : 0 ≤ p) (hm : ∀ x, P x ≤ p)
    {q : ℕ} (hq : 0 < q) {a ρ : ℝ} (hy : Lattice (info P) q a)
    (hρ : 0 ≤ ρ) (hr : Contract P (info P) q ρ) (n : ℕ) :
    |optimal (joint P n) - curve q (origin q n a)| ≤ 4*q*ρ^n + 3*p^n := by
  have hmass (x) : joint P n x ≤ p^n := by
    simpa [joint] using Finset.prod_le_prod₀ (s := univ) (f := fun i => P (x i))
      (g := fun _ => p) (fun i _ => (hp _).le) (fun i _ => hm _)
  obtain ⟨hl,t,ht,hu⟩ := sandwich (joint_pos hp n) (joint_sum hs n) (by positivity) hmass
  have h₁ := abs_le.mp (lattice_objective hp hs hq hy hρ hr n (pivot_le hq (origin q n a)))
  have h₂ := abs_le.mp (lattice_objective hp hs hq hy hρ hr n ht.2)
  rw [grid_value hq] at h₁
  rw [abs_le]
  constructor
  · linarith [hl (pivot q (origin q n a)),show 0 ≤ p^n by positivity]
  linarith [grid_max hq (origin q n a) t]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}

/-- Symmetric exponential quotient. The expansion and all bounds here
are uniform in the phase, including at both ends of one period. -/
def symm (t : ℝ) := (exp t - exp (-t))/(2*t)

theorem exp_five {t : ℝ} (ht : |t| ≤ 1) :
    |exp t - (1+t+t^2/2+t^3/6+t^4/24)| ≤ |t|^5/100 := by
  have h := Real.exp_bound ht (show 0 < 5 by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  convert h using 1; ring

theorem symm_bounds {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    1+t^2/6-t^4/100 ≤ symm t ∧ symm t ≤ 1+t^2/6+t^4/100 ∧
    1 ≤ symm t ∧ symm t ≤ 1+t^2/5 ∧ symm t^2 < (exp t + exp (-t))/2 := by
  have habs : |t| ≤ 1 := by rw [abs_of_pos ht];linarith
  have h := abs_le.mp (exp_five habs)
  have h' := abs_le.mp (exp_five (show |-t| ≤ 1 by rwa [abs_neg]))
  rw [abs_neg,abs_of_pos ht] at h'
  rw [abs_of_pos ht] at h
  have h₁ : 1+t^2/6-t^4/100 ≤ symm t := by
    rw [symm,le_div_iff₀ (by positivity)]
    linarith only [h.1,h'.2]
  have h₂ : symm t ≤ 1+t^2/6+t^4/100 := by
    rw [symm,div_le_iff₀ (by positivity)]
    linarith only [h.2,h'.1]
  have h₃ : t^4 ≤ t^2 := by
    rw [show 4 = 2+2 from rfl,pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have h₄ : 1 ≤ symm t := by linarith [sq_nonneg t]
  have h₅ : symm t ≤ 1+t^2/5 := by linarith [sq_nonneg t]
  refine ⟨h₁,h₂,h₄,h₅,?_⟩
  have h₆ : t^5 ≤ t^4 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ symm t) h₅ 2,h₃,h₆,h.1,h'.1,
    sq_pos_of_pos ht,show 0 ≤ t^4 by positivity]

theorem symm_log {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    0 ≤ log (symm t) ∧ log (symm t) ≤ t^2/5 ∧ |log (symm t) - t^2/6| ≤ t^4 := by
  obtain ⟨hl,hr,h,h',_⟩ := symm_bounds ht hu
  have hs : 0 < symm t := by linarith
  have h₁ := log_le_sub_one_of_pos hs
  have h₂ := one_sub_inv_le_log_of_pos hs
  have he : symm t - 1 - (symm t - 1)^2 ≤ 1 - (symm t)⁻¹ := by
    field_simp
    linarith [show 0 ≤ (symm t - 1)^3 by exact pow_nonneg (by linarith) _]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr h)
    (show symm t - 1 ≤ t^2/5 by linarith) 2
  refine ⟨log_nonneg h,by linarith,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith [show 0 ≤ t^4 by positivity]

theorem symm_dip {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    log (symm t) + t + 1 < exp (t-log (symm t)) := by
  obtain ⟨_,_,h,_,h'⟩ := symm_bounds ht hu
  have hs : 0 < symm t := by linarith
  rw [exp_sub,exp_log hs,lt_div_iff₀ hs]
  have he : symm t * (2*t) = exp t - exp (-t) := div_mul_cancel₀ _ (by positivity)
  linarith only [h',he,mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hs) hs.le]

theorem scaled_error {t τ : ℝ} (ht : 0 < t) (hu : t ≤ 1/2)
    (hl : 0 ≤ τ) (hr : τ ≤ 1) :
    let y := (1-2*τ)*t - log (symm t)
    |(2*log (symm t) + 1+y-exp y) - 2*t^2*(τ*(1-τ)-1/12)| ≤ 8*t^3 := by
  intro y
  let x := (1-2*τ)*t
  have hx : |x| ≤ t := abs_le.mpr (by unfold x;constructor <;> nlinarith)
  obtain ⟨h₀,h₁,h₂⟩ := symm_log ht hu
  have hx' : |y-x| ≤ t^2/5 := by
    rw [show y-x = -log (symm t) by unfold x y; ring,abs_neg,abs_of_nonneg h₀]
    exact h₁
  have hy : |y| ≤ 2*t := by
    linarith [abs_sub_abs_le_abs_sub y x,show t^2/5 ≤ t by nlinarith]
  have he := exp_bound (by linarith : |y| ≤ 1) (show 0 < 3 by decide)
  norm_num [sum_range_succ,Nat.factorial] at he
  have he' : |exp y - (1+y+y^2/2)| ≤ 2*t^3 := by
    linarith [pow_le_pow_left₀ (abs_nonneg _) hy 3,show 0 ≤ t^3 by positivity]
  have hs : |y^2-x^2| ≤ t^3 := by
    rw [sq_sub_sq,abs_mul]
    have hsum : |y+x| ≤ 3*t := by linarith [abs_add_le y x]
    have hh := mul_le_mul hsum hx' (abs_nonneg _) (by positivity)
    linarith [show 0 ≤ t^3 by positivity]
  have h₃ : t^4 ≤ t^3 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  rw [abs_le] at hs he' h₂ ⊢
  unfold x at hs
  constructor <;> linarith only [hs,he',h₂,h₃,show 0 ≤ t^3 by positivity]


def halfStep (q : ℕ) := log 2 / (2*q)

theorem halfStep_bounds {q : ℕ} (hq : 0 < q) :
    0 < halfStep q ∧ halfStep q ≤ 1/2 := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨div_pos (log_pos (by norm_num)) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])⟩

theorem symm_identity {q : ℕ} (hq : 0 < q) :
    q*(ratio q-1) = log 2 * exp (halfStep q) * symm (halfStep q) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have he : ratio q = exp (halfStep q)*exp (halfStep q) := by
    rw [ratio,rpow_def_of_pos (by norm_num : (0:ℝ)<2),← exp_add]
    unfold halfStep
    congr 1;ring
  rw [he,symm,exp_neg]
  have ht : 0 < halfStep q := (halfStep_bounds hq).1
  have hh : 2*q*halfStep q = log 2 := by unfold halfStep; field_simp
  field_simp
  linarith [congrArg (fun u => u * exp (halfStep q)^2) hh]

def deviation (t τ : ℝ) :=
  let y := (1-2*τ)*t - log (symm t)
  2*log (symm t) + 1 + y - exp y

theorem scaled_curve {q : ℕ} (hq : 0 < q) (u : ℝ) :
    (curve q u - reverse)*log 2 = deviation (halfStep q) (q*delta q u) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have ht := halfStep_bounds hq
  have hs : 0 < symm (halfStep q) := by linarith [(symm_bounds ht.1 ht.2).2.2.1]
  let t := halfStep q
  let d := delta q u
  have he : (2:ℝ)^(1/(q:ℝ)-d) = exp t * exp ((1-2*q*d)*t) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),← exp_add]
    congr 1;unfold t halfStep;field_simp;ring
  have hrev : reverse = 2+logb 2 (log 2) - 1/log 2 := by
    have h' := dual_sum
    unfold forward at h'
    linarith
  rw [curve,theta,hrev,he,symm_identity hq,logb,logb,log_mul (by positivity) hs.ne',
    log_mul h.ne' (by positivity),log_exp]
  unfold deviation
  dsimp only
  rw [exp_sub,exp_log hs]
  change (1+(1+(log (log 2)+t+log (symm t))/log 2)-d-
    exp t*exp ((1-2*q*d)*t)/(log 2*exp t*symm t)-
    (2+log (log 2)/log 2-1/log 2))*log 2 =
    2*log (symm t)+1+((1-2*(q*d))*t-log (symm t))-
      exp ((1-2*(q*d))*t)/symm t
  rw [← mul_assoc (2:ℝ) (q:ℝ) d]
  have hd : 2*q*d*t = d*log 2 := by unfold t halfStep;field_simp
  have hs' : 0 < symm t := hs
  field_simp
  linarith only [congrArg (fun z => z*symm t) hd]

theorem expansion {q : ℕ} (hq : 0 < q) (u : ℝ) :
    let τ := q*delta q u
    |curve q u - reverse - log 2 / (2*(q:ℝ)^2)*(τ*(1-τ)-1/12)| ≤ log 2^2/(q:ℝ)^3 := by
  intro τ
  have h := log_pos (by norm_num : (1:ℝ)<2)
  have ht := halfStep_bounds hq
  obtain ⟨hl,hr⟩ := delta_bounds hq u
  have hτ : τ ≤ 1 := ((lt_div_iff₀' (by positivity)).mp hr).le
  have hh := scaled_error ht.1 ht.2 (by unfold τ; positivity : 0 ≤ τ) hτ
  apply le_of_mul_le_mul_right _ h
  conv_lhs => rhs;rw [← abs_of_pos h]
  rw [← abs_mul,sub_mul,scaled_curve hq]
  rw [show log 2 / (2*(q:ℝ)^2)*(τ*(1-τ)-1/12)*log 2 =
      2*(halfStep q)^2*(τ*(1-τ)-1/12) by unfold halfStep;ring,
    show log 2^2/(q:ℝ)^3*log 2 = 8*(halfStep q)^3 by unfold halfStep;ring]
  exact hh

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}

theorem max_loss {x y : ℝ} :
    (0 ≤ x → x ≤ y → x - exp x ≥ y - exp y) ∧
    (x ≤ 0 → y ≤ x → x - exp x ≥ y - exp y) := by
  have h := add_one_le_exp (y-x)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  constructor
  · intro h₁ h₂
    linarith only [h,mul_nonneg (sub_nonneg.mpr h₂)
      (sub_nonneg.mpr (one_le_exp_iff.mpr h₁))]
  intro h₁ h₂
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂)
    (sub_nonneg.mpr (exp_le_one_iff.mpr h₁))]

theorem endpoints_deviation {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    deviation t 0 = deviation t 1 := by
  have hs : 0 < symm t := by linarith [(symm_bounds ht hu).2.2.1]
  have h : symm t * (2*t) = exp t - exp (-t) := div_mul_cancel₀ _ (by positivity)
  simp only [deviation,mul_zero,sub_zero,one_mul,mul_one,show (1:ℝ)-2= -1 by norm_num,
    neg_one_mul,exp_sub,exp_log hs]
  field_simp
  linarith

theorem deviation_min {t τ : ℝ} (ht : 0 < t) (hu : t ≤ 1/2)
    (hl : 0 ≤ τ) (hr : τ ≤ 1) : deviation t 0 ≤ deviation t τ := by
  let y := (1-2*τ)*t-log (symm t)
  rcases le_total 0 y with h|h
  · have h' := (max_loss (x := y) (y := (1-2*0)*t-log (symm t))).1 h
      (by unfold y; nlinarith)
    unfold deviation
    dsimp only
    unfold y at h'
    linarith only [h']
  rw [endpoints_deviation ht hu]
  have h' := (max_loss (x := y) (y := (1-2*1)*t-log (symm t))).2 h
    (by unfold y; nlinarith)
  unfold deviation
  dsimp only
  unfold y at h'
  linarith only [h']

theorem delta_phase {q : ℕ} (hq : 0 < q) {τ : ℝ} (hl : 0 ≤ τ) (hr : τ < 1) :
    q * delta q (theta q - τ/q) = τ := by
  rw [delta,sub_sub_cancel,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by positivity),Int.fract_eq_self.mpr ⟨hl,hr⟩]

theorem curve_min {q : ℕ} (hq : 0 < q) (u : ℝ) :
    curve q (theta q) ≤ curve q u ∧ curve q (theta q) < reverse := by
  have h := log_pos (by norm_num : (1:ℝ)<2)
  have ht := halfStep_bounds hq
  obtain ⟨hl,hr⟩ := delta_bounds hq u
  have hτ : q*delta q u ≤ 1 := ((lt_div_iff₀' (by positivity)).mp hr).le
  have hh := deviation_min ht.1 ht.2 (by positivity) hτ
  have h₀ := scaled_curve hq (theta q)
  have he : q*delta q (theta q) = 0 := by simp [delta]
  rw [he] at h₀
  constructor
  · rw [← h₀,← scaled_curve hq] at hh
    linarith [le_of_mul_le_mul_right hh h]
  have hd := symm_dip ht.1 ht.2
  simp only [deviation,mul_zero,sub_zero,one_mul] at h₀
  exact lt_of_mul_lt_mul_right (by linarith only [h₀,hd]) h.le

def maximum (q : ℕ) := 2*logb 2 (q*(ratio q-1)) - 1/(q:ℝ) + 2 - logb 2 (exp 1*log 2)

theorem maximum_eq {q : ℕ} (hq : 0 < q) :
    (maximum q - reverse)*log 2 = 2*log (symm (halfStep q)) := by
  have ht := halfStep_bounds hq
  have hs : 0 < symm (halfStep q) := by linarith [(symm_bounds ht.1 ht.2).2.2.1]
  have h := log_pos (by norm_num : (1:ℝ)<2)
  have hrev : reverse = 2+logb 2 (log 2) - 1/log 2 := by
    have h' := dual_sum
    unfold forward at h'
    linarith
  rw [maximum,hrev,symm_identity hq,logb,logb,logb,log_mul (by positivity) hs.ne',
    log_mul h.ne' (by positivity),log_exp,log_mul (by positivity) h.ne',log_exp]
  unfold halfStep
  field_simp
  ring

theorem curve_max {q : ℕ} (hq : 0 < q) :
    (∀ u, curve q u ≤ maximum q) ∧ ∃ u, curve q u = maximum q := by
  have h := log_pos (by norm_num : (1:ℝ)<2)
  let t := halfStep q
  have ht : 0 < t := (halfStep_bounds hq).1
  have hu : t ≤ 1/2 := (halfStep_bounds hq).2
  have hm := maximum_eq hq
  constructor
  · intro u
    have h₀ := scaled_curve hq u
    unfold deviation at h₀
    dsimp only at h₀
    have hh := add_one_le_exp ((1-2*(q*delta q u))*halfStep q-log (symm (halfStep q)))
    apply le_of_mul_le_mul_right _ h
    linarith only [hh,h₀,hm]
  obtain ⟨hl,hr,_⟩ := symm_log ht hu
  let τ := (t-log (symm t))/(2*t)
  have hτ : 0 ≤ τ := div_nonneg (by nlinarith) (by positivity)
  have hτ' : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨theta q - τ/q,?_⟩
  have h₀ := scaled_curve hq (theta q - τ/q)
  rw [delta_phase hq hτ hτ',deviation] at h₀
  have he : (1-2*τ)*halfStep q-log (symm (halfStep q)) = 0 := by
    change (1-2*τ)*t-log (symm t) = 0
    unfold τ
    field_simp
    ring
  rw [he,exp_zero] at h₀
  apply mul_right_cancel₀ h.ne'
  linarith only [h₀,hm]

theorem dyadic_curve : curve 1 0 = 0 := by
  rw [span_one le_rfl zero_lt_one]
  norm_num

theorem span_one_range (u : ℝ) :
    0 ≤ curve 1 u ∧ curve 1 u ≤ 1-logb 2 (exp 1*log 2) := by
  have he : theta 1 = 1 := by norm_num [theta,ratio,logb]
  have hm := (curve_min one_pos u).1
  have h₀ : curve 1 (theta 1) = 0 := by norm_num [curve,delta,he,ratio]
  refine ⟨h₀ ▸ hm,?_⟩
  have hh := (curve_max one_pos).1 u
  convert hh using 1
  norm_num [maximum,ratio,logb]


theorem curve_scaled_phase {q : ℕ} (hq : 0 < q) {τ : ℝ} (hl : 0 ≤ τ) (hr : τ ≤ 1) :
    (curve q (theta q - τ/q)-reverse)*log 2 = deviation (halfStep q) τ := by
  rw [scaled_curve hq]
  rcases hr.eq_or_lt with rfl|hr
  · have he : q*delta q (theta q - 1/q) = 0 := by
      rw [delta,sub_sub_cancel,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by positivity),Int.fract_one]
    rw [he,endpoints_deviation (halfStep_bounds hq).1 (halfStep_bounds hq).2]
  rw [delta_phase hq hl hr]

theorem dev_mean {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    (∫ τ in (0:ℝ)..1, deviation t τ) = log (symm t) := by
  have hs : 0 < symm t := by linarith [(symm_bounds ht hu).2.2.1]
  let F := fun τ => (log (symm t)+1+t)*τ - t*τ^2 +
    exp ((1-2*τ)*t-log (symm t))/(2*t)
  have h (τ : ℝ) : HasDerivAt F (deviation t τ) τ := by
    have hd := hasDerivAt_id' τ
    unfold F deviation
    convert ((hd.const_mul (log (symm t)+1+t)).sub ((hd.pow 2).const_mul t)).add
      (((((hd.const_mul 2).const_sub 1).mul_const t).sub_const (log (symm t))).exp.div_const
      (2*t)) using 1
    dsimp only
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => h τ)
    (by apply Continuous.intervalIntegrable;unfold deviation;fun_prop)]
  have he : symm t * (2*t) = exp t - exp (-t) := div_mul_cancel₀ _ (by positivity)
  unfold F
  simp only [mul_zero,mul_one,zero_pow (by decide : 2 ≠ 0),one_pow,sub_zero,zero_add,
    one_mul,show (1:ℝ)-2= -1 by norm_num,neg_one_mul,exp_sub,exp_log hs]
  field_simp
  linarith only [he]

theorem cesaro_mean {q : ℕ} (hq : 0 < q) :
    (∫ τ in (0:ℝ)..1, curve q (theta q - τ/q)) =
      logb 2 (4*q*(ratio q-1)/(exp 1*(2:ℝ)^(1/(2*q:ℝ)))) := by
  have h := log_pos (by norm_num : (1:ℝ)<2)
  have ht := halfStep_bounds hq
  have hs : 0 < symm (halfStep q) := by linarith [(symm_bounds ht.1 ht.2).2.2.1]
  have he : (∫ τ in (0:ℝ)..1, curve q (theta q - τ/q)) =
      (∫ τ in (0:ℝ)..1, reverse + deviation (halfStep q) τ / log 2) := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    dsimp only
    rw [← curve_scaled_phase hq hτ.1 hτ.2,mul_div_cancel_right₀ _ h.ne']
    ring
  rw [he,intervalIntegral.integral_add intervalIntegrable_const
    (by apply Continuous.intervalIntegrable;unfold deviation;fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_div,dev_mean ht.1 ht.2]
  rw [show (2:ℝ)^(1/(2*q:ℝ)) = exp (halfStep q) by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),halfStep];congr 1;ring,
    mul_assoc (4:ℝ),symm_identity hq]
  have h' : 4 * (log 2 * exp (halfStep q) * symm (halfStep q)) /
      (exp 1 * exp (halfStep q)) = (4*log 2/exp 1)*symm (halfStep q) := by field_simp
  rw [h',logb_mul (by positivity) hs.ne']
  simp [reverse,logb]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end
