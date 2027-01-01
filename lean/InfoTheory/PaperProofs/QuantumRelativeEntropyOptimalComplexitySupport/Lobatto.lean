module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Chebyshev–Lobatto endpoint differentiation in Theorem 2(a).
All weights are defined as derivatives of actual Lagrange basis
polynomials at −1. We prove exactness for every polynomial of degree ≤ n. -/
@[expose] public section
noncomputable section
open Real Polynomial Polynomial.Chebyshev Finset
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto

def node (n j : ℕ) := cos (j * π / n)
def weight (n j : ℕ) := (derivative (Lagrange.basis (range (n+1)) (node n) j)).eval (-1)
def omegaPoly (n : ℕ) : ℝ[X] := (1-X^2) * derivative (T ℝ n)

lemma angle_end {n : ℕ} (hn : 0 < n) : n * π / n = π := by
  field_simp

lemma node_end {n : ℕ} (hn : 0 < n) : node n n = -1 := by
  rw [node, angle_end hn, cos_pi]

lemma angle_lt {n i j : ℕ} (hn : 0 < n) (hij : i < j) :
    i * π / n < j * π / n :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) pi_pos) (by positivity)

lemma node_lt {n i j : ℕ} (hn : 0 < n) (hij : i < j) (hj : j ≤ n) :
    node n j < node n i := by
  apply cos_lt_cos_of_nonneg_of_le_pi (by positivity) _ (angle_lt hn hij)
  rcases hj.eq_or_lt with rfl|h
  · exact (angle_end hn).le
  · exact (angle_lt hn h).le.trans (angle_end hn).le

lemma node_inj {n : ℕ} (hn : 0 < n) : Set.InjOn (node n) (range (n+1)) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((node_lt hn h (Nat.le_of_lt_succ (mem_range.mp hj))).ne he.symm).elim
  · exact h
  · exact ((node_lt hn h (Nat.le_of_lt_succ (mem_range.mp hi))).ne he).elim

lemma node_value {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (T ℝ n).eval (node n j) = (-1:ℝ)^j := by
  rw [node,eval_T_real_cos_int_mul_pi_div hn.ne',Int.cast_negOnePow_natCast]

lemma interior_zero {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hj' : j < n) :
    (derivative (T ℝ n)).eval (node n j) = 0 := by
  have h : 0 < sin (j * π / n) :=
    sin_pos_of_pos_of_lt_pi (by positivity) ((angle_lt hn hj').trans_eq (angle_end hn))
  rw [T_derivative_eq_U,eval_mul,node]
  apply mul_eq_zero_of_right
  apply (mul_eq_zero_iff_right h.ne').mp
  rw [U_real_cos]
  push_cast
  rw [show ((n:ℝ)-1+1)*(j*π/n) = j*π by field_simp; ring,sin_nat_mul_pi]

lemma omega_zero {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (omegaPoly n).eval (node n j) = 0 := by
  simp only [omegaPoly,eval_mul,eval_sub,eval_one,eval_pow,eval_X]
  rcases hj.eq_or_lt with he|he
  · rw [he,node_end hn]; norm_num
  rcases Nat.eq_zero_or_pos j with rfl|h
  · simp [node]
  · rw [interior_zero hn h he,mul_zero]

lemma omega_deriv (n : ℕ) :
    derivative (omegaPoly n) = -X * derivative (T ℝ n) - ((n : ℝ[X])^2) * T ℝ n := by
  have he := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R:=ℝ) (n:ℤ)
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,Int.cast_natCast] at he
  rw [omegaPoly,derivative_mul,derivative_sub,derivative_one,derivative_X_pow, he]
  norm_num
  rw [Polynomial.C_ofNat]
  ring

lemma deriv_end {n : ℕ} (hn : 0 < n) :
    (derivative (T ℝ n)).eval (-1) = -(n:ℝ)^2 * (-1:ℝ)^n := by
  have he := one_sub_X_sq_mul_iterate_derivative_T_eval (R:=ℝ) (n:ℤ) 0 (-1)
  have h := node_value hn n
  rw [node_end hn] at h
  norm_num [h] at he
  linarith

lemma omega_end {n : ℕ} (hn : 0 < n) :
    (derivative (omegaPoly n)).eval (-1) = -2 * (n:ℝ)^2 * (-1:ℝ)^n := by
  have h := node_value hn n
  rw [node_end hn] at h
  rw [omega_deriv,eval_sub,eval_mul,eval_mul,eval_neg,eval_X,eval_pow,eval_natCast,h,deriv_end hn]
  ring

lemma omega_interior {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    (derivative (omegaPoly n)).eval (node n j) =
      -(if j = 0 then 2 else 1) * (n:ℝ)^2 * (-1:ℝ)^j := by
  rw [omega_deriv,eval_sub,eval_mul,eval_mul,eval_neg,eval_X,eval_pow,eval_natCast,node_value hn]
  rcases Nat.eq_zero_or_pos j with rfl|h
  · simp [node,derivative_T_eval_one]; ring
  · rw [interior_zero hn h hj, ite_eq_right h.ne']; ring

lemma exactness {n : ℕ} (hn : 0 < n) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    (derivative p).eval (-1) = ∑ j ∈ range (n+1), weight n j * p.eval (node n j) := by
  have hd : p.degree < ↑(range (n+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have he := congrArg (fun q : ℝ[X] => (derivative q).eval (-1))
    (Lagrange.eq_interpolate (node_inj hn) hd)
  simp only [Lagrange.interpolate_apply,map_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C] at he
  exact he.trans (sum_congr rfl fun i _ => mul_comm _ _)

lemma nodal_quotient {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ∃ q : ℝ[X], omegaPoly n = (X-C (node n j))*q ∧
      q.eval (node n j) = (derivative (omegaPoly n)).eval (node n j) ∧
      (derivative q).eval (-1) = weight n j * q.eval (node n j) := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (omega_zero hn hj)
  refine ⟨q,hq,?_,?_⟩
  · rw [hq,derivative_mul]
    simp
  · have hdeg : q.natDegree ≤ n := by
      by_cases hz : q = 0
      · simp [hz]
      have h₁ := natDegree_mul_le (p:=1-X^2) (q:=derivative (T ℝ n))
      have h₂ := natDegree_derivative_le (T ℝ n)
      have h₃ := natDegree_sub_le (1:ℝ[X]) (X^2)
      rw [natDegree_T,Int.natAbs_natCast] at h₂
      norm_num at h₃
      unfold omegaPoly at hq
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) hz,natDegree_X_sub_C] at h₁
      omega
    rw [exactness hn _ hdeg]
    refine sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj)) ?_
    intro i hi hij
    have hz := omega_zero hn (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [hq,eval_mul,eval_sub,eval_X,eval_C] at hz
    have hne := (node_inj hn).ne hi (mem_range.mpr (Nat.lt_succ_of_le hj)) hij
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne),mul_zero]



lemma off_diag {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    weight n j * (derivative (omegaPoly n)).eval (node n j) * (-1-node n j) =
      (derivative (omegaPoly n)).eval (-1) := by
  obtain ⟨q,hq,he,hd⟩ := nodal_quotient hn hj.le
  have hz := omega_zero hn (le_refl n)
  rw [node_end hn,hq,eval_mul,eval_sub,eval_X,eval_C] at hz
  have hne := node_lt hn hj le_rfl
  rw [node_end hn] at hne
  have hq₀ := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne.ne)
  rw [← he,← hd,hq,derivative_mul,eval_add,eval_mul,eval_mul,hq₀,eval_sub,eval_X,eval_C]
  ring

lemma diagonal_weight {n : ℕ} (hn : 0 < n) : weight n n = -(2*(n:ℝ)^2+1)/6 := by
  obtain ⟨q,hq,he,hd⟩ := nodal_quotient hn (le_refl n)
  rw [node_end hn,omega_end hn] at he
  rw [node_end hn] at hq hd
  have hw : (derivative (derivative (omegaPoly n))).eval (-1) =
      2 * (weight n n * (-2 * (n:ℝ)^2 * (-1:ℝ)^n)) := by
    rw [hq,derivative_mul,derivative_add,derivative_mul,derivative_mul]
    simp [hd,he]; ring
  have hr := one_sub_X_sq_mul_iterate_derivative_T_eval (R:=ℝ) (n:ℤ) 1 (-1)
  norm_num [Function.iterate_succ_apply'] at hr
  rw [omega_deriv] at hw
  simp only [derivative_sub,derivative_mul,derivative_neg,derivative_X,eval_add,eval_mul,
    eval_sub,eval_neg,eval_X,eval_one,eval_pow,eval_natCast] at hw
  have h0 : derivative ((n:ℝ[X])^2) = 0 := by rw [← Nat.cast_pow,derivative_natCast]
  rw [h0,eval_zero] at hw
  apply mul_right_cancel₀ (show (n:ℝ)^2 * (-1:ℝ)^n ≠ 0 by positivity)
  linarith only [hw,hr,deriv_end hn,congrArg (fun z => (n:ℝ)^2*z) (deriv_end hn)]

lemma pm_sq (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num

lemma coefficient {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    weight n j * (-1:ℝ)^j * (-(-1:ℝ)^n) * ((if j=0 then 2 else 1)*(1+node n j)) = 2 := by
  have he := off_diag hn hj
  rw [omega_end hn,omega_interior hn hj] at he
  apply mul_right_cancel₀ (show (n:ℝ)^2 ≠ 0 by positivity)
  have he' := congrArg (fun z => z * (-(-1:ℝ)^n)) he
  linarith only [he',congrArg (fun z => (n:ℝ)^2*z) (pm_sq n)]

lemma coefficient_abs {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    |weight n j| * ((if j=0 then 2 else 1)*(1+node n j)) = 2 := by
  have hv := node_lt hn hj le_rfl
  rw [node_end hn] at hv
  have hp : 0 < (if j=0 then (2:ℝ) else 1)*(1+node n j) :=
    mul_pos (by split <;> norm_num) (by linarith)
  have he := congrArg abs (coefficient hn hj)
  rw [abs_mul,abs_of_pos hp] at he
  simpa only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,mul_one,abs_of_pos (by norm_num : (0:ℝ)<2)] using he



lemma weight_sum {n : ℕ} (hn : 0 < n) : ∑ j ∈ range (n+1), |weight n j| = (n:ℝ)^2 := by
  have he := exactness hn (T ℝ n) (by rw [natDegree_T,Int.natAbs_natCast])
  rw [deriv_end hn] at he
  calc
    _ = ∑ j ∈ range (n+1), weight n j * (T ℝ n).eval (node n j) * (-(-1:ℝ)^n) := by
      apply sum_congr rfl
      intro j hj
      rw [node_value hn]
      rcases (Nat.le_of_lt_succ (mem_range.mp hj)).eq_or_lt with h|h
      · subst j
        rw [diagonal_weight hn,abs_of_nonpos (by have := sq_nonneg (n:ℝ); linarith)]
        linear_combination (-(2*(n:ℝ)^2+1)/6) * pm_sq n
      · have hv := node_lt hn h le_rfl
        rw [node_end hn] at hv
        have hp : 0 < (if j=0 then (2:ℝ) else 1)*(1+node n j) :=
          mul_pos (by split <;> norm_num) (by linarith)
        exact mul_right_cancel₀ hp.ne' ((coefficient_abs hn h).trans (coefficient hn h).symm)
    _ = _ := by
      rw [← sum_mul, ← he]
      linear_combination (n:ℝ)^2 * pm_sq n



lemma weight_tail {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    |weight n j| ≤ ((n:ℝ)/(n-j:ℕ))^2 := by
  have hp : 0 < ((n-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have hθ : j*π/n < π := (angle_lt hn hj).trans_eq (angle_end hn)
  have h₀ : 0 ≤ j*π/n := by positivity
  have hv := cos_le_one_sub_mul_cos_sq (show |π-j*π/n| ≤ π by
    rw [abs_of_pos (sub_pos.mpr hθ)]; linarith)
  rw [cos_pi_sub] at hv
  have h₁ : 2 * (((n-j:ℕ):ℝ)/n)^2 ≤ 1+node n j := by
    have ha : 2 * (((n-j:ℕ):ℝ)/n)^2 = 2/π^2 * (π-j*π/n)^2 := by
      rw [Nat.cast_sub hj.le]
      have := pi_pos
      field_simp
    rw [ha,node]
    linarith only [hv]
  have h₂ := h₁.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 2 * (((n-j:ℕ):ℝ)/n)^2).trans h₁)
    (show (1:ℝ) ≤ (if j=0 then 2 else 1) by split <;> norm_num))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (weight n j))
  rw [coefficient_abs hn hj] at h₃
  field_simp at h₃ ⊢
  linarith

lemma reflected {n i : ℕ} (hn : 0 < n) (hi : i ∈ range n) :
    |weight n (n-1-i)| ≤ ((n:ℝ)/((i+1 : ℕ):ℝ))^2 := by
  have h := mem_range.mp hi
  simpa only [show n-(n-1-i) = i+1 by omega] using weight_tail hn (show n-1-i<n by omega)

lemma diagonal_bound {n : ℕ} (hn : 0 < n) : |weight n n| ≤ (n:ℝ)^2 := by
  rw [← weight_sum hn]
  exact single_le_sum (f:=fun i => |weight n i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_self n))

lemma harmonic_bound (n : ℕ) :
    (∑ i ∈ range n, (((i+1:ℕ):ℝ))⁻¹) ≤ 1 + log n := by
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log n

lemma tail_series (n : ℕ) : (∑ i ∈ range n, ((i+1:ℕ):ℝ)^(-(4/3:ℝ))) ≤ 4 := by
  cases n with
  | zero => simp
  | succ n =>
    have hm : AntitoneOn (fun t : ℝ => t^(-(4/3:ℝ))) (Set.Icc 1 (1+(n:ℝ))) :=
      fun x hx _ _ h => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) h (by norm_num)
    have hi := hm.sum_le_integral
    have hz : (0:ℝ) ∉ Set.uIcc 1 (1+(n:ℝ)) := by
      rw [Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg n))]
      exact fun h => not_le.mpr zero_lt_one h.1
    rw [integral_rpow (Or.inr ⟨by norm_num,hz⟩),Real.one_rpow] at hi
    rw [sum_range_succ',Nat.zero_add,Nat.cast_one,Real.one_rpow]
    have hb : (∑ i ∈ range n, ((i+1+1:ℕ):ℝ)^(-(4/3:ℝ))) ≤ 3 := by
      calc
        _ = ∑ i ∈ range n, (1+((i+1:ℕ):ℝ))^(-(4/3:ℝ)) := by
          apply sum_congr rfl
          intro i _
          rw [Nat.cast_add,Nat.cast_one,add_comm]
        _ ≤ _ := hi.trans (by
          apply (div_le_iff_of_neg (by norm_num)).mpr
          linarith only [Real.rpow_nonneg (by positivity : 0 ≤ 1+(n:ℝ)) (-(4/3:ℝ)+1)])
    linarith

lemma root_sum {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range (n+1), √|weight n j|) ≤ (n:ℝ)*(log n+3) := by
  rw [sum_range_succ, ← sum_range_reflect (fun i => √|weight n i|) n]
  have h (i : ℕ) (hi : i ∈ range n) :
      √|weight n (n-1-i)| ≤ (n:ℝ)*(((i+1:ℕ):ℝ))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (sqrt_le_sqrt (reflected hn hi)).trans_eq (sqrt_sq (by positivity))
  have hb := sum_le_sum h
  rw [← mul_sum] at hb
  have hd := (sqrt_le_sqrt (diagonal_bound hn)).trans_eq (sqrt_sq (Nat.cast_nonneg n))
  linarith only [hd,hb,mul_le_mul_of_nonneg_left (harmonic_bound n) (Nat.cast_nonneg n),
    Nat.cast_nonneg (α:=ℝ) n]

lemma fractional_sum {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range (n+1), |weight n j| ^ (2/3:ℝ)) ≤ 6 * (n:ℝ)^(4/3:ℝ) := by
  rw [sum_range_succ,← sum_range_reflect (fun i => |weight n i| ^ (2/3:ℝ)) n]
  have h (i : ℕ) (hi : i ∈ range n) :
      |weight n (n-1-i)| ^ (2/3:ℝ) ≤ (n:ℝ)^(4/3:ℝ)*((i+1:ℕ):ℝ)^(-(4/3:ℝ)) := by
    apply (Real.rpow_le_rpow (abs_nonneg _) (reflected hn hi) (by norm_num : (0:ℝ) ≤ 2/3)).trans
    rw [← Real.rpow_natCast_mul (by positivity),show (↑(2:ℕ):ℝ)*(2/3)=4/3 by norm_num,
      Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
  have hb := sum_le_sum h
  rw [← mul_sum] at hb
  have hd := Real.rpow_le_rpow (abs_nonneg _) (diagonal_bound hn) (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← Real.rpow_natCast_mul (by positivity),show (↑(2:ℕ):ℝ)*(2/3)=4/3 by norm_num] at hd
  have hp : 0 ≤ (n:ℝ)^(4/3:ℝ) := by positivity
  linarith only [hd,hb,mul_le_mul_of_nonneg_left (tail_series n) hp,hp]



theorem precisions {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range (n+1), √|weight n j|)^2 ≤ (n:ℝ)^2 * (log n + 3)^2 ∧
    (∑ j ∈ range (n+1), |weight n j| ^ (2/3:ℝ))^3 ≤ 216 * (n:ℝ)^4 := by
  constructor
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sqrt_nonneg _) (root_sum hn) _
  · apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (fractional_sum hn) 3).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
      show (4/3:ℝ)*(↑(3:ℕ):ℝ)=(↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num


def timeNode (L : ℝ) (n j : ℕ) := (1+node n j) / (4*L)
def remainder (x : ℝ) := x - log (1+x)
def tailCoeff (L : ℝ) (n : ℕ) := (n:ℝ) / (L^2 * (2:ℝ)^n)

lemma moment_zero {n : ℕ} (hn : 0 < n) : ∑ j ∈ range (n+1), weight n j = 0 := by
  simpa using (exactness hn 1 (by simp)).symm

lemma moment_one {n : ℕ} (hn : 0 < n) (L : ℝ) :
    ∑ j ∈ range (n+1), weight n j * timeNode L n j = 1/(4*L) := by
  have h := exactness hn (1+X) ((natDegree_add_le _ _).trans (by simpa using (show 1 ≤ n from hn)))
  simp only [derivative_add,derivative_one,derivative_X,zero_add,eval_one,eval_add,eval_X] at h
  simp only [timeNode,← mul_div_assoc,← sum_div,← h]

lemma moment_vanish {n i : ℕ} (hn : 0 < n) (hi : i+2 ≤ n) (L z : ℝ) :
    ∑ j ∈ range (n+1), weight n j * ((-(timeNode L n j * z))^(i+2) / (i+2:ℝ)) = 0 := by
  have hdeg : ((1+X:ℝ[X])^(i+2)).natDegree ≤ n := by
    apply natDegree_pow_le.trans
    have hx : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ hx).trans (by simpa using hi)
  have h := exactness hn _ hdeg
  rw [derivative_pow_succ,eval_mul,eval_mul,eval_pow,eval_add,eval_X,eval_one,
    add_neg_cancel,zero_pow (by omega),mul_zero,zero_mul] at h
  simp only [eval_pow,eval_add,eval_one,eval_X] at h
  calc
    _ = (∑ j ∈ range (n+1), weight n j * (1+node n j)^(i+2)) *
        ((-(z/(4*L)))^(i+2)/(i+2:ℝ)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [show -(timeNode L n j * z) = (1+node n j) * (-(z/(4*L))) by
        unfold timeNode; ring, mul_pow]
      ring
    _ = 0 := by rw [← h,zero_mul]

def errorTerm (m : ℕ) (x : ℝ) :=
  remainder x - ∑ i ∈ range m, (-x)^(i+2)/(i+2:ℝ)

lemma series_error (m : ℕ) {x : ℝ} (hx : |x| ≤ 1/2) :
    |errorTerm m x| ≤ 2 * (|x|^(m+2)/(m+2:ℝ)) := by
  have ht := (hasSum_nat_add_iff' (m+1)).mpr
    (Real.hasSum_pow_div_log_of_abs_lt_one (x:=-x) (by rw [abs_neg]; linarith))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    (|x|^(m+2)/(m+2:ℝ))
  have hb := ht.norm_le_of_bounded hg (by
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_pos (by positivity : 0 < ((i+(m+1):ℕ):ℝ)+1),
      show i+(m+1)+1=i+(m+2) by omega,pow_add,← mul_div_assoc]
    apply div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)) (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) i])
  rw [Real.norm_eq_abs,sub_neg_eq_add,sum_range_succ',show ((1:ℝ)-1/2)⁻¹ = 2 by norm_num] at hb
  simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add,pow_one,div_one,
    show ∀ i : ℕ, (i:ℝ)+1+1=i+2 from fun i => by ring] at hb
  unfold errorTerm remainder
  convert hb using 2
  ring

lemma time_bounds {L : ℝ} (hL : 0 < L) (n j : ℕ) :
    0 ≤ timeNode L n j ∧ timeNode L n j ≤ 1/(2*L) := by
  have hl : -1 ≤ node n j := neg_one_le_cos _
  have hu : node n j ≤ 1 := cos_le_one _
  unfold timeNode
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by linarith only [mul_le_mul_of_nonneg_right hu hL.le])⟩

lemma scaled_error (m j : ℕ) {L z : ℝ} (hL : 0 < L) (hz : |z| ≤ L) :
    |errorTerm m (timeNode L (m+1) j * z)| ≤
      z^2 / ((m+1:ℝ) * L^2 * (2:ℝ)^(m+1)) := by
  let t := timeNode L (m+1) j
  obtain ⟨ht,ht'⟩ := time_bounds hL (m+1) j
  have hx : |t*z| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul ht' hz (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  apply (series_error m hx).trans
  rw [pow_add]
  have he : |t*z|^2 ≤ (1/(2*L))^2*z^2 := by
    rw [sq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht ht' _) (sq_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx m) he (sq_nonneg _) (by positivity))
    (by positivity : (0:ℝ) ≤ m+2)) (by norm_num : (0:ℝ) ≤ 2))
  rw [pow_succ,one_div,inv_pow]
  field_simp
  rw [pow_succ (2:ℝ) m]
  linarith only [show (0:ℝ) ≤ 2^m * z^2 by positivity]



theorem scalar_lobatto {n : ℕ} (hn : 0 < n) {L z : ℝ} (hL : 0 < L) (hz : |z| ≤ L) :
    |∑ j ∈ range (n+1), weight n j * remainder (timeNode L n j * z)| ≤ tailCoeff L n * z^2 := by
  cases n with
  | zero => omega
  | succ m =>
    have hc : (∑ j ∈ range (m+1+1), weight (m+1) j *
        errorTerm m (timeNode L (m+1) j * z)) =
        ∑ j ∈ range (m+1+1), weight (m+1) j * remainder (timeNode L (m+1) j * z) := by
      simp only [errorTerm,mul_sub,mul_sum,sum_sub_distrib]
      rw [sum_comm (s:=range (m+1+1)) (t:=range m)]
      rw [sum_eq_zero (fun i hi => moment_vanish hn
        (show i+2 ≤ m+1 by have := mem_range.mp hi; omega) L z),sub_zero]
    rw [← hc]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ range (m+1+1), |weight (m+1) j| *
          (z^2 / ((m+1:ℝ)*L^2*(2:ℝ)^(m+1))) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (scaled_error m j hL hz) (abs_nonneg _)
      _ = _ := by
        rw [← sum_mul, weight_sum hn,tailCoeff,Nat.cast_succ]
        field_simp

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto
end
