module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.PlateauHigh
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Binomial
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}
abbrev Bits (n : ℕ) := Fin n → Fin 2
def pop (i : Bits n) := (bins i 1).val
def walshOne (a b : Fin 2) : ℝ := if a = 1 ∧ b = 1 then -1 else 1
def walsh (i j : Bits n) := ∏ l, walshOne (i l) (j l)
def kraw (n k : ℕ) : ℝ[X] := (1+X)^(n-k)*(1-X)^k

theorem pop_le (i : Bits n) : pop i ≤ n := Nat.le_of_lt_succ (bins i 1).isLt

theorem pop_flip (i : Bits n) : (bins i 0).val = n - pop i := by
  have hh := card_filter_add_card_filter_not (s := univ) (p := fun k => i k = 0)
  have ht : (fun k => ¬ i k = 0) = (fun k => i k = 1) := by
    funext k
    generalize i k = j
    fin_cases j <;> simp
  simp only [ht,card_univ,Fintype.card_fin] at hh
  unfold pop bins
  dsimp only
  omega

theorem bits_product {R : Type} [CommMonoid R] (f : Fin 2 → R) (i : Bits n) :
    ∏ l, f (i l) = (f 0)^(n-pop i) * (f 1)^pop i := by
  have he : ∏ l, f (i l) = ∏ a, f a ^ (bins i a).val := by
    rw [← prod_fiberwise_of_maps_to (g := i) (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun a _ => ?_
    simp only [bins,← prod_const]
    exact prod_congr rfl fun l hl => congrArg f (mem_filter.mp hl).2
  rw [he,Fin.prod_univ_two,pop_flip]
  rfl

theorem walsh_symm (i j : Bits n) : walsh i j = walsh j i := by
  exact prod_congr rfl fun _ _ => by simp only [walshOne,and_comm]

theorem kraw_sum (i : Bits n) :
    kraw n (pop i) = ∑ j : Bits n, C (walsh i j) * X^pop j := by
  let f (l : Fin n) (b : Fin 2) : ℝ[X] := C (walshOne (i l) b) * (if b = 1 then X else 1)
  have he l : ∑ b, f l b = (if i l = 1 then 1-X else 1+X) := by
    unfold f
    generalize i l = a
    fin_cases a <;> simp [walshOne,Fin.sum_univ_two]; ring
  calc
    _ = ∏ l, ∑ b, f l b := by
      simp_rw [he]
      rw [bits_product (fun a => if a = 1 then 1-X else 1+X)]
      simp [kraw]
    _ = _ := by
      rw [Fintype.prod_sum (κ := fun _ => Fin 2) f]
      refine sum_congr rfl fun j _ => ?_
      simp only [f,prod_mul_distrib,walsh,map_prod]
      rw [bits_product (fun a => if a = 1 then X else (1:ℝ[X])) j]
      simp

theorem kraw_coeff (i : Bits n) (k : ℕ) :
    (kraw n (pop i)).coeff k = ∑ j ∈ univ.filter (fun j : Bits n => pop j = k), walsh i j := by
  rw [kraw_sum,finsetSum_coeff,sum_filter]
  exact sum_congr rfl fun j _ => by simp only [coeff_C_mul_X_pow,eq_comm]

theorem pop_zero (n : ℕ) : pop (fun _ : Fin n => 0) = 0 := by simp [pop,bins]

theorem pop_size (n k : ℕ) : #{j : Bits n | pop j = k} = n.choose k := by
  have h := kraw_coeff (fun _ : Fin n => 0) k
  rw [pop_zero,kraw,Nat.sub_zero,pow_zero,mul_one,coeff_one_add_X_pow] at h
  simp only [walsh,walshOne,Fin.zero_ne_one,false_and,ite_false,prod_const_one,
    sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm

theorem kraw_dual (n k m : ℕ) :
    (n.choose k:ℝ)*(kraw n k).coeff m = (n.choose m:ℝ)*(kraw n m).coeff k := by
  have he a b : (n.choose a:ℝ)*(kraw n a).coeff b =
      ∑ i ∈ univ.filter (fun i : Bits n => pop i = a),
        ∑ j ∈ univ.filter (fun j : Bits n => pop j = b), walsh i j := by
    rw [← pop_size,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.mp hi).2,kraw_coeff]
  rw [he,he,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => walsh_symm _ _

theorem kraw_partial (hk : 0 < k) (hn : k ≤ n) (m : ℕ) :
    ∑ r ∈ range (m+1), (kraw n k).coeff r = (kraw (n-1) (k-1)).coeff m := by
  let p := kraw (n-1) (k-1)
  have h : kraw n k = p - p*X := by
    unfold p kraw
    rw [show n-1-(k-1) = n-k by omega]
    conv_lhs => rhs; rw [show k = k-1+1 by omega,pow_succ]
    ring
  rw [h]
  induction m with
  | zero => simp [p]
  | succ m ih => rw [sum_range_succ,ih,coeff_sub,coeff_mul_X]; unfold p; ring

theorem kraw_center_even (m h : ℕ) :
    (kraw (2*m) m).coeff (2*h) = (-1:ℝ)^h * m.choose h ∧
    (kraw (2*m) m).coeff (2*h+1) = 0 := by
  have he (l : ℕ) : kraw (2*l) l = (1-X^2)^l := by
    rw [kraw,show 2*l-l = l by omega,← mul_pow]
    congr 1
    ring
  simp_rw [he]
  induction m generalizing h with
  | zero =>
    cases h <;> simp [coeff_one,Nat.choose]
  | succ m ih =>
    rw [pow_succ,mul_sub,mul_one]
    cases h with
    | zero =>
      simpa [coeff_sub,coeff_mul_X_pow'] using ih 0
    | succ h =>
      rw [show 2*(h+1) = 2*h+2 by omega,show 2*h+2+1 = 2*h+1+2 by omega,
        coeff_sub,coeff_sub,coeff_mul_X_pow,coeff_mul_X_pow]
      rw [show 2*h+2 = 2*(h+1) by omega,show 2*h+1+2 = 2*(h+1)+1 by omega]
      rw [(ih h).1,(ih h).2,(ih (h+1)).1,(ih (h+1)).2,Nat.choose_succ_succ,pow_succ]
      push_cast
      constructor <;> ring

theorem kraw_center (n h : ℕ) :
    (kraw n (n/2)).coeff (2*h) = (-1:ℝ)^h * (n/2).choose h := by
  let m := n/2
  rcases show n=2*m ∨ n=2*m+1 by unfold m; omega with he|he
  · change (kraw n m).coeff _ = _ * (m.choose h:ℝ); rw [he]; exact (kraw_center_even m h).1
  · have ht : kraw n m = kraw (2*m) m + kraw (2*m) m * X := by
      unfold kraw
      rw [show n-m = 2*m-m+1 by omega,pow_succ]
      ring
    change (kraw n m).coeff _ = _ * (m.choose h:ℝ)
    rw [ht,coeff_add,(kraw_center_even m h).1,add_eq_left]
    cases h with
    | zero => simp
    | succ h =>
      rw [show 2*(h+1) = 2*h+1+1 by omega,coeff_mul_X]
      exact (kraw_center_even m h).2

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
