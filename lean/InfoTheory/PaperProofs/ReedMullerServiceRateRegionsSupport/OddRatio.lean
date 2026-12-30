module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Minimum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The exceptional parity hyperplane for the normalized objective

On short flats, the elementary binomial majorant obtained from
(3+1)^l leaves enough of the intercept gap. On long flats,
the term of order d alone pays for both neighbors.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r d l : ℕ}

theorem short_exponent (hd : 31 ≤ d) (hl : 3*l ≤ 4*d) :
    2*d*2^l ≤ 3^(d-1) := by
  have h (n : ℕ) (hn : 31 ≤ n) : (2*n)^3 * 16^n ≤ 27^(n-1) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h₁ : 16*(2*(n+1))^3 ≤ 27*(2*n)^3 := by
        have h₂ := Nat.pow_le_pow_left (show 10*(2*(n+1)) ≤ 11*(2*n) by omega) 3
        rw [mul_pow,mul_pow 11] at h₂
        omega
      rw [show n+1-1=n-1+1 by omega,pow_succ 27,pow_succ 16]
      linarith only [Nat.mul_le_mul_right (16^n) h₁, ih]
  by_contra! h'
  have hu := Nat.pow_lt_pow_left h' (by decide : 3 ≠ 0)
  rw [mul_pow,← pow_mul 2,← pow_mul 3,mul_comm (d-1) 3,pow_mul 3,show (3:ℕ)^3=27 by decide] at hu
  have hb : 2^(l*3) ≤ 16^d := by
    rw [show (16:ℕ) = 2^4 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt.mpr ((Nat.mul_le_mul_left _ hb).trans (h d hd))) hu

theorem short_count (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 31 ≤ d)
    (hl : 3*l ≤ 4*d) (hl' : d-1 ≤ l) :
    (2:ℝ) * l.choose (d-1) * 2^(r+1) ≤ 2^l * (m.choose d:ℝ) := by
  have hc : 2^(r+1) ≤ d * m.choose d := by
    have h := Nat.four_pow_le_add_one_mul_choose (d-1)
    rw [show 2*(d-1)+1=m by omega,Nat.sub_add_cancel (by omega : 1 ≤ d),
      (middle_counts hn (by omega)).1,show (4:ℕ)=2^2 by decide,← pow_mul,
      show 2*(d-1)=r+1 by omega] at h
    exact h
  have hb : 3^(d-1)*l.choose (d-1) ≤ 4^l := by
    have h := single_le_sum (f := fun i => (3:ℕ)^i * 1^(l-i)*l.choose i)
      (fun i _ => Nat.zero_le _) (mem_range.mpr (show d-1 < l+1 by omega))
    have hsum := add_pow (3:ℕ) 1 l
    simpa using h.trans_eq (by simpa using hsum.symm : (∑ i ∈ range (l+1), (3:ℕ)^i * 1^(l-i)*l.choose i) = 4^l)
  have h₁ : 2*d*l.choose (d-1) ≤ 2^l := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^l by positivity)
    rw [← pow_two,← pow_mul,mul_comm l 2,pow_mul]
    have h := Nat.mul_le_mul_right (l.choose (d-1)) (short_exponent hd hl)
    rw [mul_right_comm] at h
    exact h.trans hb
  have h := Nat.mul_le_mul_left (2*l.choose (d-1)) hc
  have h' := Nat.mul_le_mul_right (m.choose d) h₁
  have he : 2*l.choose (d-1)*2^(r+1) ≤ 2^l*m.choose d := by linarith only [h,h']
  exact_mod_cast he

theorem intercept_gap (hm : r+2 = m) (hl : l ≤ r) :
    (2^l-1)/(9*(2:ℝ)^(r+1)) ≤ 1/intercept r m 0 - 1/intercept r m l := by
  let Q := (2:ℝ)^(r+1)
  let s := (2:ℝ)^l
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hq : 2*s ≤ Q := by
    unfold s Q
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by norm_num)
  have hh (j) (hj : j ≤ r) : 1/intercept r m j = (Q-2^j)/(3*Q-2*2^j) := by
    have h := intercept_id r m j hj
    rw [show (2:ℝ)^m=Q*2 by unfold Q; rw [← hm,pow_succ _ (r+1)]] at h
    have hx : (2:ℝ)^j ≤ s ∨ (2:ℝ)^j < Q := .inr (by
      unfold Q; exact pow_lt_pow_right₀ (by norm_num) (by omega))
    rw [div_eq_div_iff (intercept_pos (by omega) hj).ne' (by rcases hx with hx|hx <;> linarith)]
    unfold Q at *
    linarith
  rw [hh 0 (by omega),hh l hl,pow_zero]
  change (s-1)/(9*Q) ≤ (Q-1)/(3*Q-2*1) - (Q-s)/(3*Q-2*s)
  have h₁ : 0 < 3*Q-2*1 := by linarith
  have h₂ : 0 < 3*Q-2*s := by linarith
  rw [div_sub_div _ _ h₁.ne' h₂.ne',div_le_div_iff₀ (by linarith) (mul_pos h₁ h₂)]
  have h := mul_le_mul (show 3*Q-2*1 ≤ 3*Q by linarith)
    (show 3*Q-2*s ≤ 3*Q by linarith) h₂.le (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs)]

theorem parity_penalty (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 31 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 2*a ≤ b)
    (hs : 5*a*(m.choose d:ℝ) ≤ 1) (ht : (4*d-3:ℝ)*a ≤ (d+1:ℝ)*b) (hl : l ≤ r) :
    1/intercept r m l + a*((l.choose (d-1):ℝ) + l.choose (d+1)) ≤
      1/intercept r m 0 + b*l.choose d := by
  have hcost : 1/intercept r m l ≤ 1/intercept r m 0 := by
    by_cases hz : l = 0
    · rw [hz]
    exact one_div_le_one_div_of_le (intercept_pos (by omega) (Nat.zero_le _))
      (intercept_strict hm.le hl (by omega)).le
  by_cases hh : l < d-1
  · rw [Nat.choose_eq_zero_of_lt hh,Nat.choose_eq_zero_of_lt (show l < d+1 by omega),
      Nat.choose_eq_zero_of_lt (show l < d by omega)]
    simpa using hcost
  have hd' : (31:ℝ) ≤ d := by exact_mod_cast hd
  have hdc : (d+1:ℝ)*(l.choose (d+1):ℝ) ≤ (d-3:ℝ)*(l.choose d:ℝ) := by
    have h : l.choose (d+1)*(d+1) ≤ l.choose d * (d-3) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [mul_comm,mul_comm ((d:ℝ)-3),show (d:ℝ)-3=((d-3:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
    exact_mod_cast h
  by_cases h : 3*l ≤ 4*d
  · have ht' : (l.choose (d+1):ℝ) ≤ l.choose d := by
      apply le_of_mul_le_mul_left _ (show 0 < (d+1:ℝ) by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) (l.choose d)]
    have hj : a*(l.choose (d+1):ℝ) ≤ b*(l.choose d:ℝ) :=
      mul_le_mul (by linarith) ht' (by positivity) (by linarith)
    have hm' : (10:ℝ) ≤ 2^l := by
      exact le_trans (show (10:ℝ) ≤ 2^4 by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hu : a*l.choose (d-1) ≤ (2^l-1)/(9*(2:ℝ)^(r+1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (short_count hm hn hd h (by omega)) ha,
        mul_le_mul_of_nonneg_right hs (show 0 ≤ (2:ℝ)^l by positivity), hm']
    linarith [intercept_gap hm hl]
  have hl' : (d+1:ℝ)*(l.choose (d-1):ℝ) ≤ 3*d*(l.choose d:ℝ) := by
    have he := Nat.choose_succ_right_eq l (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
    have h' : (d+1)*l.choose (d-1) ≤ 3*d*l.choose d := by
      rw [mul_assoc,mul_comm d,he,mul_left_comm,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast h'
  apply add_le_add hcost
  apply le_of_mul_le_mul_left _ (show 0 < (d+1:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hl' ha,
    mul_le_mul_of_nonneg_right hdc ha,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (l.choose d) : (0:ℝ) ≤ _)]

theorem ratio_dual (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 31 ≤ d) (ho : Odd d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 2*a ≤ b)
    (hs : 5*a*(m.choose d:ℝ) ≤ 1) (ht : (4*d-3:ℝ)*a ≤ (d+1:ℝ)*b)
    (he : (m.choose d:ℝ) * (2*(d-1:ℝ)*a + d*b) = 2*m*(1/4:ℝ))
    (hu : a*((m.choose (d-1):ℝ) + m.choose (d+1)) = 1/intercept r m 0) :
    Dual (monomial r m)
      (fun x => (if x = ∅ then 1/intercept r m 0 else 0) + price3 d a b x)
      (fun I => 1/intercept r m I.val.card) := by
  intro I R hR
  rw [sum_add_distrib,sum_ite_eq']
  dsimp only
  by_cases hz : ∅ ∈ R
  · rw [ite_eq_left hz]
    apply le_add_of_le_of_nonneg _ (sum_nonneg (fun x _ => price3_nonneg ha (by linarith) x))
    by_cases h : I.val.card = 0
    · rw [h]
    exact one_div_le_one_div_of_le (intercept_pos (by omega) (Nat.zero_le _))
      (intercept_strict hm.le I.property (by omega)).le
  rw [ite_eq_right hz,zero_add]
  obtain ⟨A,rfl⟩ := cod_route_form hm hR hz
  by_cases h : A.card < m
  · obtain ⟨h₁,h₂⟩ := triple_route hm hn (by omega) ha hb he h I
    by_cases hl : I.val.card = r
    · have hid : intercept r m r = 4 := by
        unfold intercept
        rw [← hm,pow_add,pow_succ _ r,show (2:ℝ)^r*2 - 2^r = 2^r by ring]
        field_simp
        ring
      rw [hl,hid]
      exact h₁
    specialize h₂ (lt_of_le_of_ne I.property hl)
    apply le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
      (intercept_three hm.symm I.property).le)
    linarith
  have hA : A = univ := eq_of_subset_of_card_le (subset_univ A) (by
    rw [card_univ,Fintype.card_fin]; omega)
  subst A
  rw [← evenRoute,even_route_mass hn (by omega) ho,mul_sub,hu]
  linarith [parity_penalty hm hn hd ha hb hs ht I.property]

theorem odd_ratio (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 31 ≤ d) (ho : Odd d) :
    IsGreatest (monomialRatios r m) (rhoOdd r m) := by
  refine ⟨(odd_primal hm hn ho (by omega)).2,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  let M : ℝ := m.choose d
  let C := intercept r m 0
  let a := (d+1:ℝ)/(2*d*C*M)
  let b := (((m:ℝ)*d)*C-2*(d^2-1:ℝ))/(2*(d:ℝ)^2*C*M)
  have hm' : (m:ℝ)+1 = 2*d := by exact_mod_cast hn
  have hd' : (31:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < M := by unfold M; exact_mod_cast Nat.choose_pos (show d ≤ m by omega)
  have hdp : (0:ℝ) < d := by linarith
  have hc : 3 < C := intercept_three hm.symm (Nat.zero_le _)
  have hc' : 0 < C := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : 5*a*M ≤ 1 := by
    unfold a
    field_simp
    nlinarith
  have ht : (4*d-3:ℝ)*a ≤ (d+1:ℝ)*b := by
    unfold a b
    field_simp
    rw [show (m:ℝ)=2*d-1 by linarith]
    nlinarith [mul_nonneg (show 0 ≤ C-3 by linarith)
      (show 0 ≤ (2*d-1:ℝ)*d by nlinarith)]
  have hb : 2*a ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < (d+1:ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_right (show 2*((d:ℝ)+1) ≤ 4*d-3 by linarith) ha]
  have he : M * (2*(d-1:ℝ)*a + d*b) = 2*m*(1/4:ℝ) := by
    unfold a b
    field_simp
    ring
  have hu : a*((m.choose (d-1):ℝ) + m.choose (d+1)) = 1/C := by
    rw [(middle_counts hn (by omega)).1]
    change a*(M+_) = _
    unfold a
    field_simp
    unfold M
    linarith [(middle_counts hn (by omega)).2]
  have hdual := ratio_dual hm hn hd ho ha hb hs ht he hu
  have h := hdual.bound (fun x => add_nonneg (by
    split
    · exact one_div_nonneg.mpr hc'.le
    · exact le_rfl) (price3_nonneg ha (by linarith) x)) hf
  simp only [mul_one,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,one_div,inv_mul_eq_div] at h
  apply h.trans
  apply le_of_eq
  have hmass := full_mass hn (by omega) a b
  rw [(eq_div_iff (by positivity : (d+1:ℝ) ≠ 0)).mpr hmass,rhoOdd,hm']
  change C⁻¹ + M * _ / _ = 1 + 1/C - 1/(2*d:ℝ) + 4/((2*d:ℝ)^2*C)
  unfold a b
  field_simp
  rw [show (m:ℝ)=2*d-1 by linarith]
  ring

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
