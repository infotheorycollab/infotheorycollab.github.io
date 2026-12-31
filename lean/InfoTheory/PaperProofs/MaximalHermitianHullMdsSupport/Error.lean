module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
variable {k n q m r h : ℕ}

theorem ceil_gap (hq : 0 < q) : (k ⌈/⌉ q) * q < k + q := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have := Nat.div_mul_le_self (k+q-1) q
  omega

/-- The two strict hyperbolic error estimates, clearing denominators 2n. -/
theorem strict_error (hq : 0 < q) (hn : n ≤ q*q) (hk : 0 < k) (hk' : 2*k ≤ n) :
    let a := k ⌈/⌉ q
    let b := (n-k) ⌈/⌉ q
    let M := (n-1)/q
    2*n*(a*(b*q+M)/(a+b)) < 2*k*(n-k)+2*n*q+n*M ∧
      2*k*(n-k)+2*n*q+n*M < 2*k*(n-k)+3*n*q := by
  intro a b M
  have hm : M < q := (Nat.div_lt_iff_lt_mul hq).mpr
    (by have := Nat.mul_pos hq hq; omega)
  have ha : 0 < a := by
    have he : k ≤ q*a := (ceilDiv_le_iff_le_mul hq).mp le_rfl
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at he
    omega
  have hab : a ≤ b := (gc_mul_ceilDiv hq).monotone_l (show k ≤ n-k by omega)
  have ha' : a*q < k+q := ceil_gap hq
  have hb' : b*q < n-k+q := ceil_gap hq
  have hsum : k+(n-k) = n := by omega
  constructor
  · have e1 := Nat.mul_lt_mul_of_pos_left hb' (Nat.mul_pos ha hk)
    have e2 := Nat.mul_le_mul_left (b*(n-k)) ha'.le
    have e3 := Nat.mul_le_mul_left (M*n) hab
    have e4 := Nat.mul_le_mul_left q (Nat.zero_le (a*(n-k)+b*k))
    have e5 := Nat.div_mul_le_self (a*(b*q+M)) (a+b)
    have e6 := Nat.mul_le_mul_left (2*n) e5
    apply Nat.lt_of_mul_lt_mul_right (a := a+b)
    rw [← hsum] at e3 e6 ⊢
    rw [Nat.add_sub_cancel_left]
    linarith only [e1,e2,e3,e4,e6]
  · have := Nat.mul_lt_mul_of_pos_left hm (show 0 < n by omega)
    linarith

theorem full_error (hq : 3 ≤ q) (hk : 2*k ≤ q*q+1)
    (he : k = m*q+r) (hr : r < q) (hm : 1 ≤ m)
    (hh : h+m*m ≤ k+(m-1-r)) :
    2*(q*q+1)*h < 2*k*(q*q+1-k)+3*(q*q+1)*q := by
  have hmq : 2*m ≤ q := by
    by_contra! e
    have h := Nat.mul_le_mul_right q (show q+1 ≤ 2*m by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_assoc] at h
    omega
  have hk' : k < (m+1)*q := by rw [Nat.add_mul,one_mul]; omega
  have hk2 := Nat.mul_lt_mul_of_le_of_lt hk'.le hk' (by omega)
  have h1 := Nat.mul_le_mul_left (q*q+1) (show h+m*m+1 ≤ k+m by omega)
  have h2 := Nat.mul_le_mul_left (q*q+1) hmq
  have h3 : k + (q*q+1-k) = q*q+1 := by omega
  have h4 := congrArg (k*·) h3
  linarith only [hk2,h1,h2,h4,Nat.zero_le m,Nat.zero_le (m*m)]

end InfoTheory.PaperProofs.MaximalHermitianHullMds
