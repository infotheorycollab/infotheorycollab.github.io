module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Sampling
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.EvenSample

open Finset Real

/-- A direct alternative to the Jacobi eigenvalue argument. When the diagonal
term is large, propagate two estimates on the adjacent scaled values and
one on their difference. -/
theorem step {u w t A B p q : ℝ} (hq : 0 < q) (ht : 0 ≤ t)
    (hA : A ≤ p) (hB : 0 ≤ B) (hAB : B ≤ q*A)
    (hu : |u| ≤ t) (hw : |q*w| ≤ t) (hd : |u-q*w| ≤ t) :
    |A*u-B*w| ≤ p*t ∧ |(A*u-B*w)-p*u| ≤ p*t := by
  have hu' := abs_le.mp hu
  have hw' := abs_le.mp hw
  have hd' := abs_le.mp hd
  have ha := mul_le_mul_of_nonneg_right hA ht
  constructor
  · apply le_of_mul_le_mul_left _ hq
    rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq,abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu'.1 (sub_nonneg.mpr hAB),
        mul_le_mul_of_nonneg_left hd'.1 hB,mul_le_mul_of_nonneg_left ha hq.le]
    · linarith [mul_le_mul_of_nonneg_left hu'.2 (sub_nonneg.mpr hAB),
        mul_le_mul_of_nonneg_left hd'.2 hB,mul_le_mul_of_nonneg_left ha hq.le]
  apply le_of_mul_le_mul_left _ hq
  rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq,abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu'.2 (mul_nonneg hq.le (sub_nonneg.mpr hA)),
      mul_le_mul_of_nonneg_left hw'.2 hB,mul_le_mul_of_nonneg_right hAB ht]
  · linarith [mul_le_mul_of_nonneg_left hu'.1 (mul_nonneg hq.le (sub_nonneg.mpr hA)),
      mul_le_mul_of_nonneg_left hw'.1 hB,mul_le_mul_of_nonneg_right hAB ht]

variable {r : ℕ} {c x : ℝ} {u a b : ℕ → ℝ}

theorem propagate (hc : 0 < c) (hx : 0 ≤ x)
    (ha : ∀ j < r, 0 ≤ a j ∧ a j ≤ 2*c)
    (hb : ∀ j < r, 0 ≤ b j ∧ b j ≤ c^2) (hb0 : b 0 = 0)
    (hu : u 0 = 1)
    (hr : ∀ j < r, u (j+1) = (x-a j)*u j - b j*u (j-1)) :
    0 ≤ u r ∨ |u r| ≤ (3*c)^r ∨ |u r| ≤ ∏ j ∈ range r, (4*c-a j) := by
  by_cases hlarge : 4*c ≤ x
  · left
    suffices ∀ j ≤ r, 0 ≤ u j ∧ (0 < j → c*u (j-1) ≤ u j) from (this r le_rfl).1
    intro j
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      intro hj
      obtain ⟨hp,hl⟩ := ih (by omega)
      have he : b j*u (j-1) ≤ c*u j := by
        by_cases h0 : j = 0
        · rw [h0,hb0,zero_mul,hu,mul_one]; exact hc.le
        have ht := hl (by omega)
        rcases le_total (u (j-1)) 0 with hh | hh
        · exact (mul_nonpos_of_nonneg_of_nonpos (hb j hj).1 hh).trans (mul_nonneg hc.le hp)
        nlinarith [mul_le_mul_of_nonneg_right (hb j hj).2 hh,mul_le_mul_of_nonneg_left ht hc.le]
      have hh : c*u j ≤ u (j+1) := by
        rw [hr j hj]
        linarith [mul_le_mul_of_nonneg_right (show 2*c ≤ x-a j by linarith [(ha j hj).2]) hp]
      exact ⟨(mul_nonneg hc.le hp).trans hh,fun _ => hh⟩
  by_cases hsmall : x ≤ 5*c/2
  · right; left
    suffices ∀ j ≤ r, |u j| ≤ (3*c)^j from this r le_rfl
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      cases j with
      | zero => simp [hu]
      | succ j =>
        rw [hr j hj,pow_succ]
        have he : |b j*u (j-1)| ≤ c/2 * (3*c)^j := by
          rw [abs_mul,abs_of_nonneg (hb j hj).1]
          cases j with
          | zero => rw [hb0,zero_mul]; positivity
          | succ j =>
            rw [Nat.succ_sub_one,pow_succ]
            have hle := mul_le_mul (hb _ hj).2 (ih j (by omega) (by omega)) (abs_nonneg _) (sq_nonneg _)
            linarith [show 0 ≤ c^2 * (3*c)^j by positivity]
        have hm := mul_le_mul (show |x-a j| ≤ 5*c/2 by
          rw [abs_le]; constructor <;> linarith [(ha j hj).1,(ha j hj).2])
          (ih j (by omega) (by omega)) (abs_nonneg _) (by positivity)
        apply (abs_sub _ _).trans
        rw [abs_mul]
        linarith
  right; right
  let p (j : ℕ) := 4*c-a j
  let t (j : ℕ) := ∏ i ∈ range j, p i
  have hp (j) (hj : j < r) : 2*c ≤ p j := by unfold p; linarith [(ha j hj).2]
  have ht (j) (hj : j ≤ r) : 0 < t j := prod_pos fun i hi => by
    have := mem_range.mp hi
    linarith [hp i (by omega)]
  suffices ∀ j ≤ r, |u j| ≤ t j ∧ (0 < j → |u j-p (j-1)*u (j-1)| ≤ t j) from
    (this r le_rfl).1
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    cases j with
    | zero => simp [hu,t]
    | succ j =>
      have he : t (j+1) = p j*t j := prod_range_succ_comm _ _
      rw [he,Nat.succ_sub_one,hr j hj]
      have ha' : c/2 ≤ x-a j := by linarith [(ha j hj).2]
      have hl : x-a j ≤ p j := by unfold p; linarith
      by_cases hz : j = 0
      · subst j
        simp only [hu,hb0,mul_one,sub_zero,t,prod_range_zero]
        constructor
        · exact abs_le.mpr ⟨by linarith,hl⟩
        · intro _; rw [abs_le]; constructor <;> linarith
      obtain ⟨hi,hd⟩ := ih j (by omega) (by omega)
      have hq := hp (j-1) (by omega)
      have hw : |p (j-1)*u (j-1)| ≤ t j := by
        rw [abs_mul,abs_of_pos (by linarith : 0 < p (j-1))]
        have he' : t j = p (j-1)*t (j-1) := by cases j <;> first | contradiction | exact prod_range_succ_comm _ _
        rw [he']
        exact mul_le_mul_of_nonneg_left (ih _ (by omega : j-1 < j+1) (by omega)).1 (by linarith)
      have hAB : b j ≤ p (j-1)*(x-a j) := by
        linarith [(hb j hj).2,mul_le_mul hq ha' (by linarith) (by linarith)]
      obtain ⟨h1,h2⟩ := step (by linarith : 0 < p (j-1)) (ht _ (by omega : j ≤ r)).le hl
        (hb j hj).1 hAB hi hw (hd (by omega))
      exact ⟨h1,fun _ => h2⟩


def falling (Q : ℝ) (j : ℕ) := ∏ i ∈ range j, (Q-i)
def edge (Q : ℝ) (i : ℕ) := (i:ℝ) * (Q-i+1)
def diagonal (Q : ℝ) (j : ℕ) := edge Q (2*j) + edge Q (2*j+1)
def off (Q : ℝ) (j : ℕ) := edge Q (2*j) * edge Q (2*j-1)

variable {α : Type*} [DecidableEq α] {T : Finset α} {z : α → ℝ}
def scaled (T : Finset α) (z : α → ℝ) (j : ℕ) := falling T.card j * sample T z j

theorem scaled_rec (hz : ∀ x ∈ T, z x ^ 2 = 1) {i : ℕ} (hi : i+2 ≤ T.card) :
    scaled T z (i+2) = (∑ x ∈ T, z x)*scaled T z (i+1) -
      edge T.card (i+1)*scaled T z i := by
  unfold scaled falling edge
  rw [prod_range_succ,prod_range_succ]
  push_cast
  linear_combination ((∏ j ∈ range i, ((T.card:ℝ)-j)) * ((T.card:ℝ)-i)) *
    sample_recurrence hz hi

theorem even_rec (hz : ∀ x ∈ T, z x ^ 2 = 1) {j : ℕ} (hj : 2*(j+1) ≤ T.card) :
    scaled T z (2*(j+1)) = ((∑ x ∈ T, z x)^2-diagonal T.card j)*scaled T z (2*j) -
      off T.card j*scaled T z (2*(j-1)) := by
  cases j with
  | zero =>
    have h : scaled T z 1 = ∑ x ∈ T, z x := by
      have ht : (T.card:ℝ) ≠ 0 := by exact_mod_cast show T.card ≠ 0 by omega
      simp [scaled,falling,sample,rawProduct,powersetCard_one]
      exact mul_div_cancel₀ _ ht
    have he := scaled_rec hz (show 0+2 ≤ T.card by omega)
    rw [h] at he
    simp only [diagonal,off,Nat.mul_zero,Nat.zero_sub,
      show edge T.card 0 = 0 by simp [edge],zero_mul,sub_zero,zero_add,mul_one]
    have hu : scaled T z 0 = 1 := by simp [scaled,falling,sample,rawProduct]
    rw [hu] at he ⊢
    linear_combination he
  | succ j =>
    let D := ∑ x ∈ T, z x
    unfold diagonal off
    rw [Nat.succ_sub_one,Nat.mul_succ,Nat.mul_succ,show 2*j+2-1 = 2*j+1 by omega]
    linear_combination scaled_rec hz (show 2*j+2+2 ≤ T.card by omega) +
      D * scaled_rec hz (show 2*j+1+2 ≤ T.card by omega) +
      edge T.card (2*j+2) * scaled_rec hz (show 2*j+2 ≤ T.card by omega)

variable {Q : ℝ}

theorem falling_lower (hr : 1 ≤ r) (hq : 8*(r:ℝ) ≤ Q) :
    (Q*(Q-2*r+1))^r ≤ falling Q (2*r) := by
  have h (i) (hi : i ∈ range (2*r)) : (i:ℝ) ≤ 2*r-1 := by
    have : (i:ℝ)+1 ≤ 2*r := by exact_mod_cast mem_range.mp hi
    linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply le_of_sq_le_sq _ (show 0 ≤ falling Q (2*r) from
    prod_nonneg fun i hi => by linarith [h i hi])
  rw [← pow_mul,mul_comm r 2,sq]
  unfold falling
  nth_rw 2 [← prod_range_reflect (fun i => Q-(i:ℝ)) (2*r)]
  rw [← prod_mul_distrib,← card_range (2*r),← prod_const,card_range]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith) (by linarith)) fun i hi => ?_
  have hh := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ 2*r-1),Nat.cast_sub (by omega : 1 ≤ 2*r)]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr (h i hi))]

theorem edge_range (_hr : 1 ≤ r) (hq : 8*(r:ℝ) ≤ Q) {i : ℕ} (hi : i < 2*r) :
    (i:ℝ)*(Q-2*r+2) ≤ edge Q i ∧ edge Q i ≤ (2*r-1)*(Q-2*r+2) := by
  have hi' : (i:ℝ)+1 ≤ 2*r := by exact_mod_cast hi
  unfold edge
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · nlinarith [mul_nonneg (show 0 ≤ 2*(r:ℝ)-1-i by linarith)
        (show 0 ≤ Q-2*r+2-i by linarith)]

theorem diagonal_range (hr : 1 ≤ r) (hq : 8*(r:ℝ) ≤ Q) {j : ℕ} (hj : j < r) :
    (4*j+1:ℝ)*(Q-2*r+2) ≤ diagonal Q j ∧ diagonal Q j ≤ 2*((2*r-1)*(Q-2*r+2)) := by
  have h1 := edge_range hr hq (show 2*j < 2*r by omega)
  have h2 := edge_range hr hq (show 2*j+1 < 2*r by omega)
  push_cast at h1 h2
  unfold diagonal
  constructor <;> linarith

theorem envelope (hr : 1 ≤ r) (hq : 8*(r:ℝ) ≤ Q) :
    ∏ j ∈ range r, (4*((2*r-1)*(Q-2*r+2))-diagonal Q j) ≤ (6*r*(Q-2*r+1))^r := by
  let p (j : ℕ) := 4*((2*r-1)*(Q-2*r+2))-diagonal Q j
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp (i) (hi : i ∈ range r) : 0 ≤ p i := by
    unfold p
    linarith [(diagonal_range hr hq (mem_range.mp hi)).2,
      mul_nonneg (show 0 ≤ 2*(r:ℝ)-1 by linarith) (show 0 ≤ Q-2*r+2 by linarith)]
  change ∏ i ∈ range r, p i ≤ _
  apply le_of_sq_le_sq _ (pow_nonneg (mul_nonneg (by positivity) (by linarith)) _)
  rw [sq,← pow_mul,mul_comm r 2,pow_mul]
  nth_rw 2 [← prod_range_reflect p r]
  rw [← prod_mul_distrib]
  have he : ∏ _i ∈ range r, (6*r*(Q-2*r+1))^2 = ((6*r*(Q-2*r+1))^2)^r := by simp
  rw [← he]
  refine prod_le_prod₀ (fun j hj => mul_nonneg (hp j hj) (hp _ (mem_range.mpr (by omega)))) ?_
  intro i hi
  have hi' := mem_range.mp hi
  have h1 := (diagonal_range hr hq hi').1
  have h2 := (diagonal_range hr hq (show r-1-i < r by omega)).1
  rw [Nat.cast_sub (by omega : i ≤ r-1),Nat.cast_sub hr,Nat.cast_one] at h2
  have hh : p i + p (r-1-i) ≤ 2*(6*r*(Q-2*r+1)) := by unfold p; linarith
  have hp' := hp _ (mem_range.mpr (show r-1-i < r by omega))
  nlinarith [sq_nonneg (p i - p (r-1-i)),pow_le_pow_left₀ (add_nonneg (hp i hi) hp') hh 2]


/-- Lemma 4(i). The number of sampled signs is 2r. -/
theorem sample_lower (hz : ∀ x ∈ T, z x ^ 2 = 1) (hr : 1 ≤ r)
    (ht : 8*r ≤ T.card) :
    -((3*(2*r:ℝ)/T.card)^r) ≤ sample T z (2*r) := by
  let Q := (T.card:ℝ)
  let c := (2*r-1)*(Q-2*r+2)
  have hq : 8*(r:ℝ) ≤ Q := by unfold Q; exact_mod_cast ht
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hc : 0 < c := mul_pos (by linarith) (by linarith)
  have hQ : 0 < Q := by linarith
  have hR : 0 < Q-2*r+1 := by linarith
  have ha (j) (hj : j < r) : 0 ≤ diagonal Q j ∧ diagonal Q j ≤ 2*c := by
    have he := diagonal_range hr hq hj
    exact ⟨(mul_nonneg (by positivity) (by linarith)).trans he.1,he.2⟩
  have hb (j) (hj : j < r) : 0 ≤ off Q j ∧ off Q j ≤ c^2 := by
    have he (i : ℕ) (hi : i < 2*r) : 0 ≤ edge Q i ∧ edge Q i ≤ c :=
      ⟨(mul_nonneg (by positivity) (by linarith)).trans (edge_range hr hq hi).1,
        (edge_range hr hq hi).2⟩
    have h1 := he (2*j) (by omega)
    have h2 := he (2*j-1) (by omega)
    exact ⟨mul_nonneg h1.1 h2.1,by rw [sq]; exact mul_le_mul h1.2 h2.2 h2.1 hc.le⟩
  have hl : -(6*r*(Q-2*r+1))^r ≤ scaled T z (2*r) := by
    have hp := propagate (u := fun j => scaled T z (2*j)) hc (sq_nonneg (∑ x ∈ T,z x)) ha hb
      (by simp [off,edge]) (by simp [scaled,falling,sample,rawProduct])
      (fun j hj => even_rec hz (by omega))
    rcases hp with h | h | h
    · exact (neg_nonpos.mpr (pow_nonneg (by positivity) _)).trans h
    · have he : 3*c ≤ 6*r*(Q-2*r+1) := by unfold c; linarith
      exact (neg_le_neg (pow_le_pow_left₀ (by positivity) he r)).trans (abs_le.mp h).1
    exact (neg_le_neg (envelope hr hq)).trans (abs_le.mp h).1
  have hf := falling_lower hr hq
  apply le_of_mul_le_mul_left _ ((show 0 < (Q*(Q-2*r+1))^r by positivity).trans_le hf)
  rw [mul_neg]
  refine le_trans (neg_le_neg ?_) hl
  calc
    (6*r*(Q-2*r+1))^r = (Q*(Q-2*r+1))^r * (3*(2*r:ℝ)/T.card)^r := by
      rw [← mul_pow]
      congr 1
      change _ = Q * _ * (_ / Q)
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.EvenSample
