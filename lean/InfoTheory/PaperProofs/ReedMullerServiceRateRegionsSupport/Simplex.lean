module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Quadrilateral
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Hyperplanes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The simplex ratio beyond the parity threshold

The pair with the constant and a top-order object attains the proposed
value throughout the interior. Interpolating two previously proved
global price inequalities proves the converse in the parity regime.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

noncomputable def monomialRatios (r m : ℕ) :=
  Ratios (monomial r m) (fun _ => 1) (fun I => intercept r m I.val.card)

noncomputable def targetRatio (r m : ℕ) : ℝ :=
  1 + 2 / intercept r m 0 - 2^(r+1) / 2^m

theorem ratio_lower (hr : 2 ≤ r) (hm : r+2 ≤ m) :
    targetRatio r m ∈ monomialRatios r m := by
  obtain ⟨J,_,hj⟩ := exists_subset_card_eq (show r ≤ (univ : Cube m).card by
    rw [card_univ,Fintype.card_fin]; omega)
  let X := origin r m
  let Y : Object r m := ⟨J,hj.le⟩
  have hx : X.val.card = 0 := by simp [X,origin]
  have hy : Y.val.card = r := hj
  have hl : X.val.card < Y.val.card := by omega
  have hn : X ≠ Y := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have hp := pair_corner hm hl (by simp [X,Y,origin,hj]) (by simp [X,origin])
  refine ⟨_,((pair_iff _ _ _ _).mp hp).2,?_⟩
  have hb : intercept r m r = (2:ℝ)^m / 2^r := by
    unfold intercept
    rw [pow_succ,show (2:ℝ)^r*2 - 2^r = 2^r by ring]
    field_simp
    ring
  have he := pair_sum_demand hn 2 (intercept r m Y.val.card - 2)
    (fun i => (intercept r m i.val.card)⁻¹)
  simp only [hx,hy,hb,inv_mul_eq_div] at he
  simp only [hy,hb]
  rw [he]
  unfold targetRatio
  have hs : ((2:ℝ)^m / 2^r - 2) / (2^m / 2^r) = 1 - 2^(r+1)/2^m := by
    rw [pow_succ]
    field_simp
  rw [hs]
  ring

theorem intercept_id (r m l : ℕ) (hl : l ≤ r) :
    (2^(r+1)-2^l)*intercept r m l = 2^m+2^(r+1)-2*2^l := by
  unfold intercept
  rw [mul_add,mul_div_cancel₀ _ (pow_step hl).ne']
  ring

theorem parity_ratio (hr : 2 ≤ r) (hm : r+2 ≤ m)
    (hN : ((2:ℝ)^(r+1)-2)^2 ≤ 2^m) :
    IsGreatest (monomialRatios r m) (targetRatio r m) := by
  refine ⟨ratio_lower hr hm,?_⟩
  rintro z ⟨a,ha,rfl⟩
  let Q := (2:ℝ)^(r+1)
  let N := (2:ℝ)^m
  let A := intercept r m 0
  let T := Q-1-N/A
  have hp : 0 < A := intercept_pos (by omega) (Nat.zero_le _)
  have hq : 2 ≤ Q := le_self_pow₀ (by norm_num) (by omega)
  have hid : (Q-1)*A = N+Q-2 := by simpa [Q,N,A] using intercept_id r m 0 (by omega)
  have ht : 0 ≤ T := by
    unfold T
    rw [sub_nonneg,div_le_iff₀ hp]
    linarith
  have ht' : T ≤ 1 := by
    unfold T
    rw [sub_le_comm,le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ (show 0 < Q-1 by linarith)
    calc
      _ = (Q-2)*(N+Q-2) := by rw [← hid]; ring
      _ ≤ _ := by change (Q-2)^2 ≤ N at hN; nlinarith
  have hcoef (I : Object r m) :
      N*(a I / intercept r m I.val.card) ≤
      (Q - 2^I.val.card) * a I - if I = origin r m then T*a I else 0 := by
    by_cases he : I = origin r m
    · rw [ite_eq_left he,show I.val.card = 0 by simp [he,origin],pow_zero]
      change N*(a I / A) ≤ _
      unfold T
      rw [show N*(a I / A) = (N/A)*a I by ring]
      linarith
    rw [ite_eq_right he,sub_zero]
    have hi := intercept_pos (by omega : r < m) I.property
    have hh : 2 * (2:ℝ)^I.val.card ≤ Q := by
      unfold Q
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) I.property) (by norm_num)
    have hid' := intercept_id r m I.val.card I.property
    change (Q - 2^I.val.card)*_ = N + Q - 2 * 2^I.val.card at hid'
    rw [show N*(a I / intercept r m I.val.card) =
        (N/intercept r m I.val.card)*a I by ring]
    apply mul_le_mul_of_nonneg_right _ (ha.nonneg _)
    rw [div_le_iff₀ hi]
    linarith
  have h := sum_le_sum (s := univ) (fun I _ => hcoef I)
  rw [← mul_sum,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at h
  have hu := uniform_weighted (by omega) ha
  have he := parity_weighted (by omega) (by omega) ha
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left he ht)
  apply le_of_mul_le_mul_left _ (show 0 < N by unfold N; positivity)
  apply h.trans
  have hval : N * targetRatio r m = N+Q-2-2*T := by
    change N*(1+2/A-Q/N) = _
    unfold T
    have hn : 0 < N := by unfold N; positivity
    field_simp
    ring
  rw [hval]
  unfold Q N
  linarith

theorem ratio_tail (hr : 2 ≤ r) (hm : 2*r+2 ≤ m) :
    IsGreatest (monomialRatios r m) (targetRatio r m) := by
  apply parity_ratio hr (by omega)
  have hq : 2 ≤ (2:ℝ)^(r+1) := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ ((2:ℝ)^(r+1))^2 := by nlinarith
    _ = 2^(2*r+2) := by rw [← pow_mul,show (r+1)*2 = 2*r+2 by omega]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
