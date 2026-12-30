module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Comparison with all two-object rates and the codimension-two asymptotic
-/

@[expose] public section
open Finset Filter Topology
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

theorem cod_pair_upper (hm : r+2 = m) {I J : Object r m} (hne : I ≠ J)
    {u v : ℝ} (hp : PairProjection I J u v) :
    u/intercept r m I.val.card + v/intercept r m J.val.card ≤
    1 + 2/intercept r m 0 - 1/2 := by
  let C := intercept r m 0
  have hc : 3 < C := intercept_three hm.symm (Nat.zero_le _)
  have hi (X : Object r m) : C ≤ intercept r m X.val.card ∧ intercept r m X.val.card ≤ 4 := by
    constructor
    · by_cases h : X.val.card = 0
      · rw [h]
      exact (intercept_strict hm.le X.property (by omega)).le
    unfold intercept
    rw [← le_sub_iff_add_le',div_le_iff₀ (pow_step X.property),
      show (2:ℝ)^m = 2^(r+1)*2 by rw [← hm,pow_succ _ (r+1)]]
    rw [pow_succ _ r]
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) X.property]
  have h₀ : 1 ≤ 1 + 2/C - 1/2 := by
    have h : 1/2 ≤ 2/C := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith [(hi I).1,(hi I).2]
    linarith
  have aux {X Y : Object r m} {a b : ℝ} (h : X.val.card < Y.val.card)
      (hq : PairProjection X Y a b) :
      a/intercept r m X.val.card + b/intercept r m Y.val.card ≤ 1+2/C-1/2 := by
    let A := intercept r m X.val.card
    let B := intercept r m Y.val.card
    have ha : 0 < A := intercept_pos (by omega) X.property
    have hb : 0 < B := intercept_pos (by omega) Y.property
    let S := {z : ℝ × ℝ | z.1/A + z.2/B ≤ 1+2/C-1/2}
    have hconv : Convex ℝ S := by
      intro x hx y hy s t hs ht hst
      change x.1/A+x.2/B ≤ _ at hx
      change y.1/A+y.2/B ≤ _ at hy
      change (s*x.1+t*y.1)/A+(s*x.2+t*y.2)/B ≤ _
      simp only [div_eq_mul_inv] at hx hy ⊢
      linarith only [mul_le_mul_of_nonneg_left hx hs,mul_le_mul_of_nonneg_left hy ht,
        congrArg (fun z => z*(1+2*C⁻¹-1*2⁻¹)) hst]
    have hs : quad A B 2 (B-2) ⊆ S := by
      apply convexHull_min _ hconv
      rintro x (rfl|rfl|rfl|h')
      · simpa [S] using (show 0 ≤ 1+2/C-1/2 by linarith)
      · simpa [S,ha.ne'] using h₀
      · simpa [S,hb.ne'] using h₀
      rw [Set.mem_singleton_iff] at h'
      subst x
      change 2/A+(B-2)/B ≤ _
      rw [sub_div,div_self hb.ne']
      have h₁ : 2/A ≤ 2/C := div_le_div_of_nonneg_left (by norm_num) (by linarith) (hi X).1
      have h₂ : 1/2 ≤ 2/B := by
        rw [div_le_div_iff₀ (by norm_num) hb]
        linarith [(hi Y).2]
      linarith
    exact hs (ysz_outer hm.le h (show (a,b) ∈ pairRegion X Y from hq))
  rcases lt_trichotomy I.val.card J.val.card with h|h|h
  · exact aux h hp
  · let b := (2:ℝ)^(r+1)-2*2^I.val.card
    have hb : 0 ≤ b := by
      unfold b
      rw [pow_succ]
      linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) I.property]
    have hd := pair_bound hne hp (fun x => 1 + if x = ∅ then b else 0)
      (fun _ => add_nonneg zero_le_one (by split <;> first | exact hb | exact le_rfl))
      (fun _ hR => distance_price (by omega) hR le_rfl hb)
      (fun _ hR => distance_price (by omega) hR (by rw [← h]) hb)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_finset,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,sum_ite_eq',ite_eq_left (mem_univ _),← h] at hd
    rw [← h,← add_div]
    apply le_trans _ h₀
    rw [div_le_iff₀ (intercept_pos (by omega) I.property),one_mul]
    apply le_of_mul_le_mul_left _ (pow_step I.property)
    rw [intercept_id _ _ _ I.property]
    unfold b at hd
    linarith
  · rw [add_comm]
    obtain ⟨f,hf,hi',hj'⟩ := hp
    exact aux h ⟨f,hf,hj',hi'⟩

theorem cod_ratio_strict (hm : r+2=m) (hr : 2 ≤ r) {z : ℝ}
    (hz : IsGreatest (monomialRatios r m) z) :
    1+2/intercept r m 0-1/2 < z := by
  have h : 1/intercept r m 0 < (1:ℝ)/3 :=
    one_div_lt_one_div_of_lt (by norm_num) (intercept_three hm.symm (Nat.zero_le _))
  rcases Nat.even_or_odd m with ⟨t,ht⟩|⟨t,ht⟩
  · have h' : 1/(m+2:ℝ) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 6 ≤ m+2 by omega))
    apply lt_of_lt_of_le _ (hz.2 (even_achievable hm (show m=2*t by omega)).2)
    rw [div_eq_mul_one_div 2]
    linarith
  · have h' : 1/(m+1:ℝ) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 6 ≤ m+1 by omega))
    apply lt_of_lt_of_le _ (hz.2 (odd_achievable hm ht).2)
    rw [div_eq_mul_one_div 2]
    linarith

theorem cod_ratio_error (hm : r+2=m) (hr : 2 ≤ r) {z : ℝ}
    (hz : z = 1+1/intercept r m 0-1/(m+2:ℝ) ∨
     z = 1+1/intercept r m 0-1/(m+1:ℝ) ∨ z = rhoOdd r m) :
    |z-(4/3-1/(m:ℝ))| ≤ 6/(m:ℝ)^2 := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have mp : (0:ℝ) < m := by linarith
  have hs (n : ℕ) (hn : 4 ≤ n) : (n:ℝ)^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Nat.cast_add,Nat.cast_one,pow_succ 2]
      have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hQ := hs m (by omega)
  rw [show (2:ℝ)^m=2^(r+1)*2 by rw [← hm,pow_succ _ (r+1)]] at hQ
  have hp : (0:ℝ) < 2^(r+1)-1 := by nlinarith
  have h₁ : 1/3-1/intercept r m 0 ≤ 1/(m:ℝ)^2 := by
    have he : 1/3-1/intercept r m 0 = 1/(3*(3*(2:ℝ)^(r+1)-2)) := by
      have h := intercept_id r m 0 (Nat.zero_le _)
      rw [pow_zero,show (2:ℝ)^m=2^(r+1)*2 by rw [← hm,pow_succ _ (r+1)]] at h
      have h' : 1/intercept r m 0 = ((2:ℝ)^(r+1)-1)/(3*2^(r+1)-2) := by
        rw [div_eq_div_iff (intercept_pos (by omega) (Nat.zero_le _)).ne' (by linarith)]
        linarith
      rw [h']
      have h'' : 0 < 3*(2:ℝ)^(r+1)-2 := by linarith
      field_simp
      ring
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h₂ := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<3) (intercept_three hm.symm (Nat.zero_le _))
  have h₃ : 1/(m:ℝ)-1/(m+2:ℝ) ≤ 2/(m:ℝ)^2 := by
    field_simp
    linarith
  have h₄ : 1/(m+2:ℝ) ≤ 1/(m+1:ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h₅ : 1/(m+1:ℝ) ≤ 1/(m:ℝ) := one_div_le_one_div_of_le mp (by linarith)
  have hc := intercept_three hm.symm (Nat.zero_le _)
  have h₆ : 0 ≤ 4/((m+1:ℝ)^2*intercept r m 0) := by positivity
  have h₇ : 4/((m+1:ℝ)^2*intercept r m 0) ≤ 4/(m:ℝ)^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [mul_nonneg (sq_nonneg ((m:ℝ)+1)) (show 0 ≤ intercept r m 0-1 by linarith)]
  have h₈ : 0 ≤ 1/(m:ℝ)^2 := by positivity
  rw [abs_le]
  rcases hz with rfl|rfl|rfl <;> (try unfold rhoOdd) <;>
    constructor <;> linarith [div_eq_mul_one_div 2 ((m:ℝ)^2),
      div_eq_mul_one_div 4 ((m:ℝ)^2),div_eq_mul_one_div 6 ((m:ℝ)^2)]

theorem pair_ceiling_limit :
    Tendsto (fun m : ℕ => 1+2/intercept (m-2) m 0-1/2) atTop (𝓝 (7/6)) := by
  have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / 2^m) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have he : Tendsto (fun m : ℕ => intercept (m-2) m 0) atTop (𝓝 3) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
    have hh := h.add ((h.sub h0).div ((tendsto_const_nhds (x := (1 : ℝ)/2)).sub h0)
      (by norm_num))
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hh' : (2 : ℝ)^(m-2+1) = 2^m / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),← pow_succ,show m-2+1+1 = m by omega]
    simp only [intercept,pow_zero,hh']
    congr 1
    have hp : (2 : ℝ)^m ≠ 0 := by positivity
    rw [← div_div_div_cancel_right₀ hp ((2 : ℝ)^m - 1) (2^m/2-1),
      sub_div ((2 : ℝ)^m) 1,div_self hp,sub_div ((2 : ℝ)^m/2) 1,
      div_right_comm ((2 : ℝ)^m) 2,div_self hp,one_div (2^m : ℝ)]
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (2:ℝ))).div he (by norm_num))).sub_const (1/2)
  norm_num at h
  exact h

theorem exponential_gain : 1 < 4*gainBase := by
  obtain ⟨h₁,h₂,_⟩ := slope_properties
  have h₃ : 0 < slope-1 := by linarith
  have h₄ := Real.rpow_lt_one h₃.le (by linarith) h₃
  have h₅ := Real.one_lt_rpow (show 1 < slope by linarith) (show 0 < slope by linarith)
  rw [gainBase,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
