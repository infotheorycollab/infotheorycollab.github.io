import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ProfileSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! Theorem 1, deterministic part of the converse for both channels. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Finset
noncomputable section

def profileC (J : ℝ) : ℝ := 3/2 * (J/2)^(2/3:ℝ)

lemma profile_constants {J : ℝ} (hl : 27/256 ≤ J) (hu : J ≤ 1/4) :
    0 ≤ profileC J ∧ profileC J ≤ 2*J ∧ profileC J ≤ 3/8 ∧
    ∀ a : ℝ, 0 ≤ a → 2*a*profileC J ≤ a^3 + J := by
  have hj : 0 ≤ J/2 := by linarith
  let b := (J/2)^(1/3:ℝ)
  have hb : 0 ≤ b := Real.rpow_nonneg hj _
  have h3 : b^3 = J/2 := by
    unfold b
    rw [← Real.rpow_mul_natCast hj]
    norm_num
  have hc : profileC J = 3/2*b^2 := by
    unfold profileC b
    rw [← Real.rpow_mul_natCast hj]
    norm_num
  have hL : 3/8 ≤ b := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 3/8) hb (by decide : 3 ≠ 0)).mp
    linarith only [h3, hl]
  have hU : b ≤ 1/2 := by
    apply (pow_le_pow_iff_left₀ hb (by norm_num : (0:ℝ) ≤ 1/2) (by decide : 3 ≠ 0)).mp
    linarith only [h3, hu]
  rw [hc]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · linarith only [h3, mul_le_mul_of_nonneg_right hL (sq_nonneg b)]
  · linarith only [pow_le_pow_left₀ hb hU 2]
  · intro a ha
    linarith only [h3, mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+2*b by positivity)]

/-- The upper tail of an increasing integrand has at least the full mean. -/
lemma profile_tail (F : ℝ → ℝ) (hm : MonotoneOn F (Set.Icc 0 1))
    {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    (1-v)*(∫ x in (0:ℝ)..1, F x) ≤ ∫ x in v..1, F x := by
  have iL : IntervalIntegrable F volume 0 v := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hv]
    exact hm.mono (Set.Icc_subset_Icc le_rfl hu)
  have iR : IntervalIntegrable F volume v 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hu]
    exact hm.mono (Set.Icc_subset_Icc hv le_rfl)
  have hL : (∫ x in (0:ℝ)..v, F x) ≤ ∫ _ in (0:ℝ)..v, F v := by
    refine intervalIntegral.integral_mono_on hv iL intervalIntegrable_const fun x hx => ?_
    exact hm ⟨hx.1, hx.2.trans hu⟩ ⟨hv,hu⟩ hx.2
  have hR : (∫ _ in v..1, F v) ≤ ∫ x in v..1, F x := by
    refine intervalIntegral.integral_mono_on hu intervalIntegrable_const iR fun x hx => ?_
    exact hm ⟨hv,hu⟩ ⟨hv.trans hx.1, hx.2⟩ hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hL hR
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR]
  linarith only [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hR hv]

def profileArea (F : ℝ → ℝ) (s d : ℝ) :=
  if d = 0 then 2*s*F 1 else (2*d)⁻¹ * ∫ u in max (1-4*(s*d)) 0..1, F u

lemma profile_min (F : ℝ → ℝ) (hm : MonotoneOn F (Set.Icc 0 1))
    {J x s d : ℝ} (he : (∫ u in (0:ℝ)..1, F u) = J)
    (hl : 27/256 ≤ J) (hu : J ≤ 1/4)
    (hx : 0 < x) (hs : s*x = 1) (hd : 0 ≤ d) :
    profileC J ≤ (s*d)^2/2 + x*profileArea F s d ∧ 0 ≤ profileArea F s d := by
  obtain ⟨_,hc,_,hmin⟩ := profile_constants hl hu
  have hj : 0 ≤ J := by linarith
  have hsp : 0 < s := pos_of_mul_pos_left (by linarith only [hs] : 0 < s*x) hx.le
  unfold profileArea
  by_cases h : d = 0
  · have h1 : J ≤ F 1 := by
      have hi : IntervalIntegrable F volume 0 1 := by
        apply MonotoneOn.intervalIntegrable
        rwa [Set.uIcc_of_le zero_le_one]
      have hh : (∫ u in (0:ℝ)..1, F u) ≤ ∫ _ in (0:ℝ)..1, F 1 := by
        refine intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
          fun u hmem => hm hmem ⟨zero_le_one,le_rfl⟩ hmem.2
      simpa [he, intervalIntegral.integral_const] using hh
    rw [ite_eq_left h, h]
    have hf : 0 ≤ F 1 := hj.trans h1
    exact ⟨by linarith only [hc,h1,congrArg (fun z => z*F 1) hs], by positivity⟩
  rw [ite_eq_right h]
  have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
  let a := s*d
  have ha : 0 < a := mul_pos hsp hd'
  have heq : 2*a*x*(2*d)⁻¹ = 1 := by
    unfold a
    field_simp
    <;> linarith
  change profileC J ≤ a^2/2 + x*((2*d)⁻¹ * ∫ u in max (1-4*a) 0..1, F u) ∧
    0 ≤ (2*d)⁻¹ * ∫ u in max (1-4*a) 0..1, F u
  by_cases hb : 1-4*a ≤ 0
  · rw [max_eq_right hb, he]
    refine ⟨?_, by positivity⟩
    apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    linarith only [hmin a ha.le, congrArg (fun z => z*J) heq]
  have hv := (lt_of_not_ge hb).le
  rw [max_eq_left hv]
  have ht := profile_tail F hm hv (by linarith)
  rw [he] at ht
  let T := ∫ u in 1-4*a..1, F u
  have hT : 4*a*J ≤ T := by unfold T; linarith only [ht]
  have hn : 0 ≤ T := le_trans (by positivity) hT
  refine ⟨?_, mul_nonneg (by positivity) hn⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  change 2*a*profileC J ≤ 2*a*(a^2/2 + x*((2*d)⁻¹ * T))
  linarith only [mul_le_mul_of_nonneg_left hc ha.le, hT, congrArg (fun z => z*T) heq,
    show 0 ≤ a^3 by positivity]

lemma profile_error {x s d A B c k : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hs : s*x = 1)
    (hk : 0 ≤ k) (hK : k*x ≤ 2) (hc : 0 ≤ c) (hC : c ≤ 3/8)
    (hA : 0 ≤ A) (hB : A-1 ≤ B) (hmin : c ≤ (s*d)^2/2 + x*A) :
    k*x^3 ≤ 1/2 ∧
    c*x^5 - 7*(x^3)^2 ≤ (1-2*k*x^3)*(x^3*d^2/2) + (x^3)^2*B - k^2*(x^3)^3 := by
  have hkt : k*x^3 ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg x),
      pow_le_pow_left₀ hx.le hx' 2]
  refine ⟨hkt, ?_⟩
  have h0 : c*x^5 ≤ x^3*d^2/2 + x^6*A := by
    have e : (s*x)^2 * (x^3*d^2/2) = x^3*d^2/2 := by rw [hs]; ring
    linarith only [e, mul_le_mul_of_nonneg_right hmin (show 0 ≤ x^5 by positivity)]
  have h1 : (1-2*k*x^3)*(c*x^5) ≤ (1-2*k*x^3)*(x^3*d^2/2) + x^6*A := by
    linarith only [mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-2*k*x^3 by linarith),
      show 0 ≤ k*x^9*A by positivity]
  have h2 : k*x*c ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hK hc, hC]
  linarith only [h1, mul_le_mul_of_nonneg_left hB (show 0 ≤ x^6 by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ x^7 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK 2)
      (show 0 ≤ x^7 by positivity),
    mul_le_mul_of_nonneg_right (show x ≤ 1 by linarith) (show 0 ≤ x^6 by positivity)]

/-- At K = floor(2 t^(-1/3)) the pair expression itself gives the
Theorem 1 lower bound. The two admissibility conditions are conclusions. -/
theorem profile_converse {t d J : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) (hd : 0 ≤ d)
    (F : ℝ → ℝ) (h0 : F 0 = 0) (h1 : F 1 ≤ 1) (hm : MonotoneOn F (Set.Icc 0 1))
    (he : (∫ u in (0:ℝ)..1, F u) = J) (hl : 27/256 ≤ J) (hu : J ≤ 1/4)
    (r : ℕ → ℝ) (hr : ∀ k, 1-2*d*k ≤ r k) (hU : ∀ k, r k ≤ 1) (hn : ∀ k, 0 ≤ F (r k)) :
    let s := t^(-(1/3:ℝ))
    let K := ⌊2*s⌋₊
    1 ≤ K ∧ K*t ≤ 1/2 ∧
    profileC J*t^(5/3:ℝ) - 7*t^2 ≤ (1-2*(K:ℝ)*t)*(t*d^2/2) +
      t^2*(∑ j ∈ range K, F (r (j+1))) - (K:ℝ)^2*t^3 := by
  intro s K
  let x := t^(1/3:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos ht _
  have hs : s*x = 1 := by unfold s; rw [Real.rpow_neg ht.le]; exact inv_mul_cancel₀ hx.ne'
  have hsp : 0 < s := Real.rpow_pos_of_pos ht _
  have h3 : x^3 = t := by
    unfold x
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have h5 : x^5 = t^(5/3:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hx' : x ≤ 1/2 := by
    apply (pow_le_pow_iff_left₀ hx.le (by norm_num : (0:ℝ) ≤ 1/2) (by decide : 3 ≠ 0)).mp
    linarith only [h3,ht']
  have hk : 1 ≤ K := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    linarith only [hs,mul_le_mul_of_nonneg_left hx' hsp.le, hsp]
  have hK : (K:ℝ)*x ≤ 2 := by
    have h : (K:ℝ) ≤ 2*s := Nat.floor_le (by positivity)
    linarith only [hs,mul_le_mul_of_nonneg_right h hx.le]
  obtain ⟨hc,_,hC,_⟩ := profile_constants hl hu
  obtain ⟨hmin,hA⟩ := profile_min F hm he hl hu hx hs hd
  have hB := profile_sum_correlations hsp.le hd F h0 h1 hm r hr hU hn
  have h := profile_error hx hx' hs (by positivity) hK hc hC hA hB hmin
  rw [h3, h5] at h
  exact ⟨hk,h⟩

end
run_cmd do
  for result in #[``profile_constants, ``profile_tail, ``profile_min, ``profile_error,
      ``profile_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
