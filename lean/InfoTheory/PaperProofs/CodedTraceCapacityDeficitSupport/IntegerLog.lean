import InfoTheory.Known.Channels
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Exact scaled logarithm enclosures for the dual-radius table. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open Finset

def logScale : ℕ := 2 ^ 48

def logTerm (a b i : ℕ) : ℕ :=
  (2 * logScale * (a - b) ^ (2*i+1)) / ((2*i+1) * (a+b) ^ (2*i+1))

def logFloorSum (a b : ℕ) : ℕ := ∑ i ∈ range 16, logTerm a b i

private theorem cast_floor_bounds (u v : ℕ) (hv : 0 < v) :
    ((u / v : ℕ) : ℝ) ≤ (u:ℝ) / v ∧ (u:ℝ) / v ≤ ((u / v : ℕ) : ℝ) + 1 := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hv), div_le_iff₀ (Nat.cast_pos.mpr hv)]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self u v, by
    exact_mod_cast (Nat.lt_mul_div_succ u hv).le.trans_eq (Nat.mul_comm _ _)⟩

private theorem term_bound {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (i : ℕ) :
    let t := ((a:ℝ)-b)/(a+b)
    let r := (2 * (logScale:ℝ)) * (t ^ (2*i+1) / (2*(i:ℝ)+1))
    (logTerm a b i : ℝ) ≤ r ∧ r ≤ (logTerm a b i : ℝ) + 1 := by
  dsimp only [logTerm]
  have h := cast_floor_bounds (2 * logScale * (a-b)^(2*i+1)) ((2*i+1)*(a+b)^(2*i+1))
    (by positivity)
  rw [show (2 * (logScale:ℝ)) * ((((a:ℝ)-b)/(a+b)) ^ (2*i+1) / (2*(i:ℝ)+1)) =
      ((2 * logScale * (a-b)^(2*i+1) : ℕ):ℝ) / (((2*i+1)*(a+b)^(2*i+1) : ℕ):ℝ) by
        rw [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hab]
        push_cast
        rw [div_div, ← mul_div_assoc, mul_comm ((_ + _) ^ _)]]
  exact h

theorem logFloorSum_bounds {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 2*b) :
    (logFloorSum a b : ℝ) ≤ logScale * Real.log ((a:ℝ)/b) ∧
      logScale * Real.log ((a:ℝ)/b) ≤ (logFloorSum a b : ℝ) + 17 := by
  let t := ((a:ℝ)-b)/(a+b)
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have ha' : (a:ℝ) ≤ 2*b := by exact_mod_cast ha
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (by positivity)
  have ht' : t ≤ 1/3 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < (a:ℝ)+b)]
    linarith
  have ht1 : t < 1 := by linarith
  have hrat : (1+t)/(1-t) = (a:ℝ)/b := by
    rw [div_eq_div_iff (by linarith) hb'.ne']
    unfold t
    field_simp
    ring
  let F (i : ℕ) := t ^ (2*i+1) / (2*(i:ℝ)+1)
  have hlo : (logFloorSum a b : ℝ) ≤ 2 * logScale * ∑ i ∈ range 16, F i := by
    rw [logFloorSum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (term_bound hb hab i).1
  have hup : 2 * (logScale:ℝ) * ∑ i ∈ range 16, F i ≤ (logFloorSum a b : ℝ) + 16 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (s := range 16) fun i _ => (term_bound hb hab i).2).trans_eq ?_
    simp [Finset.sum_add_distrib, logFloorSum]
  have hA := Real.sum_range_le_log_div ht ht1 16
  have hB := Real.log_div_le_sum_range_add ht ht1 16
  rw [hrat] at hA hB
  have htend : (2 * (logScale:ℝ)) * (t ^ (2*16+1) / (1-t^2)) ≤ 1 := by
    have h2 := pow_le_pow_left₀ ht ht' 2
    have h33 := pow_le_pow_left₀ ht ht' (2*16+1)
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1 - t^2)]
    norm_num [logScale] at h33 ⊢
    linarith only [h2, h33]
  have hL : 0 ≤ 2*(logScale:ℝ) := by positivity
  unfold F at hlo hup
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_left hA hL]
  · linarith only [hup, htend, mul_le_mul_of_nonneg_left hB hL]

/-- Exact integer test for the upper endpoint of a rational power. -/
theorem power_upper_sound {a b u v z : ℕ} (hb : 0 < b) (hv : 0 < v)
    (h : a ^ u * logScale ^ v ≤ z ^ v * b ^ u) :
    ((a:ℝ)/b) ^ ((u:ℝ)/v) ≤ (z:ℝ)/logScale := by
  have hs : 0 < logScale := by decide
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hv').mp
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hv'.ne',
    Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- Soundness of the integer upper endpoint for the normalized logarithm. -/
theorem log2_normalized_upper {a b z : ℕ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 2*b)
    (h : (logFloorSum a b + 17) * logScale ≤ z * logFloorSum 2 1) :
    (logScale:ℝ) * log2 ((a:ℝ)/b) ≤ z := by
  have hl := (logFloorSum_bounds (a := 2) (b := 1) (by decide) (by decide) (by decide)).1
  rw [Nat.cast_ofNat, Nat.cast_one, div_one] at hl
  have hs : (0:ℝ) < logScale := by norm_num [logScale]
  have hm := (logFloorSum_bounds hb hab ha).2
  have hz : ((logFloorSum a b:ℝ) + 17) * logScale ≤ (z:ℝ) * logFloorSum 2 1 := by exact_mod_cast h
  unfold log2
  rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  apply le_of_mul_le_mul_right _ hs
  refine (mul_le_mul_of_nonneg_right hm hs.le).trans (hz.trans ?_)
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg z)).trans_eq (by ring)

/-- Both signs of the binary exponent are allowed. The witness supplies shifts making
the ratio lie in [1,2], and an integer upper endpoint for the normalized part. -/
theorem log2_upper_sound {a b l r z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlo : b * 2 ^ r ≤ a * 2 ^ l) (hhi : a * 2 ^ l ≤ 2 * (b * 2 ^ r))
    (hu : (logFloorSum (a * 2 ^ l) (b * 2 ^ r) + 17) * logScale ≤ z * logFloorSum 2 1) :
    (logScale:ℝ) * log2 ((a:ℝ)/b) ≤ (z:ℝ) + ((r:ℝ)-l)*logScale := by
  have H := log2_normalized_upper (by positivity : 0 < b * 2 ^ r) hlo hhi hu
  push_cast at H
  have he : log2 (((a:ℝ) * 2^l) / (b * 2^r)) = log2 ((a:ℝ)/b) + l - r := by
    unfold log2
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) (by positivity)]
    have hh := Real.log_pos (by norm_num : (1:ℝ) < 2)
    field_simp
    ring
  rw [he] at H
  linarith

/-- Upper endpoint test for one positive term in a weighted row sum. -/
def checkTerm (a b l r z w u v : ℕ) : Bool :=
  decide (0 < a ∧ 0 < b ∧ 0 < v ∧ b * 2^r ≤ a * 2^l ∧ a * 2^l ≤ 2 * (b * 2^r) ∧
    (logFloorSum (a * 2^l) (b * 2^r) + 17) * logScale ≤ z * logFloorSum 2 1 ∧
    a ^ u * logScale ^ v ≤ w ^ v * b ^ u)

theorem checkTerm_sound {a b l r z w u v : ℕ} (h : checkTerm a b l r z w u v = true) :
    (logScale:ℝ) * log2 ((a:ℝ)/b) ≤ (z:ℝ) + ((r:ℝ)-l)*logScale ∧
    ((a:ℝ)/b) ^ ((u:ℝ)/v) ≤ (w:ℝ)/logScale := by
  obtain ⟨ha,hb,hv,hlo,hhi,hz,hw⟩ := of_decide_eq_true h
  exact ⟨log2_upper_sound ha hb hlo hhi hz, power_upper_sound hb hv hw⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``logFloorSum_bounds, ``log2_normalized_upper, ``power_upper_sound,
      ``log2_upper_sound, ``checkTerm_sound] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
