import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedSlope

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m : ℕ} {p r θ : ℝ}

lemma obj_dual (A : BitSubspace m) (hm : 0 < m) (p : ℝ) (ht : 0 ≤ θ) :
    objective A p θ = tangent p (logistic θ) -
      log (binWeightEnum (bitDual A) (cssT (tilt θ))) / (m * log 2) := by
  have he := lt_of_lt_of_le zero_lt_one
    (binWeightEnum_ge_one (bitDual A) (dual_tilt (tilt_pos θ) (tilt_le ht)))
  have hs := tilt_pos θ
  have hm' : 0 < (m:ℝ) := by positivity
  rw [objective,dual_formula,log_mul (by positivity) he.ne',log_pow,
    log_div (by linarith) (by norm_num),tangent,threshold,log_logistic,odds_logistic]
  have hl := ln2
  field_simp
  ring

lemma obj_tangent (A : BitSubspace m) (hm : 0 < m) (p : ℝ) (ht : 0 ≤ θ) :
    objective A p θ ≤ tangent p (logistic θ) := by
  rw [obj_dual A hm p ht]
  exact sub_le_self _ (div_nonneg (log_nonneg
    (binWeightEnum_ge_one _ (dual_tilt (tilt_pos θ) (tilt_le ht))))
    (mul_nonneg (Nat.cast_nonneg _) ln2.le))

lemma obj_zero (A : BitSubspace m) (p θ : ℝ) :
    objective A p θ ≤ rank A / (m:ℝ) - p*θ/log 2 := by
  have he := div_nonneg (div_nonneg (log_nonneg (binWeightEnum_ge_one A (tilt_pos θ).le))
    (Nat.cast_nonneg m : 0 ≤ (m:ℝ))) ln2.le
  rw [objective,log_partition]
  have h : (rank A:ℝ) * log 2 / m / log 2 = rank A / (m:ℝ) := by
    rw [div_right_comm,mul_div_cancel_right₀ _ ln2.ne']
  simp only [sub_div,neg_mul,neg_div,mul_comm θ p]
  linarith

def corner (r : ℝ) := 1-exp ((r-1)*log 2)
def envelope (r p : ℝ) := if p < corner r then r-p*odds (corner r)/log 2 else c p

lemma threshold_corner (r : ℝ) : threshold (corner r) = r := by
  rw [threshold,corner,sub_sub_cancel,log_exp,mul_div_cancel_right₀ _ ln2.ne']
  ring

lemma corner_threshold (p : ℝ) (hp : p ∈ Ioc (0:ℝ) (1/2)) : corner (threshold p) = p := by
  rw [corner,threshold,add_sub_cancel_left,div_mul_cancel₀ _ ln2.ne',exp_log (one_sub_pos hp)]
  ring

lemma corner_le_iff (hp : p ∈ Ioc (0:ℝ) (1/2)) : corner r ≤ p ↔ threshold p ≤ r := by
  rw [corner,sub_le_comm,← log_le_iff_le_exp (one_sub_pos hp),threshold]
  rw [add_comm (1:ℝ),← le_sub_iff_add_le,div_le_iff₀ ln2]

lemma corner_half (hr : 0 ≤ r) : corner r ≤ 1/2 := by
  rw [corner_le_iff (by constructor <;> norm_num)]
  have e : threshold (1/2) = 0 := by
    rw [threshold,show (1:ℝ)-1/2=2⁻¹ by norm_num,log_inv,neg_div,div_self ln2.ne']
    norm_num
  rwa [e]

lemma below_envelope (hp : p ∈ Ioo (0:ℝ) (1/2)) (hr : 0 ≤ r) (hlt : p < corner r) :
    envelope r p < c p := by
  have hx : corner r ∈ Ioc (0:ℝ) (1/2) := ⟨hp.1.trans hlt,corner_half hr⟩
  rw [envelope,ite_eq_left hlt]
  simpa only [tangent,threshold_corner] using
    tangent_strict (Ioo_subset_Ioc_self hp) hx hlt.ne'

theorem envelope_upper (A : BitSubspace m) (hm : 0 < m) (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    capacity A p ≤ envelope (rank A / (m:ℝ)) p := by
  let r : ℝ := rank A / (m:ℝ)
  change capacity A p ≤ envelope r p
  apply cap_le
  intro t ht
  rw [envelope]
  split
  next h =>
    have hx : corner r ∈ Ioc (0:ℝ) (1/2) :=
      ⟨hp.1.trans h,corner_half (by unfold r; positivity)⟩
    rcases le_total t (odds (corner r)) with heu|hel
    · have he := tangent_early h.le hx ht heu
      conv_rhs at he => rw [tangent,threshold_corner]
      exact (obj_tangent A hm p ht).trans he
    · exact (obj_zero A p t).trans (sub_le_sub_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hel hp.1.le) ln2.le) _)
  next =>
    exact (obj_tangent A hm p ht).trans
      (tangent_le (Ioo_subset_Ioc_self hp) (logistic_mem ht))

open Lean in
run_cmd do
  for n in #[``obj_dual, ``obj_tangent, ``obj_zero, ``threshold_corner, ``corner_threshold, ``corner_le_iff, ``corner_half, ``below_envelope, ``envelope_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
