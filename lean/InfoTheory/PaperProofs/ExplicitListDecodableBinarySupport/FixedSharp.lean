import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedSpectrum

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m a : ℕ} {x p r : ℝ}

lemma best_slope (hr : 0 ≤ r) (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ∃ x ∈ Ioc (0:ℝ) (1/2), threshold x ≤ r ∧ tangent p x = envelope r p := by
  rw [envelope]
  split
  next h =>
    refine ⟨corner r,⟨hp.1.trans h,corner_half hr⟩,(threshold_corner r).le,?_⟩
    rw [tangent,threshold_corner]
  next h =>
    have he := Ioo_subset_Ioc_self hp
    exact ⟨p,he,(corner_le_iff he).mp (le_of_not_gt h),tangent_self p⟩

lemma log_base_term (m : ℕ) (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    log (((1+tilt (odds x))/2)^m) = -(m:ℝ) * threshold x * log 2 := by
  have h := log_logistic (odds x)
  rw [logistic_odds hx] at h
  have ht := tilt_pos (odds x)
  rw [log_pow,log_div (by positivity) (by norm_num),threshold,h]
  have := ln2
  field_simp
  ring

lemma base_dominates (hm : 0 < m) (hx : x ∈ Ioc (0:ℝ) (1/2))
    (hr : threshold x ≤ (a:ℝ)/m) :
    ((2^a:ℝ)⁻¹) ≤ ((1+tilt (odds x))/2)^m := by
  have ht := tilt_pos (odds x)
  rw [← log_le_log_iff (by positivity) (by positivity),log_base_term _ hx,log_inv,log_pow]
  have h := (le_div_iff₀ (show 0 < (m:ℝ) by positivity)).mp hr
  linarith [mul_le_mul_of_nonneg_right h ln2.le]

lemma log_transfer {A : BitSubspace m} (hm : 0 < m) (hx : x ∈ Ioc (0:ℝ) (1/2))
    (hA : partition A (odds x) ≤ (m+2:ℝ)*((1+tilt (odds x))/2)^m) (p : ℝ) :
    tangent p x - log (m+2:ℝ)/(m*log 2) ≤ objective A p (odds x) := by
  have h := log_le_log (partition_pos A _) hA
  have ht := tilt_pos (odds x)
  rw [log_mul (by positivity) (by positivity),log_base_term _ hx] at h
  rw [tangent,objective]
  have hl := ln2
  have hm' : 0 < (m:ℝ) := by positivity
  field_simp
  linarith

/-- The same dimension-a subspace works at all radii. -/
theorem envelope_lower (ha : 0 < a) (ham : a ≤ m) :
    ∃ A : BitSubspace m, rank A = a ∧ ∀ p ∈ Ioo (0:ℝ) (1/2),
      envelope (a / (m:ℝ)) p - log (m+2:ℝ)/(m*log 2) ≤ capacity A p := by
  have hm := lt_of_lt_of_le ha ham
  obtain ⟨A,hr,hg⟩ := good_partition ham
  refine ⟨A,hr,fun p hp => ?_⟩
  obtain ⟨x,hx,hc,he⟩ := best_slope (by positivity : 0 ≤ (a:ℝ)/m) hp
  have h := hg (odds x)
  rw [max_eq_right (base_dominates hm hx hc)] at h
  rw [← he]
  exact (log_transfer hm hx h p).trans (obj_le A hp.1.le (odds_nonneg hx))

open Lean in
run_cmd do
  for n in #[``best_slope, ``log_base_term, ``base_dominates, ``log_transfer, ``envelope_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
