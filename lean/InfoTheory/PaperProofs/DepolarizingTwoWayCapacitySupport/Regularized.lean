import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FiniteConverse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology
variable {p t f K R : ℝ} {n : ℕ}

def rate (n : ℕ) (K : ℝ) := log K/(n*log 2)
def decayRate (n : ℕ) (f : ℝ) := -rate n f
def deviation (p t a : ℝ) := min 1 ((3/2-p)/p*(a*log 2/t))

theorem decayRate_nonneg (hp : 0 < p) (hu : p < 1)
    (hf : 0 < f) (hs : OneShot n p f K) : 0 ≤ decayRate n f :=
  neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hf.le (shot_le hp hu hs)) (by positivity))

theorem rate_bound (hp : 0 < p) (hu : p < 1/2) (ht : 0 < t)
    (hf : 0 < f) (hK : 0 < K) (hn : 0 < n) (hs : OneShot n p f (1/K)) :
    rate n K ≤ V p + decayRate n f + 2*t + deviation p t (decayRate n f) := by
  have h := log_converse hp hu ht hf hK hn hs
  have he : locErr p t n (-log f) = deviation p t (decayRate n f) := by
    unfold locErr deviation decayRate rate
    rw [show -log f/(t*n) = -(log f/(n*log 2))*log 2/t by
      field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]]
  rw [he] at h
  have h₂ : 0 < (n:ℝ)*log 2 := by positivity
  have hx : decayRate n f*(n*log 2) = -log f := by
    unfold decayRate rate
    rw [neg_mul,div_mul_cancel₀ _ h₂.ne']
  unfold rate
  rw [div_le_iff₀ h₂]
  linarith only [h,hx]

theorem target_rate (hn : 0 < n) (R : ℝ) : R ≤ rate n (target n R) := by
  have h := Real.log_le_log (by positivity : 0 < ((2:ℝ)^R)^n)
    (show ((2:ℝ)^R)^n ≤ target n R from Nat.le_ceil _)
  rw [Real.log_pow,Real.log_rpow (by norm_num)] at h
  unfold rate
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem achieved_variational (hp : 0 < p) (hu : p < 1/2) (hR : Achievable p R) :
    R ≤ V p := by
  obtain ⟨_,u,hu',hw⟩ := hR
  have hl : Tendsto (fun n => decayRate n (u n)) atTop (𝓝 0) := by
    have hh := ((hu'.log one_ne_zero).mul tendsto_one_div_atTop_nhds_zero_nat).div_const (log 2)
    simpa only [decayRate,rate,log_one,zero_mul,zero_div,neg_zero,← mul_div_assoc,mul_one,
      div_div] using hh.neg
  by_contra! h
  let t := (R-V p)/4
  have ht : 0 < t := by unfold t;linarith
  have hd : Continuous (deviation p t) := by unfold deviation;fun_prop
  have he := hd.continuousAt.tendsto.comp hl
  have h₀ := (((hl.const_add (V p)).add_const (2*t)).add he)
  have hz : deviation p t 0 = 0 := by simp [deviation]
  rw [hz,add_zero,add_zero] at h₀
  have h₁ : R ≤ V p + 2*t := by
    apply ge_of_tendsto h₀
    filter_upwards [hu'.eventually (Ioi_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hn'
    exact (target_rate hn' R).trans (rate_bound hp hu ht hn (target_pos n R) hn' (hw n))
  unfold t at h₁
  linarith

/-- Corollary 1 in twirled sector coordinates. -/
theorem regularized (hp : 0 < p) (hu : p < 1) : D p = V p := by
  refine le_antisymm ?_ (V_le hp hu)
  rcases lt_or_ge p (1/2) with hh|hh
  · exact csSup_le ⟨0,zero_rate p⟩ (fun _ h => achieved_variational hp hh h)
  rw [separable hh hu.le]
  exact le_csSup (show BddAbove (scores p) from ⟨_,scores_upper hp hu⟩) (zero_score hp hu)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.decayRate_nonneg, ``PPT.rate_bound, ``PPT.target_rate, ``PPT.achieved_variational, ``PPT.regularized] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
