import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Score
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.RampBound
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Locate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology
variable {p t f K : ℝ} {n k : ℕ}

def locErr (p t : ℝ) (n : ℕ) (x : ℝ) :=
  min 1 ((3/2-p)/p*(x/(t*n)))

theorem shot_le (hp : 0 < p) (hu : p < 1) (ht : OneShot n p f K) : f ≤ 1 := by
  obtain ⟨c,v,_,hc,_,rfl⟩ := ht
  exact expect_le_one hc ⟨hp.le,hu.le⟩

theorem finite_converse (hp : 0 < p) (hu : p < 1/2) (ht : 0 < t)
    (hf : 0 < f) (hK : 0 < K) (hn : 0 < n) (hk : 0 < k)
    (hs : OneShot n p f (1/K)) :
    log f + log K ≤ n*log 2*(V p + locErr p t n (-log f - log (p*(1-p))/k)) +
      2*t*n*log 2 + (4*log 2 + log 9 - log (p*(1-p)))/k := by
  let m := ⌈t*n*k⌉₊
  have hm : t*n*k ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) < t*n*k+1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨F,q,hq,hv,he,hw,hmax,hl,hr⟩ := local_witness hp hu hf hs k m
  have h₀ := localized_score hp (by linarith) hq hv hf hK hk hn he hw hmax hl
  have h₁ := ramp_distance hp hu hq ht hf (shot_le hp (by linarith) hs) hn hk hm
    (hl.trans hr)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (k:ℝ)*n*log 2 by positivity)
  have h₃ := mul_lt_mul_of_pos_right hm' (Real.log_pos (by norm_num : (1:ℝ)<2))
  unfold locErr
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [h₀,h₂,h₃]

theorem log_converse (hp : 0 < p) (hu : p < 1/2) (ht : 0 < t)
    (hf : 0 < f) (hK : 0 < K) (hn : 0 < n) (hs : OneShot n p f (1/K)) :
    log f + log K ≤ n*log 2*(V p + locErr p t n (-log f)) + 2*t*n*log 2 := by
  have hc : Continuous (locErr p t n) := by unfold locErr;fun_prop
  have h₀ := tendsto_const_div_atTop_nhds_zero_nat (log (p*(1-p)))
  have h₁ := tendsto_const_div_atTop_nhds_zero_nat (4*log 2 + log 9 - log (p*(1-p)))
  have h₂ := hc.continuousAt.tendsto.comp (h₀.const_sub (-log f))
  have h := (((h₂.const_add (V p)).const_mul (n*log 2)).add_const (2*t*n*log 2)).add h₁
  simp only [sub_zero,add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact finite_converse hp hu ht hf hK hn hk hs

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.shot_le, ``PPT.finite_converse, ``PPT.log_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
