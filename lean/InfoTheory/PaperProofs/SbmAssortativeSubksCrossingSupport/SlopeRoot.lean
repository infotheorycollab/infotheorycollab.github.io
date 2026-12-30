import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapePeak
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.PeakGap

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

theorem slope_exists (hq : 3 ≤ q) (hc : 0 ≤ c) :
    ∃ k : ℝ, gamma q < k ∧ k < 2 ∧ 2*peakR q c k = 1 := by
  have hg := gamma_bounds hq
  have hg0 := zero_lt_one.trans hg.1
  have hlo : peakR q c (gamma q) < 1/2 := by
    rcases hc.eq_or_lt with he|h
    · rw [← he]; exact peak_gamma_lt hq
    exact (peak_hybrid_lt hq h hg0).trans (peak_gamma_lt hq)
  have hi := peak_two hq hc
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc hg.2.le
    ((peak_cont hq hc).mono (fun _ hz => hg0.trans_le hz.1))
    (show (1:ℝ)/2 ∈ Icc (peakR q c (gamma q)) (peakR q c 2) from ⟨hlo.le,hi.le⟩)
  refine ⟨k,lt_of_le_of_ne hk.1 ?_,lt_of_le_of_ne hk.2 ?_,by linarith⟩
  · intro e;rw [← e] at he;linarith
  · intro e;rw [e] at he;linarith

def pathSlope (q : ℕ) (c : ℝ) :=
  sSup {k : ℝ | 0 < k ∧ 2*peakR q c k = 1}

theorem slope_unique (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) (he : 2*peakR q c k = 1) :
    k = pathSlope q c := by
  have h : {z : ℝ | 0 < z ∧ 2*peakR q c z = 1} = {k} := by
    ext z
    exact ⟨fun hz => (peak_strict hq hc).injOn hz.1 hk (by linarith [hz.2]),
      fun hz => by rw [mem_singleton_iff.mp hz]; exact ⟨hk,he⟩⟩
  rw [pathSlope,h,csSup_singleton]

theorem slope_spec (hq : 3 ≤ q) (hc : 0 ≤ c) :
    gamma q < pathSlope q c ∧ pathSlope q c < 2 ∧ 2*peakR q c (pathSlope q c) = 1 := by
  obtain ⟨y,hy,hu,he⟩ := slope_exists hq hc
  rw [← slope_unique hq hc ((zero_lt_one.trans (gamma_bounds hq).1).trans hy) he]
  exact ⟨hy,hu,he⟩

theorem slope_chain (hq : 3 ≤ q) (hc : 0 < c) :
    gamma q < pathSlope q 0 ∧ pathSlope q 0 < pathSlope q c ∧ pathSlope q c < 2 := by
  have ha := slope_spec hq le_rfl
  have hb := slope_spec hq hc.le
  have hg := zero_lt_one.trans (gamma_bounds hq).1
  refine ⟨ha.1,lt_of_not_ge (fun h => ?_),hb.2.1⟩
  have H := (peak_strict hq hc.le).monotoneOn (hg.trans hb.1) (hg.trans ha.1) h
  linarith [peak_hybrid_lt hq hc (hg.trans ha.1),ha.2.2,hb.2.2]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
