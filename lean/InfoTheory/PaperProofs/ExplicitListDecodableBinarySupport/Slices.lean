import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Partition

/-! Two rectangles in threshold space for the last level. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory Filter Topology

variable {R b x z s p : ℝ}

lemma rectangle (hR : 0 < R) (hx : x ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (hs' : s ≤ x-b) (hz : z ∈ Icc 0 (u x)) :
    (u x-z)*(1-R/s) ≤ ∫ t in z..u x, level b 1 R t := by
  have hu := u_mem hx
  refine le_trans ?_ (intervalIntegral.integral_mono_on hz.2 (intervalIntegrable_const (c:=1-R/s))
    (level_int hR b 1 _ _) ?_)
  · rw [intervalIntegral.integral_const,smul_eq_mul]
  intro t ht
  have hc := c_strict.antitoneOn ⟨hz.1.trans ht.1,ht.2.trans hu.2⟩ hu ht.2
  rw [c_u hx] at hc
  have hl : s ≤ max R (min (c t) 1-b) :=
    le_max_of_le_right (hs'.trans (sub_le_sub_right (le_min hc hx.2) b))
  exact sub_le_sub_left (div_le_div_of_nonneg_left hR.le hs hl) 1

lemma two_rectangles {y w : ℝ} (hR : 0 < R) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) (hs : 0 < s) (hs' : s ≤ x-b)
    (hw : 0 < w) (hw' : w ≤ y-b) :
    u y*(1-R/w)+(u x-u y)*(1-R/s) ≤ Q R b 1 := by
  have hu := u_mem hx
  have hy' := u_mem hy
  have hi := rectangle hR hy hw hw' (left_mem_Icc.mpr hy'.1)
  rw [sub_zero] at hi
  have hj := rectangle hR hx hs hs' (show u y ∈ Icc 0 (u x) from
    ⟨hy'.1,u_strict.antitoneOn hx hy hxy⟩)
  have ha := add_le_add hi hj
  rw [intervalIntegral.integral_add_adjacent_intervals (level_int hR b 1 _ _)
    (level_int hR b 1 _ _)] at ha
  exact ha.trans (intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
    (Eventually.of_forall fun _ => gain_nonneg hR _) (level_int hR b 1 _ _))

def kappa (p : ℝ) := (slope p)⁻¹

lemma kappa_pos (hp : p ∈ Ioo (0:ℝ) (1/2)) : 0 < kappa p := inv_pos.mpr (slope_pos hp)

set_option maxHeartbeats 800000 in
lemma compose_right {F : ℝ → ℝ} {a d : ℝ} (hF : HasDerivAt F (-d) a) (v : ℝ) :
    HasDerivAt (fun δ => F (a-v*δ)) (v*d) 0 := by
  have h : HasDerivAt (fun δ => a-v*δ) (-v) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul v).const_sub a
  have hd := hF.scomp_of_eq 0 h (by simp)
  rw [smul_eq_mul,neg_mul_neg,Function.comp_def] at hd
  exact hd

lemma right_u (hp : p ∈ Ioo (0:ℝ) (1/2)) (v : ℝ) :
    HasDerivAt (fun δ => u (c p-v*δ)) (v*kappa p) 0 := by
  apply compose_right
  have h := u_der (c_maps hp)
  rw [u_c (Ioo_subset_Icc_self hp),inv_neg] at h
  exact h

lemma ratio_limit (hp : p ∈ Ioo (0:ℝ) (1/2)) (v : ℝ) :
    Tendsto (fun δ => (u (c p-v*δ)-p)/δ) (𝓝[>] 0) (𝓝 (v*kappa p)) := by
  have hd := (right_u hp v).tendsto_slope_zero_right
  simpa only [zero_add,mul_zero,sub_zero,u_c (Ioo_subset_Icc_self hp),
    smul_eq_mul,← div_eq_inv_mul] using hd

lemma offset (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun δ => u (c p+√δ)) (𝓝[>] 0) (𝓝 p) := by
  have hc := c_maps hp
  have ht : ContinuousAt (fun δ => u (c p+√δ)) 0 :=
    (u_cont.continuousAt (show Icc (0:ℝ) 1 ∈ 𝓝 (c p+√0) by
      rw [sqrt_zero,add_zero];exact Icc_mem_nhds hc.1 hc.2)).comp (f:=fun δ => c p+√δ)
        (by fun_prop)
  simpa only [sqrt_zero,add_zero,u_c (Ioo_subset_Icc_self hp)] using
    ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

open Lean in
run_cmd do
  for n in #[``rectangle, ``two_rectangles, ``kappa, ``kappa_pos, ``compose_right,
      ``right_u, ``ratio_limit, ``offset] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
