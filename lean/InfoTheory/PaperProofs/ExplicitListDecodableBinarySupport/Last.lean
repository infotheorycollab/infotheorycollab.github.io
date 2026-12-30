import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Slices

/-! Every fixed positive multiple of the squared offset fits into the last
level for sufficiently small offsets. No singular integral estimate is needed. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory Filter Topology

variable {p K : ℝ}

lemma slice_margin (hp : p ∈ Ioo (0:ℝ) (1/2)) (K : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 <
      (u (c p-1/2*δ)-p)/δ-u (c p+√δ)*(K*√δ)-(u (c p-1/2*δ)-u (c p+√δ))*(2*K) := by
  have ht := (right_u hp (1/2)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have hu := offset hp
  have hs := (show ContinuousAt Real.sqrt 0 by fun_prop).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have h := ((ratio_limit hp (1/2)).sub (hu.mul (hs.const_mul K))).sub
    ((ht.sub hu).mul_const (2*K))
  simp only [sqrt_zero,mul_zero,sub_zero,u_c (Ioo_subset_Icc_self hp),sub_self,zero_mul] at h
  exact h.eventually (lt_mem_nhds (mul_pos (by norm_num) (kappa_pos hp)))

lemma rectangle_identity {δ x y : ℝ} (hδ : 0 < δ) :
    y*(1-K*δ^2/√δ)+(x-y)*(1-K*δ^2/(1/2*δ)) =
      p+δ*((x-p)/δ-y*(K*√δ)-(x-y)*(2*K)) := by
  have hv : δ^2/√δ = δ*√δ := by
    rw [div_eq_iff (sqrt_pos.mpr hδ).ne',mul_assoc,mul_self_sqrt hδ.le,pow_two]
  rw [mul_div_assoc K _ (√δ),hv]
  field_simp
  ring

lemma last_level (hp : p ∈ Ioo (0:ℝ) (1/2)) (hK : 0 < K) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), K*δ^2 ≤ star p (c p-δ) 1 := by
  have hc := c_maps hp
  have hu : Tendsto (fun δ => c p+√δ) (𝓝[>] 0) (𝓝 (c p)) := by
    simpa using (show ContinuousAt (fun δ => c p+√δ) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have hv : Tendsto (fun δ : ℝ => K*δ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun δ : ℝ => K*δ^2) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [Ioo_mem_nhdsGT hc.1,hu.eventually (Ioo_mem_nhds hc.1 hc.2),
    hv.eventually (gt_mem_nhds (sub_pos.mpr hc.2)),slice_margin hp K] with δ hd hy hh hm
  have hr := mul_pos hK (sq_pos_of_pos hd.1)
  have hw := sqrt_pos.mpr hd.1
  have hx : c p-1/2*δ ∈ Icc (0:ℝ) 1 := ⟨by linarith [hd.2,hc.1],by linarith [hd.1,hc.2]⟩
  have hi := two_rectangles (b:=c p-δ) hr hx (Ioo_subset_Icc_self hy)
    (by linarith [hd.1]) (show 0 < 1/2*δ by linarith [hd.1]) (by linarith) hw (by linarith [hd.1])
  rw [rectangle_identity (p:=p) hd.1] at hi
  exact le_star ⟨hr,by linarith [hd.1]⟩ ((lt_add_of_pos_right p (mul_pos hd.1 hm)).trans_le hi)

theorem last_superquadratic (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun δ => star p (c p-δ) 1/δ^2) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [self_mem_nhdsWithin,last_level hp (show 0 < max 1 K from
    zero_lt_one.trans_le (le_max_left _ _))] with δ hd h
  exact (le_max_right _ _).trans ((le_div_iff₀ (sq_pos_of_pos hd)).mpr h)

open Lean in
run_cmd do
  for n in #[``slice_margin, ``rectangle_identity, ``last_level, ``last_superquadratic] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
