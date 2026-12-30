import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Quantile
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LowerScaled

/-! Matching bounds for the inverse-depth asymptotic. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology

variable {p b ε z : ℝ}

lemma origin {g : ℝ → ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hg : ContinuousOn g (Icc 0 (c p))) :
    Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
  have hc := (c_maps hp).1
  refine (hg 0 (left_mem_Icc.mpr hc.le)).tendsto.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.mem_of_superset
    (Ioo_mem_nhdsGT hc) Ioo_subset_Icc_self))

lemma depth_lower (hp : p ∈ Ioo (0:ℝ) (1/2)) (hz : z < depthLoss p) :
    ∀ᶠ n : ℕ in atTop, z < n*(BZ p-depth p n) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := origin hp (mass_cont hp)
  have hh := ((((ht.const_sub (mass p (c p))).sub (hx.mul (hx.const_sub (c p)))).const_mul
    (mass p (c p))).sub_const (depthLoss p))
  rw [mass_zero,sub_zero,zero_mul,sub_zero,
    show mass p (c p)*mass p (c p)-depthLoss p = depthLoss p by unfold depthLoss;ring] at hh
  obtain ⟨b,hb,he⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (c_maps hp).1)).and
    (hh.eventually (lt_mem_nhds hz))).exists
  exact lower_limit hp (Ioo_subset_Ioc_self hb) hb.1 he

lemma depth_upper_fixed (hp : p ∈ Ioo (0:ℝ) (1/2)) (he : 0 < ε)
    (hz : (reg p ε (c p))^2/2 < z) :
    ∀ᶠ n : ℕ in atTop, n*(BZ p-depth p n) < z := by
  have ht := origin hp (f_cont hp)
  have hh := (((ht.const_sub (f p 0)).const_mul (reg p ε (c p)/ε)).const_add
    ((reg p ε (c p))^2/2))
  rw [sub_self,mul_zero,add_zero] at hh
  obtain ⟨b,hb,hu⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (c_maps hp).1)).and
    (hh.eventually (gt_mem_nhds hz))).exists
  have hs : Tendsto (fun n : ℕ => reg p ε (c p)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually (upper_eventually hp hb.1 he),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 0)] with n h hn
  exact (upper_scaled hp (Ioo_subset_Ioc_self hb) he hn h).trans_lt hu

lemma depth_upper (hp : p ∈ Ioo (0:ℝ) (1/2)) (hz : depthLoss p < z) :
    ∀ᶠ n : ℕ in atTop, n*(BZ p-depth p n) < z := by
  have hc : ContinuousAt (fun ε => (reg p ε (c p))^2/2) 0 := by unfold reg;fun_prop
  have hn := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have he : (reg p 0 (c p))^2/2 = depthLoss p := by simp [reg,depthLoss]
  rw [he] at hn
  obtain ⟨ε,hε,hu⟩ := ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hn.eventually (gt_mem_nhds hz))).exists
  exact depth_upper_fixed hp hε hu

theorem depth_asymptotic (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun n : ℕ => n*(BZ p-depth p n)) atTop (𝓝 (depthLoss p)) :=
  tendsto_order.mpr ⟨fun _ => depth_lower hp,fun _ => depth_upper hp⟩

open Lean in
run_cmd do
  for n in #[``origin, ``depth_lower, ``depth_upper_fixed, ``depth_upper, ``depth_asymptotic] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
