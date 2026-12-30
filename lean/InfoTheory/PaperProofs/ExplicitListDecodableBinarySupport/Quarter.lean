import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.RadiusHigh

/-! High-noise asymptotics for a single outer level. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology

def root (ε : ℝ) := √(2*log 2*RP (1/2-ε))

lemma noise_mem {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) :
    1/2-ε ∈ Ioo (0:ℝ) (1/2) := ⟨sub_pos.mpr hε.2,sub_lt_self _ hε.1⟩

lemma root_sq {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) :
    root ε ^ 2 = 2*log 2*RP (1/2-ε) :=
  sq_sqrt (mul_nonneg (by linarith [ln2]) (RP_mem (noise_mem hε)).1.le)

lemma root_lower {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) : ε < root ε := by
  have hp := noise_mem hε
  have hh := P_lower (RP_mem hp)
  unfold root
  linarith only [hh.1,hh.2,(RP_spec hp).2]

theorem RP_lower {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) :
    ε^2/(2*log 2) ≤ RP (1/2-ε) := by
  rw [div_le_iff₀ (by linarith [ln2] : 0 < 2*log 2)]
  nlinarith only [root_sq hε,pow_le_pow_left₀ hε.1.le (root_lower hε).le 2]

theorem c_noise :
    Tendsto (fun ε : ℝ => c (1/2-ε) / ε^2) (𝓝[>] 0) (𝓝 (2/log 2)) := by
  have hh : ContinuousAt (fun x : ℝ => 2/(log 2*(1-4*x^2))) 0 :=
    by
      have hn : ContinuousAt (fun x : ℝ => log 2*(1-4*x^2)) 0 := by fun_prop
      have hz : log 2 * (1-4*(0:ℝ)^2) ≠ 0 := by norm_num [ln2.ne']
      exact (show ContinuousAt (fun _ : ℝ => (2:ℝ)) 0 from continuousAt_const).div hn hz
  have hg : Tendsto (fun x : ℝ => 2/(log 2*(1-4*x^2))) (𝓝[>] 0) (𝓝 (2/log 2)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,mul_one] using hh.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
    rw [le_div_iff₀ (sq_pos_of_pos hε.1),div_mul_eq_mul_div]
    exact (near_half (Ioo_subset_Ico_self hε)).2.1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
    rw [div_le_iff₀ (sq_pos_of_pos hε.1),div_mul_eq_mul_div]
    exact (near_half (Ioo_subset_Ico_self hε)).2.2

lemma RP_zero : Tendsto (fun ε : ℝ => RP (1/2-ε)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun x : ℝ => c (1/2-x)) 0 :=
    c_cont.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have ht : Tendsto (fun x : ℝ => c (1/2-x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero,c_half] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
    exact (RP_mem (noise_mem hε)).1.le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
    exact (RP_spec (noise_mem hε)).1.2.le

lemma root_limit : Tendsto (fun ε : ℝ => root ε/ε) (𝓝[>] 0) (𝓝 1) := by
  have hz : Tendsto root (𝓝[>] 0) (𝓝 0) := by
    unfold root
    simpa only [mul_zero,sqrt_zero] using (RP_zero.const_mul (2*log 2)).sqrt
  have hg : Tendsto (fun x => 1/(1-root x)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero,div_one] using! tendsto_const_nhds.div (tendsto_const_nhds.sub hz)
      (by norm_num : (1:ℝ)-0 ≠ 0) (a:=(1:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
    exact (one_le_div hε.1).mpr (root_lower hε).le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2),
      hz.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with ε hε h
    have hr := hε.1.trans (root_lower hε)
    have hi : root ε/2 ∈ Ioc (0:ℝ) (1/2) := ⟨half_pos hr,by linarith⟩
    have hp := noise_mem hε
    have hs := (P_sandwich (RP_mem hp) hi (by linarith [root_sq hε])).2
    rw [(RP_spec hp).2] at hs
    rw [div_le_div_iff₀ hε.1 (sub_pos.mpr h)]
    linarith only [hs]

theorem RP_noise :
    Tendsto (fun ε : ℝ => RP (1/2-ε) / ε^2) (𝓝[>] 0) (𝓝 (1/(2*log 2))) := by
  have ht := (root_limit.pow 2).div_const (2*log 2)
  rw [one_pow] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
  rw [div_pow,root_sq hε]
  field_simp [hε.1.ne',ln2.ne']

theorem RP_quarter :
    Tendsto (fun ε : ℝ => RP (1/2-ε) / c (1/2-ε)) (𝓝[>] 0) (𝓝 (1/4)) := by
  have ht := RP_noise.div c_noise (by positivity : 2/log 2 ≠ 0)
  rw [show (1/(2*log 2))/(2/log 2) = 1/4 by field_simp [ln2.ne'];ring] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
  simp only [Pi.div_apply]
  field_simp [hε.1.ne', (c_maps (noise_mem hε)).1.ne']

open Lean in
run_cmd do
  for n in #[``root, ``noise_mem, ``root_sq, ``root_lower, ``RP_lower,
      ``c_noise, ``RP_zero, ``root_limit, ``RP_noise, ``RP_quarter] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
