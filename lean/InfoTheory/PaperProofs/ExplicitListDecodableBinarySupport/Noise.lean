import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Quarter
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BZHigh
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Barrier

/-! The single-level and multilevel high-noise laws in bits. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology

lemma BZ_noise_bounds {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) :
    4/(3*log 2)*ε^3 ≤ BZ (1/2-ε) ∧ BZ (1/2-ε) ≤ ε^3/(3*(1/2-ε)^2*log 2) := by
  have hs := BZ_sandwich (noise_mem hε)
  rw [show 1/2-(1/2-ε) = ε by ring] at hs
  rw [div_mul_eq_mul_div]
  exact hs

theorem BZ_noise :
    Tendsto (fun ε : ℝ => BZ (1/2-ε) / ε^3) (𝓝[>] 0) (𝓝 (4/(3*log 2))) := by
  have hc : ContinuousAt (fun ε : ℝ => 3*(1/2-ε)^2*log 2) 0 := by fun_prop
  have hn : 3*(1/2-(0:ℝ))^2*log 2 ≠ 0 := by norm_num [ln2.ne']
  have ht := (show ContinuousAt (fun _ : ℝ => (1:ℝ)) 0 from continuousAt_const).div hc hn
  have hu : Tendsto (fun ε : ℝ => 1/(3*(1/2-ε)^2*log 2)) (𝓝[>] 0) (𝓝 (4/(3*log 2))) := by
    convert ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)) using 2
    simp only [Pi.div_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
    exact (le_div_iff₀ (pow_pos hε.1 3)).mpr (BZ_noise_bounds hε).1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε hε
    rw [div_le_iff₀ (pow_pos hε.1 3),div_mul_eq_mul_div,one_mul]
    exact (BZ_noise_bounds hε).2

theorem BZ_numeric {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) (1/10)) :
    BZ (1/2-ε) ≤ 3.45*ε^3 := by
  have hm : ε ∈ Ioo (0:ℝ) (1/2) := ⟨hε.1,by linarith [hε.2]⟩
  have hh : 0.4 ≤ 1/2-ε := by linarith [hε.2]
  have hu : 0.16 ≤ (1/2-ε)^2 := by nlinarith
  have hl := mul_le_mul hu log_two_gt_d9.le (by norm_num) (sq_nonneg _)
  refine (BZ_noise_bounds hm).2.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 3*(1/2-ε)^2*log 2)]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show 1 ≤ 3.45*(3*(1/2-ε)^2*log 2) by linarith only [hl]) (pow_pos hε.1 3).le]

theorem upper_separation {p : ℝ} (hp : p ∈ Ico (0.40:ℝ) (1/2)) : BZ p < RP p := by
  let ε := 1/2-p
  have he : ε ∈ Ioc (0:ℝ) (1/10) := ⟨sub_pos.mpr hp.2,by dsimp [ε];linarith [hp.1]⟩
  have hm : ε ∈ Ioo (0:ℝ) (1/2) := ⟨he.1,by linarith [he.2]⟩
  have hs := RP_lower hm
  have hb := BZ_numeric he
  rw [show 1/2-ε = p by dsimp [ε];ring] at hs hb
  refine hb.trans_lt (lt_of_lt_of_le ?_ hs)
  rw [lt_div_iff₀ (by linarith [ln2] : 0 < 2*log 2)]
  have h : 3.45*ε*(2*log 2) < 1 := by
    nlinarith [mul_le_mul he.2 log_two_lt_d9.le ln2.le (by norm_num)]
  nlinarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos he.1)]

lemma M_error {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) :
    RP (1/2-ε) ≤ M (1/2-ε) ∧ M (1/2-ε) ≤ RP (1/2-ε) + 2*ε*c (1/2-ε) := by
  have hp := noise_mem hε
  have h := barrier hp
  exact ⟨h.1,by nlinarith only [h.2.1,mul_pos hε.1 (RP_mem hp).1]⟩

theorem M_quarter :
    Tendsto (fun ε : ℝ => M (1/2-ε) / c (1/2-ε)) (𝓝[>] 0) (𝓝 (1/4)) := by
  have hε : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := RP_quarter.add (hε.const_mul 2)
  rw [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' RP_quarter ht ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε h
    exact div_le_div_of_nonneg_right (M_error h).1 (c_maps (noise_mem h)).1.le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε h
    have hc := (c_maps (noise_mem h)).1
    rw [div_le_iff₀ hc,add_mul,div_mul_cancel₀ _ hc.ne']
    exact (M_error h).2

theorem M_noise :
    Tendsto (fun ε : ℝ => M (1/2-ε) / ε^2) (𝓝[>] 0) (𝓝 (1/(2*log 2))) := by
  have ht := M_quarter.mul c_noise
  rw [show 1/4 * (2/log 2) = 1/(2*log 2) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε h
  rw [← mul_div_assoc,div_mul_cancel₀ _ (c_maps (noise_mem h)).1.ne']

open Lean in
run_cmd do
  for n in #[``BZ_noise_bounds, ``BZ_noise, ``BZ_numeric, ``upper_separation, ``M_error,
      ``M_quarter, ``M_noise] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
