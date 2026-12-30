import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.CentralPeak
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SpectrumUpper

/-! Selecting a weight shell from the partition function and recovering
its central spectrum exponent. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set Finset
open scoped Topology BigOperators Classical
open CssStabilizerGvBarriers

theorem partition_eq_weight_sum {n : ℕ} (C : BitSubspace n) (z : ℝ) :
    binWeightEnum C z = ∑ j ∈ range (n+1), (weightCount C j : ℝ) * z^j := by
  classical
  unfold binWeightEnum
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset C))
    (t := range (n+1)) (g := fun c : C => bitWeight c.val)
    (fun c _ => mem_range.2 (Nat.lt_succ_of_le (bitWeight_le c.val)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  trans ∑ _c ∈ (Finset.univ : Finset C).filter (fun c : C => bitWeight c.val = j), z^j
  · exact Finset.sum_congr rfl (fun c hc => by rw [(mem_filter.1 hc).2])
  · simp [weightCount,nsmul_eq_mul]

theorem exists_dominant_shell {n : ℕ} (C : BitSubspace n) {z : ℝ} (hz : 0 < z) :
    ∃ j ≤ n, 0 < weightCount C j ∧
      binWeightEnum C z ≤ ((n:ℝ)+1) * ((weightCount C j : ℝ) * z^j) := by
  let S := range (n+1)
  let W (j : ℕ) := (weightCount C j : ℝ) * z^j
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' hS W
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.1 hj)
  have h : binWeightEnum C z ≤ ((n:ℝ)+1) * W j := by
    rw [partition_eq_weight_sum]
    have hl (i : ℕ) (hi : i ∈ S) : W i ≤ W j := he ▸ Finset.le_sup' W hi
    simpa [W,S,nsmul_eq_mul] using Finset.sum_le_card_nsmul S W (W j) hl
  have hZ : 0 < binWeightEnum C z := zero_lt_one.trans_le (binWeightEnum_ge_one C hz.le)
  have hjpos : 0 < weightCount C j := by
    by_contra! hn
    have hzero : weightCount C j = 0 := by omega
    have hZ' := hZ.trans_le h
    simp [W,hzero] at hZ'
  exact ⟨j,hj',hjpos,h⟩

private theorem dominant_shell_log {n j : ℕ} (hn : 0 < n)
    (C : BitSubspace n) {z : ℝ} (hz : 0 < z) (hj : 0 < weightCount C j)
    (hM : binWeightEnum C z ≤ ((n:ℝ)+1) * ((weightCount C j : ℝ) * z^j)) :
    normalizedLogPartition C z - binaryLog ((n:ℝ)+1)/n ≤
      binaryLog (weightCount C j)/n + ((j:ℝ)/n) * binaryLog z := by
  have hZ : 0 < binWeightEnum C z := zero_lt_one.trans_le (binWeightEnum_ge_one C hz.le)
  have hc : 0 < (weightCount C j : ℝ) := by exact_mod_cast hj
  have hpow : 0 < z^j := pow_pos hz _
  have h := Real.log_le_log hZ hM
  rw [Real.log_mul (by positivity) (mul_pos hc hpow).ne',
    Real.log_mul hc.ne' hpow.ne', Real.log_pow] at h
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold normalizedLogPartition binaryLog
  repeat rw [div_div]
  rw [mul_comm ((j:ℝ)/n), div_mul_div_comm, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hlog.le hn'.le)

theorem normalized_log_length_succ_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun m => binaryLog ((N m:ℝ)+1) / N m) atTop (𝓝 0) := by
  have hC : Tendsto (fun m => (N m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have h :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_atTop_add_const_right _ 1 hC))
  have hm : Tendsto (fun m => ((N m:ℝ)+1) / N m) atTop (𝓝 1) := by
    have hh := ((tendsto_inv_atTop_zero.comp hC).const_add 1)
    simp only [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with m hm
    have hm' : (N m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    simp only [Function.comp_apply]
    field_simp [hm']
  have ha := ((h.mul hm).div_const (Real.log 2))
  simp only [zero_mul,zero_div] at ha
  refine ha.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 1] with m hm
  have hm' : (N m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  dsimp [Function.comp_def, id, binaryLog]
  field_simp [hm',show (N m:ℝ)+1 ≠ 0 by positivity,
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] <;> ring

theorem exists_central_weight_shell {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)}
    {R p : ℝ} (hR : R ∈ Set.Ioo 0 1) (hp : p ∈ Set.Ioo (contactWeight R) (1/2))
    (hN : Tendsto N atTop atTop)
    (hzlim : Tendsto (fun m => normalizedLogPartition (C m) (p/(1-p))) atTop
      (𝓝 (R-1+binaryLog (1+p/(1-p)))))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hupper : ∀ m j, j ≤ N m → (weightCount (C m) j : ℝ) ≤
      (2:ℝ)^((N m:ℝ) * (spectrumProfile R ((j:ℝ)/N m) + ε m))) :
    ∃ j : ℕ → ℕ, (∀ m, j m ≤ N m ∧ 0 < weightCount (C m) (j m)) ∧
      Tendsto (fun m => (j m:ℝ)/N m) atTop (𝓝 p) ∧
      Tendsto (fun m => binaryLog (weightCount (C m) (j m))/N m) atTop (𝓝 (spectrumProfile R p)) := by
  let z := p/(1-p)
  have ha := contactWeight_range hR
  have hp' : p ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.1.trans hp.1, by linarith [hp.2]⟩
  have hz : 0 < z := div_pos hp'.1 (sub_pos.2 hp'.2)
  choose j hj hpos hmax using fun m => exists_dominant_shell (C m) hz
  let u := fun m => (j m:ℝ)/N m
  let A := fun m => binaryLog (weightCount (C m) (j m))/N m
  let Z := fun m => normalizedLogPartition (C m) z - binaryLog ((N m:ℝ)+1)/N m
  have hZ : Tendsto Z atTop (𝓝 (R-1+binaryLog (1+z))) := by
    simpa using hzlim.sub (normalized_log_length_succ_tendsto hN)
  have hcentral : R-1+binaryLog (1+z) = spectrumProfile R p + p * binaryLog z := by
    rw [spectrumProfile_eq_mid ⟨hp.1.le,by linarith [hp.2,ha.2]⟩]
    have he := entropy_tilt_identity hp'
    dsimp [z]
    linarith
  have hlo : ∀ᶠ m in atTop, Z m ≤ A m + u m * binaryLog z := by
    filter_upwards [hN.eventually_ge_atTop 1] with m hm
    exact dominant_shell_log hm (C m) hz (hpos m) (hmax m)
  have hhi : ∀ᶠ m in atTop, A m ≤ spectrumProfile R (u m) + ε m := by
    filter_upwards [hN.eventually_ge_atTop 1] with m hm
    have hm' : 0 < (N m:ℝ) := by exact_mod_cast hm
    have hc : 0 < (weightCount (C m) (j m):ℝ) := by exact_mod_cast hpos m
    apply (div_le_iff₀ hm').2
    have ht := binaryLog_mono hc (hupper m (j m) (hj m))
    rw [binaryLog_rpow_two] at ht
    simpa [u,mul_comm] using ht
  have hu : Tendsto u atTop (𝓝 p) := by
    apply central_tilt_concentrates hR hp
    · filter_upwards [hN.eventually_ge_atTop 1] with m hm
      have hm' : 0 < (N m:ℝ) := by exact_mod_cast hm
      exact ⟨by unfold u; positivity, (div_le_one hm').2 (by exact_mod_cast hj m)⟩
    · intro δ hδ
      have ht := (hZ.sub hε)
      rw [sub_zero,hcentral] at ht
      filter_upwards [hlo,hhi,ht.eventually (eventually_ge_nhds
        (sub_lt_self _ hδ))] with m hm hm' hnear
      dsimp [z] at *
      linarith
  refine ⟨j,fun m => ⟨hj m,hpos m⟩,hu,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := A)
  · have ht := hZ.sub (hu.mul_const (binaryLog z))
    rwa [hcentral,add_sub_cancel_right] at ht
  · have ht := ((spectrumProfile_continuous R).continuousAt.tendsto.comp hu).add hε
    simpa using ht
  · exact hlo.mono fun m hm => (sub_le_iff_le_add).2 hm
  · exact hhi

open Lean in
run_cmd do
  for name in #[``partition_eq_weight_sum, ``exists_dominant_shell,
      ``normalized_log_length_succ_tendsto, ``exists_central_weight_shell] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
