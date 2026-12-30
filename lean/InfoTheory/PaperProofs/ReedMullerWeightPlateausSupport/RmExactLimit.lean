import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExactReserveEventually
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExactShellComplement
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExactShellUpper

/-! The interior exact-weight exponent on the Ax–McEliece divisibility lattice. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

private theorem profile_pos_lower_half {R x : ℝ} (hR : R ∈ Ioo 0 1)
    (hx : x ∈ Ioc 0 (1/2)) : 0 < spectrumProfile R x := by
  have hSlope : 0 < lowerSpectrumSlope R := by
    unfold lowerSpectrumSlope binaryLog
    exact neg_pos.2 (div_neg_of_neg_of_pos
      (Real.log_neg (criticalTilt_range hR).1 (criticalTilt_range hR).2)
      (Real.log_pos (by norm_num)))
  by_cases ha : x ≤ contactWeight R
  · rw [spectrumProfile_eq_left hR ha]
    exact mul_pos hSlope hx.1
  · obtain ⟨hA₀,hA₁⟩ := contactWeight_range hR
    have hAtA : 0 < spectrumProfile R (contactWeight R) := by
      rw [spectrumProfile_eq_left hR le_rfl]
      exact mul_pos hSlope hA₀
    have hX₁ : x ≤ (2:ℝ)⁻¹ := hx.2.trans (by norm_num)
    have hUp : x ≤ 1-contactWeight R := by linarith [hx.2]
    have hE := Real.binEntropy_strictMonoOn
      ⟨hA₀.le,(lt_of_not_ge ha).le.trans hX₁⟩ ⟨hx.1.le,hX₁⟩ (lt_of_not_ge ha)
    apply hAtA.trans
    rw [spectrumProfile_eq_mid ⟨le_rfl,(lt_of_not_ge ha).le.trans hUp⟩,
      spectrumProfile_eq_mid ⟨(lt_of_not_ge ha).le,hUp⟩]
    linarith [div_lt_div_of_pos_right hE (Real.log_pos (by norm_num : (1:ℝ)<2))]

private theorem target_eventually_le_length {w : ℕ → ℕ} {x : ℝ} (hx : x < 1)
    (hw : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x)) :
    ∀ᶠ m in atTop, w m ≤ 2^m := by
  filter_upwards [hw.eventually (eventually_lt_nhds hx)] with m hm
  have h := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^m)).1 hm
  exact_mod_cast (show (w m:ℝ) ≤ (2:ℝ)^m by simpa using h.le)

private theorem exact_shell_limit_lower_half
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ∈ Ioc 0 (1/2))
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hw : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x))
    (hD : ∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) :
    Tendsto (fun m =>
      binaryLog (weightCount (indexedReedMuller m (r m)) (w m))/(2:ℝ)^m)
      atTop (𝓝 (spectrumProfile R x)) := by
  have hFinite := reedMuller_annular_reserve_eventual_injection hR hx hr hw hD
  have hLower := reedMuller_exact_exponent_eventually_ge_of_annular_injection
    hQ2 hPublished hR hx hr hFinite
  have hP := profile_pos_lower_half hR hx
  have hpos : ∀ᶠ m in atTop, 0 < weightCount (indexedReedMuller m (r m)) (w m) := by
    filter_upwards [hLower (spectrumProfile R x/2) (half_pos hP)] with m hm
    by_contra! h
    have hz : weightCount (indexedReedMuller m (r m)) (w m) = 0 := by omega
    simp [binaryLog,hz] at hm
    linarith
  have hLength := target_eventually_le_length (hx.2.trans_lt (by norm_num)) hw
  have hUpper := reedMuller_exact_count_eventually_lt (m := id)
    hQ2 hPublished hR tendsto_id hr hLength hpos hw
  refine tendsto_order.2 ⟨?_,hUpper⟩
  intro y hy
  filter_upwards [hLower (spectrumProfile R x-y) (sub_pos.2 hy)] with m hm
  linarith

/-- Each sequence of weights with an interior relative limit and eventual
Ax–McEliece divisibility has the exact Reed–Muller spectrum exponent. -/
theorem reedMuller_exact_shell_limit
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hw : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x))
    (hD : ∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) :
    Tendsto (fun m =>
      binaryLog (weightCount (indexedReedMuller m (r m)) (w m))/(2:ℝ)^m)
      atTop (𝓝 (spectrumProfile R x)) := by
  by_cases h : x ≤ 1/2
  · exact exact_shell_limit_lower_half hQ2 hPublished hR ⟨hx.1,h⟩ hr hw hD
  let v (m : ℕ) := 2^m-w m
  have hx' : 1-x ∈ Ioc 0 (1/2) := ⟨sub_pos.2 hx.2,by linarith⟩
  have hLength := target_eventually_le_length hx.2 hw
  have hV : Tendsto (fun m => (v m:ℝ)/(2:ℝ)^m) atTop (𝓝 (1-x)) := by
    refine (tendsto_const_nhds.sub hw).congr' ?_
    filter_upwards [hLength] with m hm
    have hp : (2:ℝ)^m ≠ 0 := by positivity
    simp only [v,Nat.cast_sub hm,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self hp]
  have hDv : ∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ v m :=
    hD.mono fun m hm => Nat.dvd_sub (reedMullerLatticeStep_dvd_length m (r m)) hm
  have hv := exact_shell_limit_lower_half hQ2 hPublished hR hx' hr hV hDv
  rw [spectrumProfile_complement hR] at hv
  refine hv.congr' ?_
  filter_upwards [hLength] with m hm
  rw [show v m = 2^m-w m by rfl,indexedReedMuller_weightCount_complement m (r m) (w m) hm]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reedMuller_exact_shell_limit do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in exact shell limit"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
