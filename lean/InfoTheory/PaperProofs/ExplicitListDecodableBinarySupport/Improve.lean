import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Last

/-! Strict separation at every radius through a finite BZ prefix and one final level. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology MeasureTheory

variable {p : ℝ}

lemma lost_tail (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), BZ p ≤ (∫ x in (0:ℝ)..(c p-δ), f p x) + 2*kappa p/p*δ^2 := by
  have hc := c_maps hp
  have hh := kappa_pos hp
  have hu := ratio_limit hp 1
  simp only [one_mul] at hu
  filter_upwards [Ioo_mem_nhdsGT hc.1,hu.eventually
    (gt_mem_nhds (show kappa p < 2*kappa p by linarith))] with δ hd h
  have hb : c p-δ ∈ Icc 0 (c p) := ⟨sub_nonneg.mpr hd.2.le,sub_le_self _ hd.1.le⟩
  have hi := ((f_cont hp).mono (Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc
    (μ:=volume) hb.1
  have hj := ((f_cont hp).mono (Icc_subset_Icc hb.1 le_rfl)).intervalIntegrable_of_Icc
    (μ:=volume) hb.2
  rw [BZ,← intervalIntegral.integral_add_adjacent_intervals hi hj]
  refine add_le_add le_rfl ((prefix_piece hp hb.1 ⟨hb.2,le_rfl⟩).trans ?_)
  have hz := u_strict.antitoneOn (Icc_subset_Icc (le_refl (0:ℝ)) hc.2.le hb)
    (Ioo_subset_Icc_self hc) hb.2
  rw [u_c (Ioo_subset_Icc_self hp)] at hz
  have hs := hp.1.trans_le hz
  have hf : f p (c p-δ) ≤ 2*kappa p*δ/p := by
    rw [f,show 1-p/u (c p-δ) = (u (c p-δ)-p)/u (c p-δ) by field_simp]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hz) hp.1 hz).trans
      (div_le_div_of_nonneg_right ((div_lt_iff₀ hd.1).mp h).le hp.1.le)
  rw [show c p-(c p-δ) = δ by ring]
  exact (mul_le_mul_of_nonneg_left hf hd.1.le).trans_eq (by ring)

theorem improvement (hp : p ∈ Ioo (0:ℝ) (1/2)) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      BZ p < BZ p+K*δ^2 ∧
      BZ p+K*δ^2 ≤ (∫ x in (0:ℝ)..(c p-δ), f p x) + star p (c p-δ) 1 ∧
      (∫ x in (0:ℝ)..(c p-δ), f p x) + star p (c p-δ) 1 ≤ M p := by
  have hc := c_maps hp
  have hm := add_pos hK (div_pos (mul_pos (by norm_num : (0:ℝ)<2) (kappa_pos hp)) hp.1)
  filter_upwards [Ioo_mem_nhdsGT hc.1,last_level hp hm,lost_tail hp] with δ hd hs ht
  exact ⟨lt_add_of_pos_right _ (mul_pos hK (sq_pos_of_pos hd.1)),by linarith only [hs,ht],
    two_phase hp ⟨sub_nonneg.mpr hd.2.le,sub_le_self _ hd.1.le⟩⟩

theorem beats_BZ (hp : p ∈ Ioo (0:ℝ) (1/2)) : BZ p < M p := by
  obtain ⟨δ,h₁,h₂,h₃⟩ := (improvement hp 1 one_pos).exists
  exact h₁.trans_le (h₂.trans h₃)

open Lean in
run_cmd do
  for n in #[``lost_tail, ``improvement, ``beats_BZ] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
