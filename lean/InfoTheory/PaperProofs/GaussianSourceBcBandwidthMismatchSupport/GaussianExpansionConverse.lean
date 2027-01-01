import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ExpansionCorner
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianUniversalBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverDistortion
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCornerSequence
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMatchedBandwidth

/-! Consequences of the operational Gaussian bound at the expansion corner. -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Any achievable pair attaining the strong receiver's point-to-point
limit obeys the printed lower bound at the weak receiver. -/
theorem strong_user_corner_converse_actual {P N1 N2 b D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b)
    (hach : (p2pLimit P N1 b, D2) ∈ AchievableRegion2 P N1 N2 b) :
    N2 / (P + N2) ≤ D2 := by
  exact strong_user_corner_converse_pair hP hN1 hN12 hb (hach.1 1)
    (theorem2_universal_outer_bound_actual_ennreal hP hN1 hN12 hb hach le_rfl)

/-- The actual converse applies to every weaker receiver in the Gaussian
broadcast region by projecting the code onto that receiver pair. -/
theorem strong_user_corner_converse_K_actual {K : ℕ} (hK : 2 ≤ K) {P b : ℝ} {N : Fin K → ℝ}
    (hP : 0 < P) (hb : 0 < b) (hN_pos : ∀ j, 0 < N j) (hN_mono : StrictMono N) :
    ∀ D ∈ AchievableRegionK P N b, D ⟨0, by omega⟩ = p2pLimit P (N ⟨0, by omega⟩) b →
      ∀ j : Fin K, j.val ≠ 0 → N j / (P + N j) ≤ D j := by
  intro D hD hD0 j hj
  let j₁ : Fin K := ⟨0, by omega⟩
  have hpair := achievableRegionK_projPair hD j₁ j
  change D j₁ = p2pLimit P (N j₁) b at hD0
  rw [hD0] at hpair
  have hN12 : N j₁ < N j := hN_mono (by change 0 < j.val; omega)
  exact strong_user_corner_converse_actual hP (hN_pos j₁) hN12 hb hpair

/-- At matched bandwidth the actual uncoded Gaussian construction attains
the strong-user corner simultaneously at every receiver. -/
theorem strong_user_corner_matched_actual {K : ℕ} (hK : 2 ≤ K) {P : ℝ} {N : Fin K → ℝ}
    (hP : 0 < P) (hN_pos : ∀ j, 0 < N j) (hN_mono : StrictMono N) :
    (∀ D ∈ AchievableRegionK P N 1, D ⟨0, by omega⟩ = p2pLimit P (N ⟨0, by omega⟩) 1 →
      ∀ j : Fin K, j.val ≠ 0 → N j / (P + N j) ≤ D j) ∧
    ((fun j : Fin K => if j.val = 0 then p2pLimit P (N ⟨0, by omega⟩) 1 else N j / (P + N j)) ∈
      AchievableRegionK P N 1) := by
  refine ⟨strong_user_corner_converse_K_actual hK hP zero_lt_one hN_pos hN_mono, ?_⟩
  have hUncoded := gaussianMatchedBandwidth_achievable hP hN_pos
  convert hUncoded using 1
  funext j
  split_ifs with h0
  · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
    rw [hj]
    exact goblick_matches_p2p hP (hN_pos ⟨0, by omega⟩)
  · rfl

/-- The actual achievable region obeys a strict improvement over the
RFZ/TDS lower bound on an open interval about the strong receiver limit. -/
theorem proposition1_part_c_actual {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) :
    let d₁ := p2pLimit P N1 b
    ∃ ε > (0 : ℝ), ∀ D1 D2 : ℝ, |D1 - d₁| < ε →
      (D1, D2) ∈ AchievableRegion2 P N1 N2 b → D2_RFZ P N1 N2 b D1 < D2 := by
  intro d₁
  obtain ⟨δ₀, hδ₀, hGap⟩ := proposition1_part_c hP hN1 hN12 hb
  let ε := d₁ * (exp δ₀ - 1)
  have hd₁ := p2pLimit_pos (b := b) hP hN1
  have hε : 0 < ε := mul_pos hd₁ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ₀))
  refine ⟨ε, hε, fun D1 D2 hWindow hAch => ?_⟩
  have hD1 : d₁ ≤ D1 := by
    have h := achievableRegionK_distortion_ge_p2pLimit hP hAch (0 : Fin 2)
      (by simpa only [noisePair, Matrix.cons_val_zero] using hN1)
    simpa only [d₁, noisePair, distPair, Matrix.cons_val_zero] using h
  have hD1pos : 0 < D1 := hd₁.trans_le hD1
  have hD2pos : 0 < D2 := hAch.1 1
  have hUpper : D1 < d₁ * exp δ₀ := by
    have h := (le_abs_self (D1 - d₁)).trans_lt hWindow
    change D1 - d₁ < d₁ * (exp δ₀ - 1) at h
    linarith only [h]
  have hδ : deltaExcess D1 d₁ < δ₀ := by
    unfold deltaExcess
    rw [← Real.log_exp δ₀]
    exact Real.log_lt_log (div_pos hD1pos hd₁) ((div_lt_iff₀ hd₁).mpr (by simpa [mul_comm] using hUpper))
  exact hGap D1 D2 hD1 hδ hD2pos
    (theorem2_universal_outer_bound_actual_ennreal hP hN1 hN12 (zero_lt_one.trans hb) hAch hD1)

/-- Theorem 3(b) for sequences of actual Gaussian codes and their optimal
conditional-mean reconstructions. The first liminf is taken over block
indices, followed by the right liminf of weak noise levels. -/
theorem theorem3_part_b_cliff_actual {P N1 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hb : 1 < b)
    (k n : ℕ → ℕ) (hk : ∀ m, 0 < k m) (hn : ∀ m, 0 < n m)
    (code : ∀ (N2 : {N2 : ℝ // N1 < N2}) m,
      JsccCode 2 P (noisePair N1 (N2 : ℝ)) (k m) (n m))
    (hRatio : Tendsto (fun m => (n m : ℝ) / (k m : ℝ)) atTop (𝓝 b))
    (hStrong : ∀ N2, Tendsto (fun m => (code N2 m).receiverMmse 0) atTop (𝓝 (p2pLimit P N1 b))) :
    let weak (N2 : ℝ) := if h : N1 < N2 then
      liminf (fun m => ((code ⟨N2, h⟩ m).receiverMmse 1 : EReal)) atTop else ⊥
    ((N1 / (P + N1) : ℝ) : EReal) ≤ liminf weak (𝓝[>] N1) ∧
      p2pLimit P N1 b < N1 / (P + N1) := by
  intro weak
  refine theorem3_part_b_cliff_ereal hP hN1 hb weak fun N2 hN2 => ?_
  rw [show weak N2 = liminf (fun m => ((code ⟨N2, hN2⟩ m).receiverMmse 1 : EReal)) atTop by
    simp [weak, hN2]]
  exact receiverMmse_liminf_ge_of_strongCorner hP hN1 hN2 hk hn (code ⟨N2, hN2⟩)
    hRatio (hStrong ⟨N2, hN2⟩) (fun _ => strong_user_corner_converse_actual hP hN1 hN2 (zero_lt_one.trans hb))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
