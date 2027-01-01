import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianExpansionAchievability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianExpansionConverse

/-! The exact expansion corner and its attained two-receiver minimum. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Achievability at the matched and expanded bandwidth corners for
the actual block codes and positive Gaussian receiver noise variances. -/
theorem gaussianStrongUserCorner_achievable {K : ℕ} (hK : 2 ≤ K)
    {P b : ℝ} {N : Fin K → ℝ}
    (hP : 0 < P) (hN : ∀ j, 0 < N j) (hb : 1 ≤ b) :
    (fun j : Fin K => if j.val = 0 then p2pLimit P (N ⟨0, by omega⟩) b else N j / (P + N j)) ∈
      AchievableRegionK P N b := by
  letI : NeZero K := ⟨by omega⟩
  rcases hb.eq_or_lt with rfl | hb
  · have hUncoded := gaussianMatchedBandwidth_achievable hP hN
    convert hUncoded using 1
    funext j
    split_ifs with h
    · rw [show j = (0 : Fin K) from Fin.ext h]
      exact goblick_matches_p2p hP (hN 0)
    · rfl
  · convert gaussianExpansionCorner_achievable hP hN hb using 1
    funext j
    congr 1
    exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

/-- The attained strong-user corner and its order lower bound in the
K-receiver region, as stated in Theorem 3(a). -/
theorem theorem3_part_a_exact_K_actual {K : ℕ} (hK : 2 ≤ K)
    {P b : ℝ} {N : Fin K → ℝ}
    (hP : 0 < P) (hN : ∀ j, 0 < N j) (hMono : StrictMono N) (hb : 1 ≤ b) :
    (∀ D ∈ AchievableRegionK P N b, D ⟨0, by omega⟩ = p2pLimit P (N ⟨0, by omega⟩) b →
      ∀ j : Fin K, j.val ≠ 0 → N j / (P + N j) ≤ D j) ∧
    ((fun j : Fin K => if j.val = 0 then p2pLimit P (N ⟨0, by omega⟩) b else N j / (P + N j)) ∈
      AchievableRegionK P N b) :=
  ⟨strong_user_corner_converse_K_actual hK hP (zero_lt_one.trans_le hb) hN hMono,
    gaussianStrongUserCorner_achievable hK hP hN hb⟩

/-- The minimum printed in Theorem 3(a) is attained in the actual
two-receiver distortion region. -/
theorem theorem3_part_a_exact_pair_actual {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 ≤ b) :
    IsLeast {D2 : ℝ | (p2pLimit P N1 b, D2) ∈ AchievableRegion2 P N1 N2 b}
      (N2 / (P + N2)) := by
  have hN (j : Fin 2) : 0 < noisePair N1 N2 j := by
    fin_cases j
    · exact hN1
    · exact hN1.trans hN12
  have hAch := gaussianStrongUserCorner_achievable (by omega : 2 ≤ 2) hP hN hb
  refine ⟨?_, fun D hD => strong_user_corner_converse_actual hP hN1 hN12
    (zero_lt_one.trans_le hb) hD⟩
  change distPair (p2pLimit P N1 b) (N2 / (P + N2)) ∈
    AchievableRegionK P (noisePair N1 N2) b
  convert hAch using 1
  funext j
  fin_cases j <;> rfl

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
