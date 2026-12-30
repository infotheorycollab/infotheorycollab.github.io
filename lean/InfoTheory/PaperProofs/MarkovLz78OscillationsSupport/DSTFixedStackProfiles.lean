import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTFixedPoissonComparison

/-! Transfer from the renewal profile limits to the true finite Markov
stack expectations. -/

noncomputable section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The normalized depth series approaches its logarithmic renewal profile. -/
theorem renewalProfile_depth_error_tendsto {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    (hJ : JansonRenewalInput) (i : Fin s) :
    Tendsto (fun x => D.uF i x - (x / M.entropyRate + renewalProfileA M D i x)) atTop (𝓝 0) := by
  classical
  by_cases hnl : M.IsNonlattice
  · have h := ((hJ M _ D.rewardF_decay).1 hnl i).sub
      (tendsto_const_nhds (x := nonlatticeRenewalLimit M (rewardF M D.uF)))
    rw [sub_self] at h
    refine h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
    unfold renewalProfileA
    rw [dite_eq_left hnl, ← D.uF_eq_renewal, baselineF, etaRamp_eq_one_of_one_le hx]
    ring
  · let hex : ∃ d : ℝ, M.IsLattice d := by
      rcases M.isNonlattice_or_isLattice with h | ⟨d, hd, hLat⟩
      · exact (hnl h).elim
      · exact ⟨d, hd, hLat⟩
    let d := Classical.choose hex
    have hd : M.IsLattice d := Classical.choose_spec hex
    refine ((hJ M _ D.rewardF_decay).2 d hd).2 i |>.congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
    unfold renewalProfileA
    rw [dite_eq_right hnl]
    change _ = D.uF i x - (x / M.entropyRate +
      (M.fundCol i + latticeRenewalLimit M d (rewardF M D.uF) i x))
    rw [← D.uF_eq_renewal, baselineF, etaRamp_eq_one_of_one_le hx]
    ring

/-- The normalized mark series approaches its renewal profile. -/
theorem renewalProfile_mark_error_tendsto {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    (hJ : JansonRenewalInput) (i j : Fin s) :
    Tendsto (fun x => D.uG i j x - renewalProfileT M D i x j) atTop (𝓝 0) := by
  classical
  by_cases hnl : M.IsNonlattice
  · have h := ((hJ M _ (D.rewardG_decay j)).1 hnl i).sub
      (tendsto_const_nhds (x := nonlatticeRenewalLimit M (rewardG M D.uG j)))
    rw [sub_self] at h
    refine h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
    unfold renewalProfileT
    rw [dite_eq_left hnl, ← D.uG_eq_renewal, baselineG_eq_zero_of_one_le M i j hx, sub_zero]
  · let hex : ∃ d : ℝ, M.IsLattice d := by
      rcases M.isNonlattice_or_isLattice with h | ⟨d, hd, hLat⟩
      · exact (hnl h).elim
      · exact ⟨d, hd, hLat⟩
    let d := Classical.choose hex
    have hd : M.IsLattice d := Classical.choose_spec hex
    refine ((hJ M _ (D.rewardG_decay j)).2 d hd).2 i |>.congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
    unfold renewalProfileT
    rw [dite_eq_right hnl]
    change _ = D.uG i j x - latticeRenewalLimit M d (rewardG M D.uG j) i x
    rw [← D.uG_eq_renewal, baselineG_eq_zero_of_one_le M i j hx, sub_zero]

/-- The finite stack depth carries the logarithmic renewal profile,
with a vanishing normalized error. -/
theorem markovStackMeanDepth_profile_tendsto {s : ℕ} (M : PosMarkov s) (hJ : JansonRenewalInput)
    (i : Fin s) :
    Tendsto (fun m : ℕ => markovStackMeanDepth M i m / (m : ℝ) -
      (Real.log (m : ℝ) / M.entropyRate +
        renewalProfileA M (canonicalPoissonDSTData M) i (Real.log (m : ℝ)))) atTop (𝓝 0) := by
  let D := canonicalPoissonDSTData M
  let A := renewalProfileA M D
  have hArg : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hProfile := (renewalProfile_depth_error_tendsto M D hJ i).comp hArg
  have h := hProfile.sub (markovStackMeanDepth_depoisson_tendsto M i)
  rw [sub_self] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  change canonicalPoissonDepth M i (Real.exp (Real.log (m : ℝ))) / Real.exp (Real.log (m : ℝ)) -
    (Real.log (m : ℝ) / M.entropyRate + A i (Real.log (m : ℝ))) -
      (canonicalPoissonDepth M i (m : ℝ) - markovStackMeanDepth M i m) / (m : ℝ) = _
  rw [Real.exp_log hmR]
  ring

/-- The finite terminal-mark means carry the same normalized renewal
profile as their canonical Poisson transforms. -/
theorem markovStackMeanMark_profile_tendsto {s : ℕ} (M : PosMarkov s) (hJ : JansonRenewalInput)
    (i j : Fin s) :
    Tendsto (fun m : ℕ => markovStackMeanMark M i j m / (m : ℝ) -
      renewalProfileT M (canonicalPoissonDSTData M) i (Real.log (m : ℝ)) j) atTop (𝓝 0) := by
  let D := canonicalPoissonDSTData M
  let T := renewalProfileT M D
  have hArg : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hProfile := (renewalProfile_mark_error_tendsto M D hJ i j).comp hArg
  have h := hProfile.sub (markovStackMeanMark_depoisson_tendsto M i j)
  rw [sub_self] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  change canonicalPoissonMark M i j (Real.exp (Real.log (m : ℝ))) / Real.exp (Real.log (m : ℝ)) -
    T i (Real.log (m : ℝ)) j -
      (canonicalPoissonMark M i j (m : ℝ) - markovStackMeanMark M i j m) / (m : ℝ) = _
  rw [Real.exp_log hmR]
  ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
