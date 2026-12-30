import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackObservations
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTFixedStackProfiles
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackFiniteHorizon
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveProfileAssembly

/-! Uniform finite-count profile errors apply at the random stack
counts picked by the adaptive parser. -/

noncomputable section

open Finset Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The actual depth means have uniformly small profile error at every
stack prefix of size at most the horizon. -/
theorem uniform_markovStackMeanDepth_error {s : ℕ} (M : PosMarkov s) (hJ : JansonRenewalInput)
    (E : ℝ) (hE : 0 < E) :
    ∀ᶠ m : ℕ in atTop, ∀ i : Fin s, ∀ k ≤ m,
      |M.entropyRate * markovStackMeanDepth M i k -
        (k : ℝ) * (Real.log (k : ℝ) + M.entropyRate *
          renewalProfileA M (canonicalPoissonDSTData M) i (Real.log (k : ℝ)))| ≤ E * (m : ℝ) := by
  let A := renewalProfileA M (canonicalPoissonDSTData M)
  let err (i : Fin s) (k : ℕ) := M.entropyRate * markovStackMeanDepth M i k -
    (k : ℝ) * (Real.log (k : ℝ) + M.entropyRate * A i (Real.log (k : ℝ)))
  change ∀ᶠ m : ℕ in atTop, ∀ i : Fin s, ∀ k ≤ m, |err i k| ≤ E * (m : ℝ)
  have hOne (i : Fin s) : ∀ᶠ m : ℕ in atTop, ∀ k ≤ m, |err i k| ≤ E * (m : ℝ) := by
    have h := (markovStackMeanDepth_profile_tendsto M hJ i).const_mul M.entropyRate
    rw [mul_zero] at h
    have hErr : Tendsto (fun k : ℕ => err i k / (k : ℝ)) atTop (𝓝 0) := by
      refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      dsimp only [err, A]
      field_simp [hkR.ne', M.entropyRate_pos.ne'] <;> ring
    obtain ⟨N, hN⟩ := uniform_stack_error_of_tendsto _ hErr E hE
    exact eventually_atTop.mpr ⟨N, hN⟩
  simpa only [Finset.mem_univ, true_imp_iff] using
    (eventually_all_finset (Finset.univ : Finset (Fin s))).2 (fun i _ => hOne i)

/-- The actual mark means satisfy the same uniform prefix comparison. -/
theorem uniform_markovStackMeanMark_error {s : ℕ} (M : PosMarkov s) (hJ : JansonRenewalInput)
    (E : ℝ) (hE : 0 < E) :
    ∀ᶠ m : ℕ in atTop, ∀ i j : Fin s, ∀ k ≤ m,
      |markovStackMeanMark M i j k -
        (k : ℝ) * renewalProfileT M (canonicalPoissonDSTData M) i (Real.log (k : ℝ)) j| ≤
          E * (m : ℝ) := by
  let T := renewalProfileT M (canonicalPoissonDSTData M)
  let err (i j : Fin s) (k : ℕ) :=
    markovStackMeanMark M i j k - (k : ℝ) * T i (Real.log (k : ℝ)) j
  have hOne (u : Fin s × Fin s) :
      ∀ᶠ m : ℕ in atTop, ∀ k ≤ m, |err u.1 u.2 k| ≤ E * (m : ℝ) := by
    have hErr : Tendsto (fun k : ℕ => err u.1 u.2 k / (k : ℝ)) atTop (𝓝 0) := by
      refine (markovStackMeanMark_profile_tendsto M hJ u.1 u.2).congr'
        ((eventually_gt_atTop (0 : ℕ)).mono fun k hk => ?_)
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      dsimp only [err, T]
      field_simp [hkR.ne'] <;> ring
    obtain ⟨N, hN⟩ := uniform_stack_error_of_tendsto _ hErr E hE
    exact eventually_atTop.mpr ⟨N, hN⟩
  filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin s × Fin s))).2 (fun u _ => hOne u)]
    with m hm
  exact fun i j => hm (i, j) (Finset.mem_univ _)

private theorem normalized_error_le (a b z r e : ℝ) (hr : 0 < r)
    (hab : |a - b| ≤ (e / 2) * r) (hbz : |b - z| ≤ (e / 2) * r) :
    |a / r - z / r| ≤ e := by
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  refine (abs_sub_le a b z).trans ?_
  linarith only [hab, hbz]

private theorem scaledMark_at_count {s : ℕ} (T : Fin s → ℝ → Fin s → ℝ)
    (i j : Fin s) (m k : ℕ) (hm : 0 < m) :
    PosMarkov.scaledMark T i (Real.log (m : ℝ)) ((k : ℝ) / m) j =
      ((k : ℝ) * T i (Real.log (k : ℝ)) j) / (m : ℝ) := by
  unfold PosMarkov.scaledMark
  by_cases hk : k = 0
  · simp [hk]
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [if_pos (div_pos hkR hmR), Real.log_div hkR.ne' hmR.ne',
      show Real.log (m : ℝ) + (Real.log (k : ℝ) - Real.log (m : ℝ)) = Real.log (k : ℝ) by ring,
      div_mul_eq_mul_div]

/-- Simultaneous concentration about the true fixed-count means yields
the normalized elapsed expansion at the adaptive stack sizes. -/
theorem markovTapeElapsed_uniform_profile {s : ℕ} (M : PosMarkov s) (hJ : JansonRenewalInput)
    (G : ℕ → Set (Fin s × MarkovTape s))
    (hCloseD : ∀ E > 0, ∀ᶠ m : ℕ in atTop, ∀ w ∈ G m, ∀ i : Fin s, ∀ k ≤ m,
      |stackScore (fun d _ => (d : ℝ)) (adaptiveStackWords (markovTapeFeed w.2) i k) -
        markovStackMeanDepth M i k| ≤ E * (m : ℝ))
    (hCloseT : ∀ E > 0, ∀ᶠ m : ℕ in atTop, ∀ w ∈ G m, ∀ i j : Fin s, ∀ k ≤ m,
      |stackScore (fun _ l => if l = j then 1 else 0)
          (adaptiveStackWords (markovTapeFeed w.2) i k) - markovStackMeanMark M i j k| ≤ E * (m : ℝ)) :
    let D := canonicalPoissonDSTData M
    let B := M.profileB (renewal_profiles_from_janson M D hJ).2.1 (renewalProfileA M D)
    ∀ E > 0, ∀ᶠ m : ℕ in atTop, ∀ w ∈ G m,
      |M.entropyRate * (markovTapeElapsed m w : ℝ) / (m : ℝ) -
        (Real.log (m : ℝ) + B (Real.log (m : ℝ)))| ≤ E := by
  let D := canonicalPoissonDSTData M
  let A := renewalProfileA M D
  let T := renewalProfileT M D
  let hProfile := renewal_profiles_from_janson M D hJ
  let count (m : ℕ) (w : Fin s × MarkovTape s) (i : Fin s) :=
    (adaptiveStackRun (markovTapeFeed w.2) w.1 m).count i
  let depth (m : ℕ) (w : Fin s × MarkovTape s) (i : Fin s) :=
    stackScore (fun k _ => (k : ℝ)) (adaptiveStackWords (markovTapeFeed w.2) i (count m w i))
  let marks (m : ℕ) (w : Fin s × MarkovTape s) (i j : Fin s) :=
    stackScore (fun _ l => if l = j then 1 else 0) (adaptiveStackWords (markovTapeFeed w.2) i (count m w i))
  have hCount (m : ℕ) (w : Fin s × MarkovTape s) : ∑ i, count m w i = m :=
    adaptiveStackRun_count_sum (markovTapeFeed w.2) w.1 m
  have hCountLe (m : ℕ) (w : Fin s × MarkovTape s) (i : Fin s) : count m w i ≤ m := by
    calc
      _ ≤ ∑ j, count m w j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = m := hCount m w
  obtain ⟨d, hd, hPer⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i, Function.Periodic (A i) d := by
    rcases M.isNonlattice_or_isLattice with hnl | ⟨d, hd, hLat⟩
    · obtain ⟨_, _, hA, _⟩ := hProfile.2.2.1 hnl
      exact ⟨1, zero_lt_one, fun i x => (hA i (x + 1)).trans (hA i x).symm⟩
    · exact ⟨d, hd, (hProfile.2.2.2 hd ⟨hd, hLat⟩).1⟩
  have hBoundary (m : ℕ) (w : Fin s × MarkovTape s) (_ : w ∈ G m) :
      (∑ j, |(count m w j : ℝ) - ∑ i, marks m w i j|) ≤ 2 :=
    adaptiveStackRun_boundary_mark_bound (markovTapeFeed w.2) (markovTapeFeed_head w.2) w.1 m
  have hDepth : ∀ E > 0, ∀ᶠ m in atTop, ∀ w ∈ G m, ∀ i,
      |M.entropyRate * depth m w i / (m : ℝ) -
        (count m w i : ℝ) / m * (Real.log (count m w i : ℝ) +
          M.entropyRate * A i (Real.log (count m w i : ℝ)))| ≤ E := by
    intro E hE
    let e := E / 2
    have he : 0 < e := by dsimp [e]; positivity
    have hh := M.entropyRate_pos
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hCloseD (e / M.entropyRate) (div_pos he hh), uniform_markovStackMeanDepth_error M hJ e he]
      with m hm hClose hMean
    intro w hw i
    let k := count m w i
    let z := (k : ℝ) * (Real.log (k : ℝ) + M.entropyRate * A i (Real.log (k : ℝ)))
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h1 : |M.entropyRate * depth m w i - M.entropyRate * markovStackMeanDepth M i k| ≤
        e * (m : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_left (hClose w hw i k (hCountLe m w i)) hh.le).trans_eq (by
        field_simp [hh.ne'] <;> ring)
    have h2 : |M.entropyRate * markovStackMeanDepth M i k - z| ≤ e * (m : ℝ) :=
      hMean i k (hCountLe m w i)
    have h := normalized_error_le _ _ _ _ E hmR h1 h2
    simpa only [z, div_mul_eq_mul_div] using h
  have hMark : ∀ E > 0, ∀ᶠ m in atTop, ∀ w ∈ G m, ∀ i j,
      |marks m w i j / (m : ℝ) -
        PosMarkov.scaledMark T i (Real.log (m : ℝ)) ((count m w i : ℝ) / m) j| ≤ E := by
    intro E hE
    let e := E / 2
    have he : 0 < e := by dsimp [e]; positivity
    filter_upwards [eventually_gt_atTop (0 : ℕ), hCloseT e he, uniform_markovStackMeanMark_error M hJ e he]
      with m hm hClose hMean
    intro w hw i j
    let k := count m w i
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [scaledMark_at_count T i j m k hm]
    exact normalized_error_le _ _ _ _ E hmR
      (hClose w hw i j k (hCountLe m w i)) (hMean i j k (hCountLe m w i))
  intro D' B' E hE
  filter_upwards [adaptive_elapsed_uniform_on_good_events M hProfile.2.1 A hProfile.1 hd hPer
    G count marks depth hCount hBoundary hMark hDepth E hE] with m hm
  intro w hw
  rw [markovTapeElapsed, adaptiveStackRun_elapsed_eq_stack_depth _ (markovTapeFeed_head w.2)]
  exact hm w hw

end InfoTheory.PaperProofs.MarkovLz78Oscillations
