import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.SmallSpan
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier coefficients of the renewal balance profile

Connects the harmonic lower bound and the finite cycle-pattern argument in
Theorem 2 to the balance profile formed from the renewal depth and mark functions.
-/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The profile `B` obtained by balancing the depth and mark renewal limits. -/
def renewalBalanceProfile {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    (hJ : JansonRenewalInput) : ℝ → ℝ :=
  M.profileB (renewal_profiles_from_janson M D hJ).2.1 (renewalProfileA M D)

/-- The actual Fourier integral of the renewal balance profile over a lattice period. -/
def renewalBalanceFourierCoeff {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    (hJ : JansonRenewalInput) {d : ℝ} (hd : 0 < d) (k : ℕ) : ℂ :=
  fourierCoeffOn hd (fun x => ((renewalBalanceProfile M D hJ x : ℝ) : ℂ)) (k : ℤ)

/-- A constant has zero Fourier coefficient at every nonzero harmonic. -/
theorem fourierCoeffOn_const_eq_zero {d : ℝ} (hd : 0 < d) (c : ℂ)
    {k : ℤ} (hk : k ≠ 0) :
    fourierCoeffOn hd (fun _ : ℝ => c) k = 0 := by
  have hdifferentiable : ∀ x ∈ Set.Ioo (min 0 d) (max 0 d),
      HasDerivAt (fun _ : ℝ => c) (0 : ℂ) x :=
    fun x _ => hasDerivAt_const x c
  have hzero : fourierCoeffOn hd (fun _ : ℝ => (0 : ℂ)) k = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp
  rw [fourierCoeffOn_of_hasDerivAt_Ioo hd hk continuousOn_const hdifferentiable
    (continuous_const.intervalIntegrable 0 d), hzero]
  simp

/-- A nonzero positive harmonic rules out constancy of the balance profile. -/
theorem renewalBalanceProfile_not_constant_of_fourierCoeff_ne_zero {s : ℕ}
    (M : PosMarkov s) (D : PoissonDSTData M) (hJ : JansonRenewalInput)
    {d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 0 < k)
    (hcoeff : renewalBalanceFourierCoeff M D hJ hd k ≠ 0) :
    ¬ ∃ c, ∀ x, renewalBalanceProfile M D hJ x = c := by
  rintro ⟨c, hc⟩
  apply hcoeff
  have hfun : (fun x => ((renewalBalanceProfile M D hJ x : ℝ) : ℂ)) =
      fun _ => (c : ℂ) := funext fun x => congrArg Complex.ofReal (hc x)
  unfold renewalBalanceFourierCoeff
  rw [hfun]
  exact fourierCoeffOn_const_eq_zero hd c (by exact_mod_cast hk.ne')

/-- The mean of one mark row over any positive interval is a probability row
and inherits the lower bound on every mark coordinate. -/
theorem markProfile_mean_prob_and_ge_eps {s : ℕ} (M : PosMarkov s)
    {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T) (i : Fin s)
    {d : ℝ} (hd : 0 < d) :
    let t := fun j => (∫ x in (0 : ℝ)..d, T i x j) / d
    PosMarkov.IsProbVec t ∧ ∀ j, M.eps ≤ t j := by
  have hint (j : Fin s) : IntervalIntegrable (fun x => T i x j) volume 0 d :=
    ((continuous_apply j).comp (hT.cont i)).intervalIntegrable _ _
  have hfloor (j : Fin s) (x : ℝ) : M.eps ≤ T i x j := by
    simpa [PosMarkov.scaledMark] using M.scaledMark_ge_eps hT i x 1 zero_le_one j
  have hmean (j : Fin s) : M.eps ≤ (∫ x in (0 : ℝ)..d, T i x j) / d := by
    apply (le_div_iff₀ hd).2
    have h := intervalIntegral.integral_mono hd.le
      (continuous_const.intervalIntegrable 0 d) (hint j) (fun x => hfloor j x)
    simpa [mul_comm] using h
  refine ⟨⟨fun j => M.eps_pos.le.trans (hmean j), ?_⟩, hmean⟩
  have hsum := intervalIntegral.integral_finsetSum
    (s := Finset.univ) (f := fun j x => T i x j) (fun j _ => hint j)
  rw [← Finset.sum_div, ← hsum]
  simp_rw [(hT.prob i _).2]
  simp [hd.ne']

/-- The actual-profile conclusion of Theorem 2 under the remaining uniform
weight and strip estimates. The large-span finiteness is then unconditional on
any further Fourier or analytic-continuation hypotheses. -/
theorem renewalBalance_small_span_of_eventual_strip_bound {s : ℕ}
    (K : Set (PosMarkov s)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hK_eps : ∀ M ∈ K, ε₀ ≤ M.eps)
    (D : ∀ M : PosMarkov s, PoissonDSTData M) (hJ : JansonRenewalInput)
    (W : ℝ)
    (hW : ∀ M ∈ K, ∀ t : Fin s → ℝ, PosMarkov.IsProbVec t → (∀ i, M.eps ≤ t i) →
      ∑ j : Fin s, |M.alphaWeight j +
        ∑ r : Fin s, M.betaWeight j r * (Real.log (t r) + M.entropyRate * M.fundCol r)| ≤ W)
    (t : PosMarkov s → (Fin s → ℝ))
    (ht_prob : ∀ M ∈ K, PosMarkov.IsProbVec (t M))
    (ht_floor : ∀ M ∈ K, ∀ i, M.eps ≤ t M i)
    (hstrip : ∀ K₀ : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ M ∈ K, ∀ d : ℝ, ∀ hd : M.IsLattice d, d < δ → ∀ k : ℕ, 1 ≤ k → k ≤ K₀ →
        ‖renewalBalanceFourierCoeff M (D M) hJ hd.1 k /
            PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d)) -
          leadingHarmonicFactor M d (t M) k‖ ≤ C / Real.sqrt (2 * Real.pi / d)) :
    (∃ (d₀ : ℝ) (K₀ : ℕ), 0 < d₀ ∧
      ∀ M ∈ K, ∀ d : ℝ, ∀ hd : M.IsLattice d, d < d₀ →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ K₀ ∧
          (1 / 2 : ℝ) * ‖PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))‖ ≤
            ‖renewalBalanceFourierCoeff M (D M) hJ hd.1 k‖) ∧
    {M ∈ K | (∃ d, M.IsLattice d) ∧
      (∃ c, ∀ x, renewalBalanceProfile M (D M) hJ x = c)}.Finite := by
  classical
  let Bhat (M : PosMarkov s) (d : ℝ) (k : ℕ) : ℂ :=
    if hd : 0 < d then renewalBalanceFourierCoeff M (D M) hJ hd k else 0
  have hBhat (M : PosMarkov s) {d : ℝ} (hd : M.IsLattice d) (k : ℕ) :
      Bhat M d k = renewalBalanceFourierCoeff M (D M) hJ hd.1 k := dite_eq_left hd.1
  have hstrip' : ∀ K₀ : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ M ∈ K, ∀ d : ℝ, M.IsLattice d → d < δ → ∀ k : ℕ, 1 ≤ k → k ≤ K₀ →
        ‖Bhat M d k / PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d)) -
          leadingHarmonicFactor M d (t M) k‖ ≤ C / Real.sqrt (2 * Real.pi / d) := by
    intro K₀
    obtain ⟨δ, C, hδ, hC, hC_bound⟩ := hstrip K₀
    refine ⟨δ, C, hδ, hC, fun M hMK d hd hsmall k hk hK => ?_⟩
    rw [hBhat M hd k]
    exact hC_bound M hMK d hd hsmall k hk hK
  obtain ⟨d₀, K₀, hd₀, hsmall⟩ :=
    theorem_small_span_of_eventual_strip_bound K W hW Bhat t ht_prob ht_floor hstrip'
  refine ⟨⟨d₀, K₀, hd₀, ?_⟩, (theorem_compact_local_finiteness K hε₀ hd₀ hK_eps).subset ?_⟩
  · intro M hMK d hd hlt
    obtain ⟨k, hk, hK, hbound, _⟩ := hsmall M hMK d hd hlt
    exact ⟨k, hk, hK, hBhat M hd k ▸ hbound⟩
  · rintro M ⟨hMK, ⟨d, hd⟩, hconst⟩
    refine ⟨hMK, d, hd, le_of_not_gt ?_⟩
    intro hlt
    obtain ⟨k, hk, _, _, hne⟩ := hsmall M hMK d hd hlt
    exact renewalBalanceProfile_not_constant_of_fourierCoeff_ne_zero M (D M) hJ hd.1
      hk (hBhat M hd k ▸ hne) hconst

/-- A relative strip bound at every span implies the same lower bound and
finiteness conclusions for the actual balance profile. -/
theorem renewalBalance_small_span_of_strip_bound {s : ℕ}
    (K : Set (PosMarkov s)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hK_eps : ∀ M ∈ K, ε₀ ≤ M.eps)
    (D : ∀ M : PosMarkov s, PoissonDSTData M) (hJ : JansonRenewalInput)
    (W : ℝ)
    (hW : ∀ M ∈ K, ∀ t : Fin s → ℝ, PosMarkov.IsProbVec t → (∀ i, M.eps ≤ t i) →
      ∑ j : Fin s, |M.alphaWeight j +
        ∑ r : Fin s, M.betaWeight j r * (Real.log (t r) + M.entropyRate * M.fundCol r)| ≤ W)
    (t : PosMarkov s → (Fin s → ℝ))
    (ht_prob : ∀ M ∈ K, PosMarkov.IsProbVec (t M))
    (ht_floor : ∀ M ∈ K, ∀ i, M.eps ≤ t M i)
    (hstrip : ∀ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ M ∈ K, ∀ d : ℝ, ∀ hd : M.IsLattice d, ∀ k : ℕ, 1 ≤ k → k ≤ K₀ →
        ‖renewalBalanceFourierCoeff M (D M) hJ hd.1 k /
            PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d)) -
          leadingHarmonicFactor M d (t M) k‖ ≤ C / Real.sqrt (2 * Real.pi / d)) :
    (∃ (d₀ : ℝ) (K₀ : ℕ), 0 < d₀ ∧
      ∀ M ∈ K, ∀ d : ℝ, ∀ hd : M.IsLattice d, d < d₀ →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ K₀ ∧
          (1 / 2 : ℝ) * ‖PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))‖ ≤
            ‖renewalBalanceFourierCoeff M (D M) hJ hd.1 k‖) ∧
    {M ∈ K | (∃ d, M.IsLattice d) ∧
      (∃ c, ∀ x, renewalBalanceProfile M (D M) hJ x = c)}.Finite := by
  apply renewalBalance_small_span_of_eventual_strip_bound K hε₀ hK_eps D hJ W hW t ht_prob ht_floor
  intro K₀
  obtain ⟨C, hC, hbound⟩ := hstrip K₀
  exact ⟨1, C, zero_lt_one, hC, fun M hM d hd _ k hk hK => hbound M hM d hd k hk hK⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
