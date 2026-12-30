import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalBalanceLeadingFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.LatticeStripRelativeError

/-! Theorem 2: sufficiently small lattice spans have a nonzero harmonic
of the stated relative size, and the constant-balance exceptions are
locally finite among the positive stochastic matrices. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The canonical mark mean is a probability vector with the common
positive floor in both renewal regimes. -/
theorem canonicalMarkMean_prob_floor {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput) :
    PosMarkov.IsProbVec (canonicalMarkMean M) ∧ ∀ j, M.eps ≤ canonicalMarkMean M j := by
  rcases M.isNonlattice_or_isLattice with hnl | ⟨d, hdp, hlat⟩
  · obtain ⟨i, _⟩ := M.univ_nonempty
    let D := canonicalPoissonDSTData M
    have hT := (renewal_profiles_from_janson M D (markovRenewalInput_of_scalar hJ)).2.1
    have hMean := markProfile_mean_prob_and_ge_eps M hT i (d := 1) zero_lt_one
    have hProfile (x : ℝ) (j : Fin s) : renewalProfileT M D i x j = canonicalMarkMean M j := by
      simp [renewalProfileT, hnl, canonicalMarkMean, D]
    have hMeanRow : (fun j => (∫ x in (0 : ℝ)..1, renewalProfileT M D i x j) / 1) =
        canonicalMarkMean M := by
      funext j
      simp [hProfile]
    rw [hMeanRow] at hMean
    exact hMean
  · exact canonicalMarkMean_isProbVec_and_ge_eps M hJ ⟨hdp, hlat⟩

/-- The actual renewal balance coefficients have the eventual, compactly
uniform relative strip error used in the small-span proof. -/
theorem canonicalBalance_eventual_relative_strip {s : ℕ} {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (K₀ : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ (M : PosMarkov s), e ≤ M.eps → ∀ (hJ : JansonScalarRenewalInput) {d : ℝ},
      ∀ hd : M.IsLattice d, d < δ → ∀ k : ℕ, 1 ≤ k → k ≤ K₀ →
      ‖renewalBalanceFourierCoeff M (canonicalPoissonDSTData M) (markovRenewalInput_of_scalar hJ) hd.1 k /
          PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d)) -
        leadingHarmonicFactor M d (canonicalMarkMean M) k‖ ≤ C / Real.sqrt (2 * Real.pi / d) := by
  obtain ⟨Ω, C₀, hΩ, hC₀, hRemainder⟩ := exists_canonicalBalanceRemainder (s := s) he he₁
  let δ := 2 * Real.pi / Ω
  let C := C₀ * ((K₀ : ℝ) * Real.sqrt K₀) * Real.exp (3 * K₀) / Real.sqrt Real.pi
  have hΩ' : 0 < Ω := (by norm_num : (0 : ℝ) < 2).trans_le hΩ
  refine ⟨δ, C, by dsimp only [δ]; positivity, by dsimp only [C]; positivity, ?_⟩
  intro M heM hJ d hd hδ k hk hK
  let ω := 2 * Real.pi / d
  let η := Real.pi / 2 - 3 / ω
  have hΩω : Ω ≤ ω := by
    have h := (lt_div_iff₀ hΩ').mp hδ
    exact (le_div_iff₀ hd.1).mpr (by simpa only [mul_comm] using h.le)
  have hω₂ : 2 ≤ ω := hΩ.trans hΩω
  have hω₁ : 1 ≤ ω := (by norm_num : (1 : ℝ) ≤ 2).trans hω₂
  have hω' : 0 < ω := zero_lt_one.trans_le hω₁
  have hη : 0 ≤ η := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 2) hω₂
    dsimp only [η]
    linarith [Real.pi_gt_three]
  have hηSmall : η < Real.pi / 2 - 2 / ω := by
    dsimp only [η]
    have h := div_lt_div_of_pos_right (by norm_num : (2 : ℝ) < 3) hω'
    linarith
  obtain ⟨E, hHol, hPer, hBound, hReal⟩ := hRemainder M heM hJ hd hΩω
  have hInOpen (z : ℂ) (hz : z.im ∈ Icc (-η) 0) : z ∈ balanceOpenStrip ω := by
    change |z.im| < Real.pi / 2 - 2 / ω
    exact ((abs_le.mpr ⟨hz.1, hz.2.trans hη⟩)).trans_lt hηSmall
  have hHolSmall : DifferentiableOn ℂ E (Icc 0 d ×ℂ Icc (-η) 0) :=
    hHol.mono fun z hz => hInOpen z (Complex.mem_reProdIm.mp hz).2
  have hPerSmall (y : ℝ) (hy : y ∈ Icc (-η) 0) : E ((d : ℂ) + (y : ℂ) * I) = E ((y : ℂ) * I) := by
    have hyIn := hInOpen ((y : ℂ) * I) (by simpa only [Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] using hy)
    have hyClosed : (y : ℂ) * I ∈ balanceClosedStrip ω :=
      (show |((y : ℂ) * I).im| < Real.pi / 2 - 2 / ω from hyIn).le
    simpa only [add_comm] using hPer ((y : ℂ) * I) hyClosed
  have hEdge (x : ℝ) (_ : x ∈ Icc 0 d) : ‖E ((x : ℂ) + ((-η : ℝ) : ℂ) * I)‖ ≤ C₀ / ω ^ 2 := by
    have hIm : ((x : ℂ) + ((-η : ℝ) : ℂ) * I).im = -η := by
      simp [Complex.add_im, Complex.mul_im]
    have hEdgeIn := hInOpen ((x : ℂ) + ((-η : ℝ) : ℂ) * I) (by rw [hIm]; exact ⟨le_rfl, neg_nonpos.mpr hη⟩)
    exact hBound _ (show |((x : ℂ) + ((-η : ℝ) : ℂ) * I).im| ≤ Real.pi / 2 - 2 / ω from
      (show |((x : ℂ) + ((-η : ℝ) : ℂ) * I).im| < Real.pi / 2 - 2 / ω from hEdgeIn).le)
  have hRel := norm_div_fourierKernel_le_of_strip_error hd.1 hC₀ hω₂ K₀ hk hK hHolSmall hPerSmall hEdge
  let hJ' : JansonRenewalInput := markovRenewalInput_of_scalar hJ
  let f := fun x => (renewalBalanceProfile M (canonicalPoissonDSTData M) hJ' x : ℂ)
  let L := fun x : ℝ => canonicalBalanceLinear M d (x : ℂ)
  let g := PosMarkov.fourierKernel ((k : ℝ) * ω)
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hf : Continuous f := Complex.continuous_ofReal.comp
    (M.continuous_profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M) hJ').2.1
      (renewal_profiles_from_janson M (canonicalPoissonDSTData M) hJ').1)
  obtain ⟨hL, hLcoeff⟩ := canonicalBalanceLinear_fourier M hJ hd hω₁ hk
  have hEq : fourierCoeffOn hd.1 (fun x : ℝ => E (x : ℂ)) (k : ℤ) =
      renewalBalanceFourierCoeff M (canonicalPoissonDSTData M) hJ' hd.1 k -
        g * leadingHarmonicFactor M d (canonicalMarkMean M) k := by
    have hReal' : (fun x : ℝ => E (x : ℂ)) = fun x => f x - (canonicalBalanceBase M : ℂ) - L x :=
      funext hReal
    have hFSub : Continuous (fun x => f x - (canonicalBalanceBase M : ℂ)) := hf.sub continuous_const
    have hL' : Continuous L := hL
    have hLCoeff : fourierCoeffOn hd.1 L (k : ℤ) = g * leadingHarmonicFactor M d (canonicalMarkMean M) k :=
      hLcoeff
    rw [hReal', fourierCoeffOn_sub_on_Icc hd.1 _ hFSub.continuousOn hL'.continuousOn,
      fourierCoeffOn_sub_const hd.1 hk' hf, hLCoeff]
    rfl
  have hg : g ≠ 0 := PosMarkov.fourierKernel_ne_zero
    (mul_pos (by exact_mod_cast (by omega : 0 < k)) hω').ne'
  rw [hEq] at hRel
  have hDivide : (renewalBalanceFourierCoeff M (canonicalPoissonDSTData M) hJ' hd.1 k -
      g * leadingHarmonicFactor M d (canonicalMarkMean M) k) / g =
      renewalBalanceFourierCoeff M (canonicalPoissonDSTData M) hJ' hd.1 k / g -
        leadingHarmonicFactor M d (canonicalMarkMean M) k := by field_simp [hg]
  change ‖(renewalBalanceFourierCoeff M (canonicalPoissonDSTData M) hJ' hd.1 k -
    g * leadingHarmonicFactor M d (canonicalMarkMean M) k) / g‖ ≤ C / Real.sqrt ω at hRel
  rw [hDivide] at hRel
  exact hRel

/-- Theorem 2 for the actual canonical renewal balance profile. On a
compact positive family the stated relative harmonic lower bound holds
for every sufficiently small lattice span. Only finitely many lattice
sources in the family have constant balance. -/
theorem theorem_markov_lz78_small_span {s : ℕ} (K : Set (PosMarkov s)) (hK : IsCompact (PosMarkov.P '' K))
    (hJ : JansonScalarRenewalInput) :
    (∃ (d₀ : ℝ) (K₀ : ℕ), 0 < d₀ ∧
      ∀ M ∈ K, ∀ d : ℝ, ∀ hd : M.IsLattice d, d < d₀ →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ K₀ ∧
          (1 / 2 : ℝ) * ‖PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))‖ ≤
            ‖renewalBalanceFourierCoeff M (canonicalPoissonDSTData M) (markovRenewalInput_of_scalar hJ) hd.1 k‖) ∧
    {M ∈ K | (∃ d, M.IsLattice d) ∧
      (∃ c, ∀ x, renewalBalanceProfile M (canonicalPoissonDSTData M) (markovRenewalInput_of_scalar hJ) x = c)}.Finite := by
  obtain ⟨e₀, he₀, hFloor⟩ := PosMarkov.exists_uniform_eps_of_isCompact hK
  let e := min e₀ 1
  have he : 0 < e := lt_min he₀ zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  have hFloor' (M : PosMarkov s) (hM : M ∈ K) : e ≤ M.eps := (min_le_left _ _).trans (hFloor M hM)
  obtain ⟨W, hW⟩ := PosMarkov.exists_uniform_fourier_weight_bound s he
  refine renewalBalance_small_span_of_eventual_strip_bound K he hFloor' canonicalPoissonDSTData
    (markovRenewalInput_of_scalar hJ) W (fun M hM => hW M (hFloor' M hM)) canonicalMarkMean
    (fun M _ => (canonicalMarkMean_prob_floor M hJ).1)
    (fun M _ => (canonicalMarkMean_prob_floor M hJ).2) (fun K₀ => ?_)
  obtain ⟨δ, C, hδ, hC, hRel⟩ := canonicalBalance_eventual_relative_strip (s := s) he he₁ K₀
  exact ⟨δ, C, hδ, hC, fun M hM d hd hsmall k hk hK₀ => hRel M (hFloor' M hM) hJ hd hsmall k hk hK₀⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
