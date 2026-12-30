import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedReward
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser

/-!
# Fourier integrals of the actual lattice renewal profiles

Unfolds the period integrals into whole-line transforms of the renewal rewards.
-/

noncomputable section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Fourier coefficients distribute over a finite sum of continuous profiles. -/
theorem fourierCoeffOn_finsetSum {ι : Type*} {d : ℝ} (hd : 0 < d)
    (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ j ∈ S, ContinuousOn (f j) (Icc 0 d)) (k : ℤ) :
    fourierCoeffOn hd (fun x => ∑ j ∈ S, f j x) k =
      ∑ j ∈ S, fourierCoeffOn hd (f j) k := by
  have hchar : Continuous (fun x : ℝ => fourier (-k) (x : AddCircle d)) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' d)
  have hint (j : ι) (hj : j ∈ S) :
      IntervalIntegrable (fun x => fourier (-k) (x : AddCircle d) * f j x) volume 0 d :=
    (hchar.continuousOn.mul (hf j hj)).intervalIntegrable_of_Icc hd.le
  simp_rw [fourierCoeffOn_zero_eq_integral hd, Finset.mul_sum,
    intervalIntegral.integral_finsetSum hint, Finset.smul_sum]

/-- Exact unfolding of a lattice renewal coefficient into its reward transforms.
This holds before substituting the digital-search-tree exponential series. -/
theorem fourierCoeffOn_latticeRenewalLimit {s : ℕ}
    (M : PosMarkov s) (f : Fin s → ℝ → ℝ) (hf : IsExpDecayReward f)
    {d : ℝ} (hd : 0 < d) (i : Fin s) (k : ℤ) :
    fourierCoeffOn hd (fun x => (latticeRenewalLimit M d f i x : ℂ)) k =
      ((1 / M.entropyRate : ℝ) : ℂ) *
        ∑ j, (M.pi j : ℂ) *
          (fourier k ((M.potential i - M.potential j : ℝ) : AddCircle d) *
            ∫ x : ℝ, fourier (-k) (x : AddCircle d) * (f j x : ℂ)) := by
  obtain ⟨hcont, C, c, hC, hc, hbound⟩ := hf
  let F (j : Fin s) (x : ℝ) : ℂ :=
    ∑' l : ℤ, (f j (x + (M.potential i - M.potential j) + (l : ℝ) * d) : ℂ)
  have hfun (x : ℝ) :
      (latticeRenewalLimit M d f i x : ℂ) =
        ((d / M.entropyRate : ℝ) : ℂ) * ∑ j, (M.pi j : ℂ) * F j x := by
    unfold latticeRenewalLimit F
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_tsum, ← add_sub_assoc]
  have hF (j : Fin s) : ContinuousOn (F j) (Icc 0 d) := by
    simp only [F, ← Complex.ofReal_tsum]
    exact Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_periodization_exp_decay (hcont j) hC hc (hbound j) hd _) (fun _ _ => mem_univ _)
  have hF_coeff (j : Fin s) :
      fourierCoeffOn hd (F j) k =
        (1 / d : ℝ) • (fourier k ((M.potential i - M.potential j : ℝ) : AddCircle d) *
          ∫ x : ℝ, fourier (-k) (x : AddCircle d) * (f j x : ℂ)) :=
    fourierCoeffOn_periodization_add (integrable_exp_decay (hcont j) hc (hbound j)).ofReal hd _ k
  let G (j : Fin s) (x : ℝ) : ℂ := (M.pi j : ℂ) * F j x
  have hG : ∀ j ∈ Finset.univ, ContinuousOn (G j) (Icc 0 d) :=
    fun j _ => continuousOn_const.mul (hF j)
  rw [funext hfun]
  change fourierCoeffOn hd (fun x => ((d / M.entropyRate : ℝ) : ℂ) * ∑ j, G j x) k = _
  rw [fourierCoeffOn.const_mul, fourierCoeffOn_finsetSum hd Finset.univ G hG]
  simp_rw [G, fourierCoeffOn.const_mul, hF_coeff]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hh' : (M.entropyRate : ℂ) ≠ 0 := by exact_mod_cast M.entropyRate_pos.ne'
  field_simp [hd', hh']

private theorem isLattice_not_isNonlattice {s : ℕ} {M : PosMarkov s} {d : ℝ}
    (hd : M.IsLattice d) : ¬ M.IsNonlattice := by
  intro h
  obtain ⟨x, hxM, hx⟩ := h.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hd.1)
  change x ∈ M.cycleCostGroup at hxM
  rw [hd.2] at hxM
  obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hxM
  rw [mem_Ioo, zsmul_eq_mul] at hx
  have hlo : (0 : ℝ) < l := by nlinarith [hx.1, hd.1]
  have hhi : (l : ℝ) < 1 := by
    by_contra! hge
    linarith [hx.2, mul_le_mul_of_nonneg_right hge hd.1.le]
  have hlo' : 0 < l := by exact_mod_cast hlo
  have hhi' : l < 1 := by exact_mod_cast hhi
  omega

/-- Unfold the mark profile at the supplied lattice span. -/
theorem renewalProfileT_lattice {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    {d : ℝ} (hd : M.IsLattice d) (i j : Fin s) (x : ℝ) :
    renewalProfileT M D i x j = latticeRenewalLimit M d (rewardG M D.uG j) i x := by
  classical
  have hnl := isLattice_not_isNonlattice hd
  have hex : ∃ p : ℝ, M.IsLattice p := ⟨d, hd⟩
  let p := Classical.choose hex
  have hp : M.IsLattice p := Classical.choose_spec hex
  have hpd : p = d := lattice_span_unique hp.1 hd.1 (hp.2.symm.trans hd.2)
  simp [renewalProfileT, hnl, ← hpd, p]

/-- The average of a lattice renewal limit over one period is the
nonlattice renewal constant for the same reward. -/
theorem latticeRenewalLimit_mean {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (hf : IsExpDecayReward f) {d : ℝ} (hd : 0 < d) (i : Fin s) :
    (∫ x in (0 : ℝ)..d, latticeRenewalLimit M d f i x) / d = nonlatticeRenewalLimit M f := by
  have h := fourierCoeffOn_latticeRenewalLimit M f hf hd i 0
  rw [fourierCoeffOn_zero_eq_integral hd] at h
  simp only [neg_zero, fourier_zero, one_mul, integral_complex_ofReal] at h
  have hc := congrArg Complex.re h
  simp only [Complex.real_smul, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re] at hc
  simpa [nonlatticeRenewalLimit, div_eq_mul_inv, mul_comm] using hc

/-- Unfold the depth profile at the supplied lattice span. -/
theorem renewalProfileA_lattice {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    {d : ℝ} (hd : M.IsLattice d) (i : Fin s) (x : ℝ) :
    renewalProfileA M D i x = M.fundCol i + latticeRenewalLimit M d (rewardF M D.uF) i x := by
  classical
  have hnl := isLattice_not_isNonlattice hd
  have hex : ∃ p : ℝ, M.IsLattice p := ⟨d, hd⟩
  let p := Classical.choose hex
  have hp : M.IsLattice p := Classical.choose_spec hex
  have hpd : p = d := lattice_span_unique hp.1 hd.1 (hp.2.symm.trans hd.2)
  simp [renewalProfileA, hnl, ← hpd, p]

/-- The depth mean is the nonlattice renewal constant plus the
starting-letter term in the baseline. -/
theorem renewalProfileA_mean_lattice {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    (hJ : JansonRenewalInput) {d : ℝ} (hd : M.IsLattice d) (i : Fin s) :
    (∫ x in (0 : ℝ)..d, renewalProfileA M D i x) / d =
      M.fundCol i + nonlatticeRenewalLimit M (rewardF M D.uF) := by
  have hc := ((hJ M (rewardF M D.uF) D.rewardF_decay).2 d hd).1 i
  simp_rw [renewalProfileA_lattice M D hd]
  have hi : IntervalIntegrable (fun _ : ℝ => M.fundCol i) volume 0 d := intervalIntegrable_const
  rw [intervalIntegral.integral_add hi (hc.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
    add_div, smul_eq_mul, latticeRenewalLimit_mean M _ D.rewardF_decay hd.1 i]
  congr 1
  field_simp [hd.1.ne']

/-- The mark mean is independent of the starting letter and equals the
nonlattice renewal constant even when the profile oscillates. -/
theorem renewalProfileT_mean_lattice {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    {d : ℝ} (hd : M.IsLattice d) (i j : Fin s) :
    (∫ x in (0 : ℝ)..d, renewalProfileT M D i x j) / d =
      nonlatticeRenewalLimit M (rewardG M D.uG j) := by
  simp_rw [renewalProfileT_lattice M D hd]
  exact latticeRenewalLimit_mean M _ (D.rewardG_decay j) hd.1 i

/-- Product of transition probabilities along a finite list of successive states. -/
def transitionPathProduct {s : ℕ} (M : PosMarkov s) (i : Fin s) : List (Fin s) → ℝ
  | [] => 1
  | j :: tail => M.P i j * transitionPathProduct M j tail

private theorem transitionPathProduct_pos {s : ℕ} (M : PosMarkov s) (i : Fin s)
    (path : List (Fin s)) : 0 < transitionPathProduct M i path := by
  induction path generalizing i with
  | nil => exact one_pos
  | cons j tail ih => exact mul_pos (M.pos i j) (ih j)

/-- In the lattice case, the logarithm of a path probability modulo the span
depends only on its initial and final states. -/
theorem transitionPathProduct_log_mod_period {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : M.IsLattice d) (i : Fin s) (path : List (Fin s)) :
    ((Real.log (transitionPathProduct M i path) : ℝ) : AddCircle d) =
      ((M.potential i - M.potential (path.foldl (fun _ j => j) i) : ℝ) : AddCircle d) := by
  induction path generalizing i with
  | nil => simp [transitionPathProduct]
  | cons j tail ih =>
    obtain ⟨m, hm⟩ := M.exists_int_cost_eq_potential_diff hd i j
    have he : ((Real.log (M.P i j) : ℝ) : AddCircle d) =
        ((M.potential i - M.potential j : ℝ) : AddCircle d) := by
      have hlog : Real.log (M.P i j) =
          M.potential i - M.potential j + (-m) • d := by
        simp only [PosMarkov.cost] at hm
        rw [zsmul_eq_mul, Int.cast_neg, neg_mul]
        linarith
      rw [hlog, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
    simp only [transitionPathProduct, List.foldl_cons]
    rw [Real.log_mul (M.pos i j).ne' (transitionPathProduct_pos M j tail).ne',
      AddCircle.coe_add, he, ih, ← AddCircle.coe_add]
    congr 1
    ring

/-- The whole-line Fourier phase of a lattice path cancels against its
initial-state phase and leaves the terminal-state phase. -/
theorem fourier_transitionPathProduct {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : M.IsLattice d) (i : Fin s) (path : List (Fin s)) (k : ℤ) :
    fourier (-k) (M.potential i : AddCircle d) *
      fourier k ((Real.log (transitionPathProduct M i path) : ℝ) : AddCircle d) =
      fourier (-k) (M.potential (path.foldl (fun _ j => j) i) : AddCircle d) := by
  rw [transitionPathProduct_log_mod_period M hd]
  rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add]
  congr 2
  rw [AddCircle.coe_sub, zsmul_sub, neg_zsmul, neg_zsmul]
  abel

/-- The first-derivative multiplier when the function agrees at the endpoints. -/
theorem fourierCoeffOn_deriv_periodic {d : ℝ} (hd : 0 < d) {k : ℤ} (hk : k ≠ 0)
    {f f' : ℝ → ℂ} (hderiv : ∀ x ∈ Icc 0 d, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 d) (hperiod : f d = f 0) :
    fourierCoeffOn hd f' k =
      (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) * fourierCoeffOn hd f k := by
  have h := fourierCoeffOn_of_hasDerivAt hd hk
    (fun x hx => hderiv x (by simpa only [uIcc_of_le hd.le] using hx)) hint
  simp only [hperiod, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at h
  rw [h]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp [hd', hk', hp', Complex.I_ne_zero]

/-- The multipliers for the first and second derivatives combine into the
denominator of the gamma kernel at every nonzero harmonic. -/
theorem fourierCoeffOn_second_add_first {d : ℝ} (hd : 0 < d) {k : ℤ} (hk : k ≠ 0)
    {f f' f'' : ℝ → ℂ}
    (hderiv : ∀ x ∈ Icc 0 d, HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Icc 0 d, HasDerivAt f' (f'' x) x)
    (hint : IntervalIntegrable f' volume 0 d) (hint' : IntervalIntegrable f'' volume 0 d)
    (hperiod : f d = f 0) (hperiod' : f' d = f' 0) :
    let u : ℝ := 2 * Real.pi * (k : ℝ) / d
    fourierCoeffOn hd f'' k + fourierCoeffOn hd f' k =
      (Complex.I * (u : ℂ)) * (1 + Complex.I * (u : ℂ)) * fourierCoeffOn hd f k := by
  rw [fourierCoeffOn_deriv_periodic hd hk hderiv' hint' hperiod',
    fourierCoeffOn_deriv_periodic hd hk hderiv hint hperiod]
  dsimp only
  push_cast
  ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
