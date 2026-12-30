import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathRewards
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierDerivativeLimit
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ProfileFourier

/-! The normalized Poisson profile and its rescaled second derivative
are linked by the Fourier multiplier on their actual lattice limits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem tendstoUniformlyOn_periodic_translates {u f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hf : Function.Periodic f d) (h : Tendsto (fun x => u x - f x) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun (n : ℕ) x => u (x + (n : ℝ) * d)) f atTop (Icc 0 d) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h ε hε)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  filter_upwards [hn.eventually_ge_atTop R] with n hn x hx
  have hε' := hR (x + (n : ℝ) * d) (by linarith [hx.1])
  rw [hf.nat_mul n x, dist_zero_right, Real.norm_eq_abs] at hε'
  rw [dist_comm, Real.dist_eq]
  exact hε'

private theorem normalizedPoisson_hasDerivAt {F : ℝ → ℝ} (hF : Differentiable ℝ F) (x : ℝ) :
    HasDerivAt (fun t => F (Real.exp t) / Real.exp t)
      (deriv F (Real.exp x) - F (Real.exp x) / Real.exp x) x := by
  have hPos := (Real.exp_pos x).ne'
  convert (((hF (Real.exp x)).hasDerivAt.comp x (Real.hasDerivAt_exp x)).div
    (Real.hasDerivAt_exp x) hPos) using 1
  · funext y
    rfl
  · simp only [Function.comp_apply]
    field_simp [hPos]

/-- A constant shift has no effect on a nonzero interval harmonic. -/
theorem fourierCoeffOn_sub_const {d : ℝ} (hd : 0 < d) {k : ℤ} (hk : k ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (c : ℂ) :
    fourierCoeffOn hd (fun x => f x - c) k = fourierCoeffOn hd f k := by
  have hchar : Continuous (fun x : ℝ => fourier (-k) (x : AddCircle d)) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' d)
  rw [fourierCoeffOn_zero_eq_integral hd (fun x => f x - c)]
  simp_rw [mul_sub]
  have hInt := intervalIntegral.integral_sub (μ := volume) ((hchar.mul hf).intervalIntegrable 0 d)
    ((hchar.mul (continuous_const : Continuous (fun _ : ℝ => c))).intervalIntegrable 0 d)
  simp only [Pi.mul_apply] at hInt
  rw [hInt, smul_sub,
    ← fourierCoeffOn_zero_eq_integral hd f,
    ← fourierCoeffOn_zero_eq_integral hd (fun _ => c),
    fourierCoeffOn_const_eq_zero hd c hk, sub_zero]

/-- If the actual normalized Poisson solution approaches a periodic depth
or mark profile after subtracting its linear baseline, that profile's
harmonics recover the rescaled-second-derivative renewal harmonics. -/
theorem dstLogProfile_fourier_multiplier {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z))
    (hJ : JansonRenewalInput) (i : Fin s) {d : ℝ} (hd : M.IsLattice d) {k : ℤ} (hk : k ≠ 0)
    (slope : ℝ) (f : ℝ → ℝ) (hf : Function.Periodic f d)
    (hlim : Tendsto (fun x => F i (Real.exp x) / Real.exp x - slope * x - f x) atTop (𝓝 0)) :
    let u : ℝ := 2 * Real.pi * (k : ℝ) / d
    fourierCoeffOn hd.1 (fun x => (latticeRenewalLimit M d (dstDerivativeReward F) i x : ℂ)) k =
      (Complex.I * (u : ℂ)) * (1 + Complex.I * (u : ℂ)) *
        fourierCoeffOn hd.1 (fun x => (f x : ℂ)) k := by
  intro freq
  let N := fun x => F i (Real.exp x) / Real.exp x
  let fBase := fun x => N x - slope * x
  let f₁ := fun x => deriv (F i) (Real.exp x) - N x
  let g := latticeRenewalLimit M d (dstDerivativeReward F) i
  let gBase := fun x => dstLogSecondDeriv F i x - slope
  let gTarget := fun x => g x - slope
  have hSmooth : ContDiff ℝ ⊤ (F i) := (hF i).contDiff
  have hN (x : ℝ) : HasDerivAt N (f₁ x) x := normalizedPoisson_hasDerivAt (hSmooth.differentiable (by simp)) x
  have h₁ (x : ℝ) : HasDerivAt fBase (f₁ x - slope) x := by
    change HasDerivAt (N - fun y : ℝ => slope * y) (f₁ x - slope) x
    simpa only [id_eq, mul_one] using (hN x).sub ((hasDerivAt_id x).const_mul slope)
  have h₂ (x : ℝ) : HasDerivAt (fun y => f₁ y - slope) (dstLogSecondDeriv F i x - f₁ x) x := by
    have hSmoothDeriv : ContDiff ℝ ⊤ (deriv (F i)) := (hF i).deriv.contDiff
    have hA : Differentiable ℝ (deriv (F i)) := hSmoothDeriv.differentiable (by simp)
    have hB := (hA (Real.exp x)).hasDerivAt.comp x (Real.hasDerivAt_exp x)
    have hCD : deriv (deriv (F i)) = iteratedDeriv 2 (F i) := by
      rw [show 2 = 1 + (1 : ℕ) by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hCD] at hB
    convert (hB.sub (hN x)).sub_const slope using 1 <;> (try funext y) <;>
      (try simp only [f₁, dstLogSecondDeriv, Function.comp_apply, Pi.sub_apply]) <;> ring
  have h₂c : Continuous (fun x => dstLogSecondDeriv F i x - f₁ x) := by
    have hNcont : Continuous N := continuous_iff_continuousAt.2 fun x => (hN x).continuousAt
    have hf₁ : Continuous f₁ := ((hF i).deriv.continuous.comp Real.continuous_exp).sub hNcont
    have hC : Continuous (iteratedDeriv 2 (F i)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hF i).iterated_deriv 2).continuous
    exact ((Real.continuous_exp).mul (hC.comp Real.continuous_exp)).sub hf₁
  have hg : Function.Periodic gTarget d := fun x =>
    congrArg (fun y : ℝ => y - slope) (latticeRenewalLimit_periodic M d (dstDerivativeReward F) i x)
  have hlimG : Tendsto (fun x => gBase x - gTarget x) atTop (𝓝 0) := by
    refine (dstLogSecondDeriv_tendsto_lattice M F a b hF hrec hJ hd i).congr fun x => ?_
    dsimp only [gBase, gTarget, g]
    ring
  have hU := Complex.isometry_ofReal.uniformContinuous.comp_tendstoUniformlyOn
    (tendstoUniformlyOn_periodic_translates hd.1 hf hlim)
  have hV := Complex.isometry_ofReal.uniformContinuous.comp_tendstoUniformlyOn
    (tendstoUniformlyOn_periodic_translates hd.1 hg hlimG)
  let translate := fun (n : ℕ) (x : ℝ) => x + (n : ℝ) * d
  have hEnd (n : ℕ) : translate n d = translate (n + 1) 0 := by dsimp only [translate]; push_cast; ring
  have hDerivAt₁ (n : ℕ) (x : ℝ) : HasDerivAt (fun y => (fBase (translate n y) : ℂ))
      ((f₁ (translate n x) - slope : ℝ) : ℂ) x := by
    have h := (h₁ (translate n x)).comp x ((hasDerivAt_id x).add_const ((n : ℝ) * d))
    simpa only [Function.comp_def, translate, mul_one] using h.ofReal_comp
  have hDerivAt₂ (n : ℕ) (x : ℝ) : HasDerivAt (fun y => ((f₁ (translate n y) - slope : ℝ) : ℂ))
      ((dstLogSecondDeriv F i (translate n x) - f₁ (translate n x) : ℝ) : ℂ) x := by
    have h := (h₂ (translate n x)).comp x ((hasDerivAt_id x).add_const ((n : ℝ) * d))
    simpa only [Function.comp_def, translate, mul_one] using h.ofReal_comp
  have hEq := fourierCoeffOn_second_add_first_of_uniform hd.1 hk hDerivAt₁ hDerivAt₂
    (fun n => Complex.continuous_ofReal.comp (h₂c.comp (continuous_id.add continuous_const)))
    (G := fun n x => (gBase (translate n x) : ℂ))
    (fun n x => by dsimp only [gBase]; push_cast; ring)
    (fun n => congrArg (fun x => (fBase x : ℂ)) (hEnd n))
    (fun n => congrArg (fun x => ((f₁ x - slope : ℝ) : ℂ)) (hEnd n)) hU hV
  have hC := ((hJ M (dstDerivativeReward F) (dstDerivativeReward_exp_decay M F a b hF hrec)).2 d hd).1 i
  have hFour : fourierCoeffOn hd.1 (fun x => (gTarget x : ℂ)) k =
      fourierCoeffOn hd.1 (fun x => (g x : ℂ)) k := by
    simp only [gTarget, Complex.ofReal_sub]
    exact fourierCoeffOn_sub_const hd.1 hk (Complex.continuous_ofReal.comp hC) (slope : ℂ)
  change fourierCoeffOn hd.1 (fun x => (gTarget x : ℂ)) k =
    (Complex.I * (freq : ℂ)) * (1 + Complex.I * (freq : ℂ)) *
      fourierCoeffOn hd.1 (fun x => (f x : ℂ)) k at hEq
  rwa [hFour] at hEq

end InfoTheory.PaperProofs.MarkovLz78Oscillations
