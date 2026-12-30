import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurveComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryPosteriorMean
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryPosteriorScore
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianWidthScore

/-! # Uniform comparison of the Poisson and Gaussian fixed-weight width derivatives -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma binary_width_score_coefficients {A a b t : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (hb : 2 * A + 2 ≤ b) (ht : |t| ≤ a) :
    let h := twoPointAlpha (b ^ 2) (2 * b * a + a ^ 2) / 2
    let s := b + a / 2 + t / 2
    let R := b + a
    let u := s ^ 2
    (u / R) * (2 * h ^ 2) ≤ 4 * A ^ 2 / b ∧
      |u / R * h - a| ≤ 4 * A ^ 2 / b ∧ |(u - R ^ 2) / R - (t - a)| ≤ A ^ 2 / b := by
  intro h s R u
  have hA : 0 ≤ A := ha.le.trans haA
  have hb' : 0 < b := by linarith
  have hR₀ : b ≤ R := by unfold R; linarith
  have hR : 0 < R := hb'.trans_le hR₀
  have hR₁ : R ≤ 2 * b := by unfold R; linarith
  obtain ⟨hh₀, hh₁, hbs, hs₂, hsh, _⟩ := centered_poisson_binary_testing_coefficients ha haA hb ht
  have hsR : s ≤ R := by unfold s R; linarith [(abs_le.mp ht).2]
  have hs : 0 < s := hb'.trans_le hbs
  have hRs : R - s ≤ A := by unfold s R; linarith [(abs_le.mp ht).1]
  have hu₀ : 0 ≤ u := sq_nonneg s
  have huR : u / R ≤ R := by
    apply (div_le_iff₀ hR).2
    rw [← pow_two]
    exact pow_le_pow_left₀ hs.le hsR 2
  have hw : s * h ≤ 2 * A := calc
    _ ≤ (2 * b) * (A / b) := mul_le_mul hs₂ hh₁ hh₀ (by positivity)
    _ = _ := by field_simp [hb'.ne']
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (2 * b) * (2 * (A / b) ^ 2) :=
        mul_le_mul (huR.trans hR₁) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hh₀ hh₁ 2) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by field_simp [hb'.ne'] <;> ring
  · have he : u / R * h - a = (s * h - a) - (s * h * ((R - s) / R)) := by
      unfold u
      field_simp [hR.ne']
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    have hstep : |s * h * ((R - s) / R)| ≤ 2 * A ^ 2 / b := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hs.le hh₀)
        (div_nonneg (sub_nonneg.mpr hsR) hR.le))]
      calc
        _ ≤ (2 * A) * (A / R) := mul_le_mul hw (div_le_div_of_nonneg_right hRs hR.le)
          (div_nonneg (sub_nonneg.mpr hsR) hR.le) (by positivity)
        _ ≤ (2 * A) * (A / b) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hA hb' hR₀) (by positivity)
        _ = _ := by ring
    exact (add_le_add hsh hstep).trans_eq (by ring)
  · have he : (u - R ^ 2) / R - (t - a) = (R - s) ^ 2 / R := by
      unfold u s R
      field_simp [hR.ne']
      ring
    rw [he, abs_of_nonneg (div_nonneg (sq_nonneg _) hR.le)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hsR) hRs 2) hR.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg A) hb' hR₀)

/-- Near the optimized endpoint weight, the derivative in width at a fixed
testing coordinate converges uniformly at rate (b⁻¹). -/
theorem centered_poisson_binary_width_derivative_comparison {a₀ A D : ℝ}
    (ha₀ : 0 < a₀) (haA : a₀ ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b p t : ℝ}, a ∈ Icc a₀ A → 2 * A + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b → |t| ≤ a →
      let d := fun x y => poissonKL ((b + x / 2 + y / 2) ^ 2)
        (twoPointQ (b ^ 2) (2 * b * x + x ^ 2) p)
      |deriv (fun x => d x t) a - deriv (fun x => symBinaryGaussDiv x t) a| ≤ C / b := by
  have hA := ha₀.le.trans haA
  obtain ⟨C₁, C₀, hC₁, _, hCurve⟩ := centered_poisson_binary_curve_comparison ha₀ haA hD
  obtain ⟨L, hL, hGauss⟩ := centered_poisson_binary_sech_test_transfer hA hD
  let C := (32 * A ^ 3 + A * C₁ + L) / a₀
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun {a b p t} ha hb hp hnear ht => ?_⟩
  intro d
  let P := 2 * b * a + a ^ 2
  let r := b + a / 2
  let u := (r + t / 2) ^ 2
  let ψ := centeredPoissonHalfLogOdds r a
  let w := fun n => ψ n + Real.log (p / (1 - p)) / 2
  let K := ∑' n, poissonPmf u n * Real.tanh (w n)
  let V := ∑' n, poissonPmf u n * (Real.cosh (w n))⁻¹ ^ 2
  let f := d a
  let R := b + a
  let h := twoPointAlpha (b ^ 2) P / 2
  let S := ∑' n, poissonPmf u n *
    (2 * poissonBinaryUpperPosterior (b ^ 2) P p n * ((n : ℝ) - R ^ 2) / R)
  let G := deriv (fun x => symBinaryGaussDiv x t) a
  have hb' : 0 < b := by linarith
  have ha' : 0 < a := ha₀.trans_le ha.1
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have hR : 0 < R := add_pos hb' ha'
  have hu : 0 ≤ u := sq_nonneg _
  have hP : 0 ≤ P := by unfold P; positivity
  have hpos : 0 < b + (a + t) / 2 := by linarith [(abs_le.mp ht).1]
  have haxt (x y : ℝ) : b + (x + y) / 2 = b + x / 2 + y / 2 := by ring
  have hWidth := (centeredPoissonBinaryDiv_hasDerivAt_width hb' ha' hp₀ hp₁ hpos).deriv
  simp_rw [haxt] at hWidth
  have hw₁ : deriv (fun x => d x t) a = deriv f t - S := by
    convert hWidth using 2
  obtain ⟨herr, hcoef₁, hcoef₂⟩ := binary_width_score_coefficients ha' ha.2 hb ht
  have hscore := poisson_binary_posterior_score_expansion (sq_pos_of_pos hb') hP hu hR hp₀ hp₁
  have hwEq (n : ℕ) : (-P + twoPointAlpha (b ^ 2) P * (n : ℝ) +
      Real.log (p / (1 - p))) / 2 = w n := by
    have he := centeredPoissonHalfLogOdds_eq_binaryAlpha ha'.le hb' n
    change 0 - P + twoPointAlpha (b ^ 2) P * (n : ℝ) = 2 * ψ n at he
    rw [zero_sub] at he
    rw [he]
    unfold w
    ring
  dsimp only at hscore
  simp_rw [hwEq] at hscore
  have hT := poisson_sum_abs_le_const hu (F := fun n => Real.tanh (w n))
    (fun n => (Real.abs_tanh_lt_one (w n)).le)
  have hV := poisson_sum_abs_le_const hu (F := fun n => (Real.cosh (w n))⁻¹ ^ 2) (C := 1)
    (fun n => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
        (inv_le_one_of_one_le₀ (Real.one_le_cosh _)))
  have hSsum : (∑' n, poissonPmf u n * (1 + Real.tanh (w n))) = 1 + K := by
    simp_rw [mul_add, mul_one]
    rw [Summable.tsum_add (poissonPmf_hasSum_one hu).summable hT.1, (poissonPmf_hasSum_one hu).tsum_eq]
  rw [hSsum] at hscore
  change |S - (u / R * h * V + (u - R ^ 2) / R * (1 + K))| ≤ (u / R) * (2 * h ^ 2) at hscore
  have hscore' : |S - (a * V + (t - a) * (1 + K))| ≤ 10 * A ^ 2 / b := by
    have h₁ : |(u / R * h - a) * V| ≤ 4 * A ^ 2 / b := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul hcoef₁ hV.2 (abs_nonneg _)
        (show 0 ≤ 4 * A ^ 2 / b by positivity)
    have hK : |1 + K| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith [hT.2])
    have h₂ : |((u - R ^ 2) / R - (t - a)) * (1 + K)| ≤ 2 * A ^ 2 / b := by
      rw [abs_mul]
      exact (mul_le_mul hcoef₂ hK (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [show S - (a * V + (t - a) * (1 + K)) =
      (S - (u / R * h * V + (u - R ^ 2) / R * (1 + K))) +
        ((u / R * h - a) * V + ((u - R ^ 2) / R - (t - a)) * (1 + K)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (hscore.trans herr)
      ((abs_add_le _ _).trans (add_le_add h₁ h₂)))).trans_eq (by ring)
  have hMean := centered_poisson_binary_posterior_mean_estimate ha' ha.2 hb hp₀ hp₁ ht
  change |a * K - (t - deriv f t)| ≤ 11 * A ^ 2 / b at hMean
  have hE : |a * (deriv f t - S) - (a ^ 2 - t * (t - deriv f t) - a ^ 2 * V)| ≤
      32 * A ^ 3 / b := by
    have he : a * (deriv f t - S) - (a ^ 2 - t * (t - deriv f t) - a ^ 2 * V) =
        (a - t) * (a * K - (t - deriv f t)) - a * (S - (a * V + (t - a) * (1 + K))) := by ring
    rw [he]
    refine ((abs_sub _ _).trans ?_).trans_eq (show
      (2 * A) * (11 * A ^ 2 / b) + A * (10 * A ^ 2 / b) = 32 * A ^ 3 / b by ring)
    rw [abs_mul, abs_mul, abs_of_pos ha', abs_of_nonneg (sub_nonneg.mpr (abs_le.mp ht).2)]
    exact add_le_add (mul_le_mul (by linarith [(abs_le.mp ht).1, ha.2]) hMean (abs_nonneg _) (by positivity))
      (mul_le_mul ha.2 hscore' (abs_nonneg _) hA)
  have hG : a * G = a ^ 2 - t * (t - deriv (symBinaryGaussDiv a) t) -
      (1 - deriv (deriv (symBinaryGaussDiv a)) t) := symBinaryGaussDiv_scaled_width_deriv_eq a t
  have hC₁' : |deriv f t - deriv (symBinaryGaussDiv a) t| ≤ C₁ / b :=
    (hCurve ha hb hp hnear t (abs_le.mp ht)).1
  have hVC := hGauss ⟨ha'.le, ha.2⟩ hb hp hnear (ht.trans ha.2)
  change |(∑' n, poissonPmf u n * (a ^ 2 * (Real.cosh (w n))⁻¹ ^ 2)) -
    gaussSmooth (fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2) 1 t| ≤ L / b at hVC
  have hV_eq : (∑' n, poissonPmf u n * (a ^ 2 * (Real.cosh (w n))⁻¹ ^ 2)) = a ^ 2 * V := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by ring
  rw [hV_eq] at hVC
  have hV' : |a ^ 2 * V - (1 - deriv (deriv (symBinaryGaussDiv a)) t)| ≤ L / b := by
    rw [symBinaryGaussDiv_second_deriv_eq, sub_sub_cancel]
    exact hVC
  have hF : |(a ^ 2 - t * (t - deriv f t) - a ^ 2 * V) - a * G| ≤
      (A * C₁ + L) / b := by
    rw [hG, show (a ^ 2 - t * (t - deriv f t) - a ^ 2 * V) -
      (a ^ 2 - t * (t - deriv (symBinaryGaussDiv a) t) -
        (1 - deriv (deriv (symBinaryGaussDiv a)) t)) =
        t * (deriv f t - deriv (symBinaryGaussDiv a) t) -
          (a ^ 2 * V - (1 - deriv (deriv (symBinaryGaussDiv a)) t)) by ring]
    refine ((abs_sub _ _).trans ?_).trans_eq (show A * (C₁ / b) + L / b = (A * C₁ + L) / b by ring)
    rw [abs_mul]
    exact add_le_add (mul_le_mul (ht.trans ha.2) hC₁' (abs_nonneg _) hA) hV'
  have hfinal : |a * (deriv f t - S) - a * G| ≤ (32 * A ^ 3 + A * C₁ + L) / b := by
    refine ((abs_sub_le _ (a ^ 2 - t * (t - deriv f t) - a ^ 2 * V) _).trans
      (add_le_add hE hF)).trans_eq (by ring)
  rw [← mul_sub, abs_mul, abs_of_pos ha'] at hfinal
  rw [hw₁]
  change |deriv f t - S - G| ≤ C / b
  calc
    _ ≤ ((32 * A ^ 3 + A * C₁ + L) / b) / a :=
      (le_div_iff₀ ha').2 (by simpa only [mul_comm] using hfinal)
    _ ≤ ((32 * A ^ 3 + A * C₁ + L) / b) / a₀ :=
      div_le_div_of_nonneg_left (by positivity) ha₀ ha.1
    _ = _ := by unfold C; ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_width_derivative_comparison
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
