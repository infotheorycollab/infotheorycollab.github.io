import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecoveryProbability
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaBetaRatio
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DeterminantTails
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gaussian fourth moment and expected norm-guarded loss in real phase retrieval. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule Set
open scoped RealInnerProductSpace ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Fourth moment of the norm of the standard real Gaussian signal. -/
theorem stdGaussian_real_norm_fourth_moment {d : ℕ} (hd : 1 ≤ d) :
    let E := EuclideanSpace ℝ (Fin d)
    ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 4) ∂(stdGaussian E) = ENNReal.ofReal (d * ((d : ℝ) + 2)) := by
  intro E
  let a : ℝ := d / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hLaw : (stdGaussian E).map (fun x : E => ‖x‖ ^ 2) = gammaMeasure a (1 / 2) := by
    simpa [E, a] using stdGaussian_map_norm_sq (E := E) (by simpa [E] using hd)
  have hMoment := lintegral_rpow_neg_gammaMeasure (a := a) (r := 1 / 2) (s := -2) ha
    (by norm_num) (by linarith)
  have hMoment' : ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂(gammaMeasure a (1 / 2)) =
      ENNReal.ofReal (4 * Real.Gamma (a + 2) / Real.Gamma a) := by
    have ht (u : ℝ) : u ^ (-(-2 : ℝ)) = u ^ (2 : ℕ) := by
      rw [neg_neg]
      exact Real.rpow_natCast u 2
    have hr : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    simpa only [ht, hr, sub_neg_eq_add] using hMoment
  rw [← hLaw, lintegral_map (by fun_prop) (by fun_prop)] at hMoment'
  have hg : 4 * Real.Gamma (a + 2) / Real.Gamma a = d * ((d : ℝ) + 2) := by
    rw [show a + 2 = a + 1 + 1 by ring, Real.Gamma_add_one (by positivity : a + 1 ≠ 0),
      Real.Gamma_add_one ha.ne']
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
    dsimp [a]
    ring
  rw [hg] at hMoment'
  simpa only [← pow_mul] using hMoment'

/-- Gaussian squared norm is square integrable. -/
theorem stdGaussian_real_norm_sq_memLp {d : ℕ} (hd : 1 ≤ d) :
    let E := EuclideanSpace ℝ (Fin d)
    MemLp (fun x : E => ‖x‖ ^ 2) 2 (stdGaussian E) := by
  intro E
  have hm : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by filter_upwards with x using sq_nonneg (‖x‖ ^ 2))]
  simp_rw [← pow_mul]
  rw [stdGaussian_real_norm_fourth_moment hd]
  exact ENNReal.ofReal_lt_top


set_option maxHeartbeats 1300000 in
/-- Norm-guarded loss integrates to the good-case error plus a square-root failure term. -/
theorem real_recovery_integrated_loss_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    (x xhat : Ω → EuclideanSpace ℝ (Fin d)) (hx : AEMeasurable x μ) (hxhat : AEMeasurable xhat μ)
    (bad : Set Ω) (e : ℝ)
    (hgood : ∀ ω ∉ bad, min (‖xhat ω - x ω‖ ^ 2) (‖xhat ω + x ω‖ ^ 2) ≤ e ^ 2)
    (hguard : ∀ ω, ‖xhat ω‖ ≤ 3 * Real.sqrt d)
    (hQ : MemLp (fun ω => ‖x ω‖ ^ 2) 2 μ)
    (hQ' : ∫ ω, (‖x ω‖ ^ 2) ^ 2 ∂μ ≤ d * ((d : ℝ) + 2)) :
    ∫ ω, min (‖xhat ω - x ω‖ ^ 2) (‖xhat ω + x ω‖ ^ 2) / (d : ℝ) ∂μ ≤
      e ^ 2 / (d : ℝ) + 26 * Real.sqrt (μ.real bad) := by
  classical
  let Q (ω : Ω) := ‖x ω‖ ^ 2
  let H (ω : Ω) := 18 * (d : ℝ) + 2 * Q ω
  let B := toMeasurable μ bad
  let J : Ω → ℝ := B.indicator 1
  let L (ω : Ω) := min (‖xhat ω - x ω‖ ^ 2) (‖xhat ω + x ω‖ ^ 2)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdPos : (0 : ℝ) < d := by positivity
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hJ : MemLp J 2 μ := memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
  have hH : MemLp H 2 μ := (memLp_const (18 * (d : ℝ))).add (hQ.const_mul 2)
  have hJH : Integrable (fun ω => J ω * H ω) μ := by
    have h : (fun ω => J ω * H ω) = B.indicator H := by
      funext ω
      by_cases hω : ω ∈ B <;> simp [J, hω]
    rw [h]
    exact (hH.integrable (by norm_num)).indicator hB
  have hLn (ω : Ω) : 0 ≤ L ω := le_min (sq_nonneg _) (sq_nonneg _)
  have hLH (ω : Ω) : L ω ≤ H ω := by
    have hxhat : ‖xhat ω‖ ^ 2 ≤ 9 * (d : ℝ) := by
      calc
        _ ≤ (3 * Real.sqrt d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hguard ω) 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt hdPos.le]; ring
    have henergy (v : EuclideanSpace ℝ (Fin d)) : realEnergy v.ofLp = ‖v‖ ^ 2 :=
      (norm_toLp_sq_eq_realEnergy v.ofLp).symm
    have hbound := norm_guard_loss_le (WithLp.ofLp (x ω)) (WithLp.ofLp (xhat ω))
      (by rwa [henergy])
    have hadd : (xhat ω + x ω).ofLp = (xhat ω).ofLp + (x ω).ofLp := rfl
    have hsub : (xhat ω - x ω).ofLp = (xhat ω).ofLp - (x ω).ofLp := rfl
    rw [← hadd, ← hsub, henergy, henergy, henergy] at hbound
    exact hbound
  have hLh (ω : Ω) : L ω ≤ e ^ 2 + J ω * H ω := by
    by_cases hω : ω ∈ B
    · simp only [J, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
      linarith [hLH ω, sq_nonneg e]
    · simp only [J, Set.indicator_of_notMem hω, zero_mul, add_zero]
      exact hgood ω (fun hb => hω (subset_toMeasurable μ bad hb))
  have hL : (∫ ω, L ω ∂μ) ≤ e ^ 2 + ∫ ω, J ω * H ω ∂μ := by
    have hUpInt : Integrable (fun ω => e ^ 2 + J ω * H ω) μ := (integrable_const _).add hJH
    have hLm : AEMeasurable L μ := ((hxhat.sub hx).norm.pow_const 2).min ((hxhat.add hx).norm.pow_const 2)
    have hLi : Integrable L μ := hUpInt.mono' hLm.aestronglyMeasurable
      (ae_of_all μ fun ω => by simpa only [Real.norm_of_nonneg (hLn ω)] using hLh ω)
    have h := integral_mono hLi hUpInt hLh
    simpa only [Pi.add_apply, integral_add (integrable_const _) hJH, integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul] using h
  have hJpow : ∫ ω, (J ω)^2 ∂μ = μ.real bad := by
    have h : (fun ω => (J ω)^2) = J := by
      funext ω
      by_cases hω : ω ∈ B <;> simp [J, hω]
    rw [h]
    simp [J, B, Measure.real]
  have hHpow : (∫ ω, (H ω)^2 ∂μ) ≤ 672 * (d : ℝ)^2 := by
    have hUp (ω : Ω) : (H ω)^2 ≤ 648 * (d : ℝ)^2 + 8 * Q ω ^ 2 := by
      dsimp [H]
      nlinarith only [sq_nonneg (18 * (d : ℝ) - 2 * Q ω)]
    have hQint : Integrable (fun ω => Q ω ^ 2) μ := hQ.integrable_sq
    calc
      _ ≤ ∫ ω, 648 * (d : ℝ)^2 + 8 * Q ω ^ 2 ∂μ :=
        integral_mono hH.integrable_sq ((integrable_const _).add (hQint.const_mul _)) hUp
      _ = 648 * (d : ℝ)^2 + 8 * ∫ ω, Q ω ^ 2 ∂μ := by
        rw [integral_add (integrable_const _) (hQint.const_mul _), integral_const, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul 8 (fun ω => Q ω ^ 2)]
      _ ≤ _ := by
        have hmul : (d : ℝ) * ((d : ℝ) + 2) ≤ 3 * (d : ℝ)^2 := by nlinarith
        nlinarith only [hQ'.trans hmul]
  have hJHbound : (∫ ω, J ω * H ω ∂μ) ≤ 26 * (d : ℝ) * Real.sqrt (μ.real bad) := by
    have hTwo : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
    have hjnon : 0 ≤ᵐ[μ] J := ae_of_all μ fun ω => by
      by_cases hω : ω ∈ B <;> simp [J, hω]
    have hhnon : 0 ≤ᵐ[μ] H := ae_of_all μ fun ω => by dsimp [H,Q]; positivity
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hTwo hjnon hhnon
      (show MemLp J (ENNReal.ofReal (2 : ℝ)) μ by exact_mod_cast hJ)
      (show MemLp H (ENNReal.ofReal (2 : ℝ)) μ by exact_mod_cast hH)
    have hpow (v : ℝ) : v ^ (2 : ℝ) = v ^ (2 : ℕ) := Real.rpow_natCast v 2
    simp only [hpow, hJpow, ← Real.sqrt_eq_rpow] at h
    have hsq : Real.sqrt (∫ ω, H ω ^ 2 ∂μ) ≤ 26 * (d : ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, hHpow.trans (by nlinarith only [sq_nonneg (d : ℝ)])⟩
    exact h.trans (by rw [mul_comm (26 * (d : ℝ))]; exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
  change (∫ ω, L ω / (d : ℝ) ∂μ) ≤ _
  rw [integral_div]
  apply (div_le_iff₀ hdPos).mpr
  calc
    _ ≤ e ^ 2 + 26 * (d : ℝ) * Real.sqrt (μ.real bad) := hL.trans (add_le_add_right hJHbound _)
    _ = _ := by field_simp


/-- Expected normalized loss for a Gaussian signal, using the real recovery probability bound. -/
theorem real_gaussian_recovery_mse_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x xhat : Ω → EuclideanSpace ℝ (Fin d)) (hx : Measurable x) (hxhat : AEMeasurable xhat μ)
    (hxLaw : μ.map x = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (bad : Set Ω) {δ : ℝ} (hbad : μ bad ≤ ENNReal.ofReal (101 / (m : ℝ)))
    (hgood : ∀ ω ∉ bad, min ‖xhat ω - x ω‖ ‖xhat ω + x ω‖ ≤ 10 * (m : ℝ)^6 * δ)
    (hguard : ∀ ω, ‖xhat ω‖ ≤ 3 * Real.sqrt d) :
    ∫ ω, min (‖xhat ω - x ω‖ ^ 2) (‖xhat ω + x ω‖ ^ 2) / (d : ℝ) ∂μ ≤
      100 * (m : ℝ)^12 * δ^2 / (d : ℝ) + 26 * Real.sqrt (101 / (m : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hxP : MeasurePreserving x μ (stdGaussian E) := ⟨hx, hxLaw⟩
  have hp : MemLp (fun ω => ‖x ω‖ ^ 2) 2 μ :=
    (stdGaussian_real_norm_sq_memLp hd).comp_measurePreserving hxP
  have hmom : (∫ ω, (‖x ω‖ ^ 2) ^ 2 ∂μ) ≤ d * ((d : ℝ) + 2) := by
    let f (v : E) := ‖v‖ ^ 4
    have hf : Measurable f := by dsimp [f]; fun_prop
    rw [show (fun ω => (‖x ω‖ ^ 2) ^ 2) = f ∘ x from funext (fun ω => by dsimp [f]; ring)]
    change (∫ ω, f (x ω) ∂μ) ≤ _
    rw [← integral_map (μ := μ) hx.aemeasurable hf.aestronglyMeasurable, hxLaw,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => by dsimp [f]; positivity) hf.aestronglyMeasurable,
      stdGaussian_real_norm_fourth_moment hd, ENNReal.toReal_ofReal (by positivity)]
  have hgoodSquared ω (hω : ω ∉ bad) :
      min (‖xhat ω - x ω‖ ^ 2) (‖xhat ω + x ω‖ ^ 2) ≤ (10 * (m : ℝ)^6 * δ)^2 := by
    rcases le_total ‖xhat ω - x ω‖ ‖xhat ω + x ω‖ with h | h
    · exact (min_le_left _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (by simpa [min_eq_left h] using hgood ω hω) 2)
    · exact (min_le_right _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (by simpa [min_eq_right h] using hgood ω hω) 2)
  have hμR : μ.real bad ≤ 101 / (m : ℝ) := by
    rw [Measure.real_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 101 / (m : ℝ))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  calc
    _ ≤ (10 * (m : ℝ)^6 * δ)^2 / (d : ℝ) + 26 * Real.sqrt (μ.real bad) :=
      real_recovery_integrated_loss_bound μ hd x xhat hx.aemeasurable hxhat bad _ hgoodSquared hguard hp hmom
    _ = 100 * (m : ℝ)^12 * δ^2 / (d : ℝ) + 26 * Real.sqrt (μ.real bad) := by
      rw [show (10 * (m : ℝ)^6 * δ)^2 = 100 * (m : ℝ)^12 * δ^2 by ring]
    _ ≤ _ := by gcongr


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
