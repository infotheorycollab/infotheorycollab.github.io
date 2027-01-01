import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecoveryOperational
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecoveryMSE
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Rat.Encodable

/-! Joint real Gaussian sign and loss bounds under the finite-precision solver contract. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule Set Matrix
open scoped RealInnerProductSpace ENNReal Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Real dyadic estimate with the overflow, rank, sign, and norm guards. -/
noncomputable def guardedRealRecoveryEstimate {m d : ℕ} (B : ℕ)
    (Ahat : Matrix (Fin m) (Fin d) ℝ) (yhat : Fin m → ℝ) (u : Fin m → ℤ) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  let raw := WithLp.toLp 2 (dyadicAmplitude B 1 d • (realPinv Ahat *ᵥ
    fun i => (realIntegerSigns u i : ℝ) * dyadicAmplitude B d (yhat i)))
  exact if (∃ i j, (m : ℝ)^2 < |Ahat i j|) ∨ (∃ i, (m : ℝ)^5 < |yhat i|) ∨
      (Ahatᵀ * Ahat).det = 0 ∨ (∃ i, u i = 0) ∨ 3 * Real.sqrt d < ‖raw‖ then 0 else raw

theorem guardedRealRecoveryEstimate_norm_le {m d : ℕ} (B : ℕ)
    (Ahat : Matrix (Fin m) (Fin d) ℝ) (yhat : Fin m → ℝ) (u : Fin m → ℤ) :
    ‖guardedRealRecoveryEstimate B Ahat yhat u‖ ≤ 3 * Real.sqrt d := by
  unfold guardedRealRecoveryEstimate
  dsimp only
  split_ifs with h
  · rw [norm_zero]
    positivity
  · exact le_of_not_gt (fun h' => h (Or.inr (Or.inr (Or.inr (Or.inr h')))))

set_option maxHeartbeats 2000000 in
/-- Sign success and expected error of the Gaussian dyadic estimator under an approximate SVP contract. -/
theorem real_gaussian_dyadic_recovery_bounds {n k B : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ n + 1)
    {N F : ℝ} (hN : 1 ≤ N) (hF : 1 ≤ F)
    (hprec : ((2 : ℝ)^B)⁻¹ ≤ (N * ((n + k + 1 : ℕ) : ℝ)^30)⁻¹)
    (hsize : ((n + k + 1 : ℕ) : ℝ) ^ (10 * (n + k + 1)) *
      (2 * F * Real.sqrt (n + k + 1 : ℕ)) ^ (n + k) ≤ N ^ k) :
    let d := n + 1
    let m := n + k + 1
    let E := EuclideanSpace ℝ (Fin d)
    let S := E × (Fin m → E)
    let P := (stdGaussian E).prod (Measure.pi fun _ : Fin m => stdGaussian E)
    let z (p : S) := (Real.sqrt d)⁻¹ • realSensingMap p.2 p.1
    let y (p : S) (i : Fin m) := (d : ℝ) * (z p i)^2
    let δ := ((2 : ℝ)^B)⁻¹
    ∀ (Ahat : S → Matrix (Fin m) (Fin d) ℝ) (yhat : S → Fin m → ℝ) (u : S → Fin m → ℤ),
      let xhat (p : S) := guardedRealRecoveryEstimate B (Ahat p) (yhat p) (u p)
      AEMeasurable xhat P →
      (∀ p i j, |Ahat p i j - p.2 i j| ≤ δ) →
      (∀ p i, |yhat p i - y p i| ≤ δ) →
      (∀ p, let Pt := realNullProjector (Ahat p)
        let Dt := diagonal (fun i => dyadicAmplitude B d (yhat p i))
        u p ≠ 0 ∧ ∀ w : Fin m → ℤ, w ≠ 0 →
          Real.sqrt (realLatticeEnergy Pt Dt N (fun i => (u p i : ℝ))) ≤
            F * Real.sqrt (realLatticeEnergy Pt Dt N (fun i => (w i : ℝ)))) →
      P {p : S | ¬ ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ i, u p i ≠ 0) ∧
        (∀ i, (realIntegerSigns (u p) i : ℝ) = τ * (realMeasurementSigns (z p) i : ℝ)) ∧
        ‖xhat p - τ • p.1‖ ≤ 10 * (m : ℝ)^6 * δ} ≤ ENNReal.ofReal (101 / (m : ℝ)) ∧
      (∫ p : S, min (‖xhat p - p.1‖^2) (‖xhat p + p.1‖^2) / (d : ℝ) ∂P) ≤
        100 * (m : ℝ)^12 * δ^2 / (d : ℝ) + 26 * Real.sqrt (101 / (m : ℝ)) := by
  classical
  intro d m E S P z y δ Ahat yhat u xhat hMeas hA hY hSolver
  let T := 2 * F * Real.sqrt m
  let V (p : S) := (realSensingMap p.2).toLinearMap.range
  let G := {p : S |
    (Real.sqrt d / 2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 * Real.sqrt d) ∧
    (∀ i, ((m : ℝ)^2)⁻¹ ≤ |z p i| ∧ |z p i| ≤ m) ∧
    (∀ (i : Fin m) (j : Fin d), |p.2 i j| ≤ m) ∧
    (∀ w : E, ‖w‖ = 1 → ((m : ℝ)^3)⁻¹ ≤ ‖realSensingMap p.2 w‖)}
  let C := {p : S | ∃ w : Fin m → ℤ,
    (∀ c : ℤ, w ≠ c • realMeasurementSigns (z p)) ∧
    ‖WithLp.toLp 2 (fun i => (w i : ℝ))‖ ≤ T ∧
    ‖(V p)ᗮ.starProjection (WithLp.toLp 2 (fun i => |z p i| * (w i : ℝ)))‖ ≤ 2 * T / N}
  let L := Gᶜ ∪ C
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hdm : d ≤ m := by dsimp [d,m]; omega
  have hT : 1 ≤ T := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hroot : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmR
    dsimp [T]
    nlinarith only [mul_le_mul hF hroot (by norm_num) (by positivity)]
  have hProb : P L ≤ ENNReal.ofReal (101 / (m : ℝ)) :=
    real_recovery_good_event_tail hn hk hkd hT (by linarith) hsize
  have hPointwise (p : S) (hp : p ∉ L) :
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ i, u p i ≠ 0) ∧
        (∀ i, (realIntegerSigns (u p) i : ℝ) = τ * (realMeasurementSigns (z p) i : ℝ)) ∧
        ‖xhat p - τ • p.1‖ ≤ 10 * (m : ℝ)^6 * δ := by
    have hpG : p ∈ G := by_contra fun h => hp (Or.inl h)
    have hpC : p ∉ C := fun h => hp (Or.inr h)
    have hExclude w (hw : ‖WithLp.toLp 2 (fun i => (w i : ℝ))‖ ≤ T)
        (hP : ‖(V p)ᗮ.starProjection (WithLp.toLp 2 (fun i => |z p i| * (w i : ℝ)))‖ ≤ 2 * T / N) :
        ∃ c : ℤ, w = c • realMeasurementSigns (z p) := by
      by_contra h
      push Not at h
      exact hpC ⟨w, h, hw, hP⟩
    have hs : realMeasurementSigns (z p) ≠ 0 := by
      intro h
      let i : Fin m := ⟨0, by omega⟩
      have H : realMeasurementSigns (z p) i = 0 := congrFun h i
      rcases realMeasurementSigns_eq (z p) i with hi | hi <;> omega
    obtain ⟨hentry, hreads, hrank, hu0, τ, hτ, hsig, herr, hnorm⟩ :=
      real_recovery_dyadic_solver_output_correct hm hd hdm p.2 p.1 (Ahat p) (yhat p) (u p)
        hN hF hprec hpG.1.2 hpG.2.2.2 hpG.2.2.1 (hSolver p).1
        (hA p) (hY p) hpG.2.1 hExclude ((hSolver p).2 _ hs)
    have hraw : xhat p = WithLp.toLp 2 (dyadicAmplitude B 1 d • (realPinv (Ahat p) *ᵥ
        fun i => (realIntegerSigns (u p) i : ℝ) * dyadicAmplitude B d (yhat p i))) := by
      have hguard : ¬ ((∃ i j, (m : ℝ)^2 < |Ahat p i j|) ∨
          (∃ i, (m : ℝ)^5 < |yhat p i|) ∨ ((Ahat p)ᵀ * Ahat p).det = 0 ∨
          (∃ i, u p i = 0) ∨ 3 * Real.sqrt d <
            ‖WithLp.toLp 2 (dyadicAmplitude B 1 d • (realPinv (Ahat p) *ᵥ
              fun i => (realIntegerSigns (u p) i : ℝ) * dyadicAmplitude B d (yhat p i)))‖) := by
        rintro (⟨i,j,hij⟩ | ⟨i,hi⟩ | hdet | ⟨i,hi⟩ | hnrm)
        · exact (not_lt_of_ge (hentry i j)) hij
        · exact (not_lt_of_ge (hreads i)) hi
        · exact hrank.ne_zero hdet
        · exact hu0 i hi
        · exact not_lt_of_ge hnorm hnrm
      exact ite_eq_right hguard
    exact ⟨τ, hτ, hu0, hsig, by simpa only [hraw] using herr⟩
  refine ⟨(measure_mono ?_).trans hProb, ?_⟩
  · intro p hp
    by_contra h
    exact hp (hPointwise p h)
  have hpLaw : P.map (Prod.fst : S → E) = stdGaussian E := by
    exact (measurePreserving_fst (μ := stdGaussian E)
      (ν := Measure.pi fun _ : Fin m => stdGaussian E)).map_eq
  apply real_gaussian_recovery_mse_bound P hd (by omega : 1 ≤ m) Prod.fst xhat measurable_fst hMeas
    hpLaw L hProb _ (fun p => guardedRealRecoveryEstimate_norm_le B (Ahat p) (yhat p) (u p))
  intro p hp
  obtain ⟨τ, hτ, _, _, hErr⟩ := hPointwise p hp
  rcases hτ with rfl | rfl
  · exact (min_le_left _ _).trans (by simpa only [one_smul] using hErr)
  · exact (min_le_right _ _).trans (by simpa only [neg_smul, one_smul, sub_neg_eq_add] using hErr)



/-- The manuscript's bit budget implies the precision required by the dyadic estimator. -/
theorem real_recovery_precision_from_ceiling {m B : ℕ} (hm : 1 ≤ m) {N : ℝ} (hN : 0 < N)
    (hB : ⌈Real.logb 2 N + 30 * Real.logb 2 (m : ℝ)⌉₊ ≤ B) :
    ((2 : ℝ)^B)⁻¹ ≤ (N * (m : ℝ)^30)⁻¹ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h : Real.logb 2 N + 30 * Real.logb 2 (m : ℝ) ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hB)
  have hrpow : (m : ℝ)^(30 : ℝ) = (m : ℝ)^(30 : ℕ) := Real.rpow_natCast _ 30
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hmR, hrpow, ← Real.logb_mul hN.ne' (by positivity)] at h
  have H := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (show 0 < N * (m : ℝ)^30 by positivity)).mp h
  rw [Real.rpow_natCast] at H
  exact inv_anti₀ (by positivity) H

/-- Raising the prescribed lattice scale to the surplus dimension yields the shell hypothesis. -/
theorem real_recovery_lattice_scale_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {T N : ℝ} (hT : 1 ≤ T)
    (hN : (m : ℝ)^((10 * (m : ℝ)) / k) * T^(((m - 1 : ℕ) : ℝ) / k) ≤ N) :
    (m : ℝ)^(10*m) * T^(m-1) ≤ N^k := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht : 0 < T := by linarith
  have H := pow_le_pow_left₀ (by positivity) hN k
  rw [mul_pow, ← Real.rpow_mul_natCast hmR.le, ← Real.rpow_mul_natCast ht.le,
    div_mul_cancel₀ _ hkR.ne', div_mul_cancel₀ _ hkR.ne',
    ← Nat.cast_ofNat, ← Nat.cast_mul, Real.rpow_natCast, Real.rpow_natCast] at H
  exact H

/-- The expected error bound has an explicit inverse-square-root envelope. -/
theorem real_recovery_dyadic_mse_rate {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((m : ℝ)^30)⁻¹) :
    100 * (m : ℝ)^12 * δ^2 / (d : ℝ) + 26 * Real.sqrt (101 / (m : ℝ)) ≤
      386 * (Real.sqrt m)⁻¹ := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmpos : 0 < (m : ℝ) := by positivity
  have hδsq := pow_le_pow_left₀ hδ₀ hδ 2
  have hSqrt : Real.sqrt m ≤ (m : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hmR)
  have hUpper :
      100 * (m : ℝ)^12 * δ^2 / (d : ℝ) ≤ 100 * (Real.sqrt m)⁻¹ := by
    calc
      _ ≤ 100 * (m : ℝ)^12 * (((m : ℝ)^30)⁻¹)^2 :=
        (div_le_self (by positivity) hdR).trans
          (mul_le_mul_of_nonneg_left hδsq (by positivity))
      _ = 100 * ((m : ℝ)^48)⁻¹ := by field_simp
      _ ≤ _ := by
        have hmPow : (m : ℝ) ≤ (m : ℝ)^48 := by
          simpa only [pow_one] using pow_le_pow_right₀ hmR (show 1 ≤ (48 : ℕ) by omega)
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hSqrt.trans hmPow)) (by norm_num)
  have hTail : 26 * Real.sqrt (101 / (m : ℝ)) ≤ 286 * (Real.sqrt m)⁻¹ := by
    rw [Real.sqrt_div (by norm_num), div_eq_mul_inv]
    have h101 : Real.sqrt (101 : ℝ) ≤ 11 := (Real.sqrt_le_iff).mpr (by norm_num)
    calc
      _ ≤ 26 * (11 * (Real.sqrt m)⁻¹) := by gcongr
      _ = _ := by ring
  linarith

/-- Every deterministic decoder acting on measurable rational input is measurable. -/
theorem guardedRealRecoveryEstimate_rational_measurable {Ω : Type*} [MeasurableSpace Ω]
    {m d : ℕ} (B : ℕ) (observe : Ω → Matrix (Fin m) (Fin d) ℚ × (Fin m → ℚ))
    (hobs : Measurable observe)
    (solve : (Matrix (Fin m) (Fin d) ℚ × (Fin m → ℚ)) → Fin m → ℤ) :
    Measurable (fun x => guardedRealRecoveryEstimate B ((observe x).1.map (fun q => (q : ℝ)))
      (fun i => ((observe x).2 i : ℝ)) (solve (observe x))) := by
  let f (o : Matrix (Fin m) (Fin d) ℚ × (Fin m → ℚ)) :=
    guardedRealRecoveryEstimate B (o.1.map (fun q => (q : ℝ))) (fun i => (o.2 i : ℝ)) (solve o)
  let _ : Countable (Matrix (Fin m) (Fin d) ℚ) := inferInstanceAs (Countable (Fin m → Fin d → ℚ))
  exact (measurable_of_countable f).comp hobs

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
