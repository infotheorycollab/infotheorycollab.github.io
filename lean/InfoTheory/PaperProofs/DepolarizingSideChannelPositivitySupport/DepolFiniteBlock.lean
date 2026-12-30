import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedFiniteBlockRecovery
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DepolPairedEigenstate
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DepolProductKraus
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.QuarterClonerDegrading
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockZeroQ
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BlocklengthLimit

/-! The concrete zero-coherent-information interval and blocklength obstruction. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open Filter Topology
open scoped Matrix

/-- Coherent information on the full n-qubit input, using the product of the
canonical Pauli Kraus dilations. -/
noncomputable def depolBlockCoherentInfo (n : ℕ) (p : ℝ)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : ℝ :=
  let K := tensorKraus (n := n) (fun _ => depolKraus p)
  coherentInfoNat (krausLinear K) (krausComplement K) ρ

/-- The paired hypotheses at the quarter-noise channel yield the explicit
zero interval, with the maximum attained over all n-qubit density states. -/
theorem thm_finite_block_depol_zero_coherentInfo {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 ≤ p)
    (hδ₀ : 0 ≤ 1 / 4 - p) (hδ : 1 / 4 - p ≤ deltaZeroN n)
    (hJunge : JungeCptpRecoveryInput (tensorKraus (n := n) (fun _ => quarterClonerKraus))) :
    IsGreatest {c : ℝ | ∃ ρ, IsDensityMatrix ρ ∧ depolBlockCoherentInfo n p ρ = c} 0 := by
  let K := tensorKraus (n := n) (fun _ => quarterClonerKraus)
  let L := tensorKraus (n := n) (fun _ => depolKraus p)
  let N := depolLinear (1 / 4)
  let M := depolLinear p
  let D := tensorLinear (n := n) (fun _ => forgetCloner)
  have hp₁ : p ≤ 1 := by linarith
  have hK : krausLinear K = tensorLinear (fun _ => N) := by
    dsimp [K]
    rw [← tensorLinear_eq_tensorKraus]
    simp only [quarterCloner_receiver, N]
  have hL : krausLinear L = tensorLinear (fun _ => M) := krausLinear_depol_product hp hp₁
  have hNtp : ∀ X, (N X).trace = X.trace := depolApply_trace _
  have hMtp : ∀ X, (M X).trace = X.trace := depolApply_trace _
  have hβ : 0 < (1 / 3 : ℝ) := by norm_num
  have hβ1 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have hD : HasKrausForm D :=
    tensorLinear_hasKrausForm _ (fun _ => forgetCloner_hasKrausForm)
  have hDtp : ∀ X, (D X).trace = X.trace :=
    tensorLinear_trace_preserving _ (fun _ => forgetCloner_trace)
  have hRecovery ρ (hρ : IsDensityMatrix ρ) :
      Nonempty (JungeCptpRecoveryHyp (krausLinear K) (krausComplement K) ρ) :=
    finite_block_reference_recovery N hNtp K hK hβ depolLinear_quarter_cp_floor
      D hD hDtp (quarterCloner_product_degraded_environment n) hJunge ρ hρ
  have hShift : relativeChoiNorm N M = 4 * (1 / 4 - p) := by
    simpa [N, M, sub_sub_cancel] using depol_relativeChoiNorm_quarter hδ₀
  have hThreshold : relativeChoiNorm N M ≤
      ((1 / 5 : ℝ) ^ n * (1 / 3 : ℝ) ^ n / (2 * (1 + (1 / 5 : ℝ) ^ n))) /
        (4 * (n : ℝ) ^ 2 * Real.log (2 * (Fintype.card (Fin 2) : ℝ) / (1 / 3))) := by
    rw [hShift]
    have h := thm_finite_block_depol_interval hn hδ₀ hδ
    dsimp only at h
    norm_num [one_div] at h ⊢
    exact h
  exact thm_finite_block_zero_Q1_chi_perturbation hn N M
    (depolLinear_hasKrausForm (by norm_num) (by norm_num)) (depolLinear_hasKrausForm hp hp₁)
    hNtp hMtp K L hK hL hβ hβ1 (by positivity) (by positivity)
    depolLinear_quarter_cp_floor (depolTensor_quarter_paired_state K hK)
    (fun ρ hρ => (hRecovery ρ hρ).some.toJungeUniversalRecoveryHyp) hThreshold

/-- Positive coherent information forces blocklength to grow at least at
the stated logarithmic rate along any sequence approaching the boundary. -/
theorem thm_finite_block_depol_positive_log_liminf {n : ℕ → ℕ} {p : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hp₀ : ∀ k, 0 ≤ p k) (hp₁ : ∀ k, p k ≤ 1 / 4)
    (hLim : Tendsto p atTop (𝓝 (1 / 4)))
    (ρ : ∀ k, Matrix (Fin (n k) → Fin 2) (Fin (n k) → Fin 2) ℂ)
    (hρ : ∀ k, IsDensityMatrix (ρ k))
    (hPositive : ∀ k, 0 < depolBlockCoherentInfo (n k) (p k) (ρ k))
    (hJunge : ∀ k, JungeCptpRecoveryInput (tensorKraus (n := n k) (fun _ => quarterClonerKraus))) :
    ((1 / Real.log 15 : ℝ) : EReal) ≤
      liminf (fun k => (((n k : ℝ) / Real.log (1 / (1 / 4 - p k)) : ℝ) : EReal)) atTop ∧
      (0.36926937 : ℝ) < 1 / Real.log 15 := by
  have hOutside (k : ℕ) : deltaZeroN (n k) < 1 / 4 - p k := by
    by_contra! hInside
    have hδ₀ : 0 ≤ 1 / 4 - p k := sub_nonneg.mpr (hp₁ k)
    have hMaximum := thm_finite_block_depol_zero_coherentInfo (hn k) (hp₀ k) hδ₀ hInside (hJunge k)
    exact (not_le_of_gt (hPositive k)) (hMaximum.2 ⟨ρ k, hρ k, rfl⟩)
  have hδLim : Tendsto (fun k => 1 / 4 - p k) atTop (𝓝[>] 0) := by
    rw [nhdsWithin]
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun k => ?_)⟩
    · simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hLim
    · have hn₀ : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast (hn k : 0 < n k)
      have hlog : 0 < Real.log 12 := Real.log_pos (by norm_num)
      have hRadius : 0 ≤ deltaZeroN (n k) := by unfold deltaZeroN; positivity
      exact hRadius.trans_lt (hOutside k)
  exact ⟨thm_finite_block_depol_log_liminf hn hδLim hOutside, inv_log_fifteen_gt⟩

run_cmd do
  for result in #[``thm_finite_block_depol_zero_coherentInfo,
      ``thm_finite_block_depol_positive_log_liminf] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
