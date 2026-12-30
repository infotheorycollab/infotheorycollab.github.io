import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgePair
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}

noncomputable def residual (T : ℝ) (u : Fin b → ℝ) (k i : Fin b) :=
  ((T-u i)/(T-u k)) • delta k - delta i

theorem residual_cov (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) (k i j : Fin b) :
    cov[residual T u k i,delta j; twins T u] =
      (T-u i)/(T-u k) * (2*(min (u k) (u j)-u k*u j/T)) - 2*(min (u i) (u j)-u i*u j/T) := by
  have hh (p) := (gaussian_linear_map (T := T) (u := u) (delta p)).memLp_two
  change cov[fun a => (T-u i)/(T-u k) * delta k a - delta i a,delta j;twins T u] = _
  rw [covariance_fun_sub_left ((hh k).const_mul _) (hh i) (hh j),
    covariance_const_mul_left,delta_cov hT hu,delta_cov hT hu]

theorem residual_orthogonal (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) {k i j : Fin b}
    (hk : u k < T) (hi : u k ≤ u i) (hj : u j ≤ u k) :
    cov[residual T u k i,delta j;twins T u] = 0 := by
  rw [residual_cov hT hu,min_eq_right hj,min_eq_right (hj.trans hi)]
  have hp := sub_pos.mpr hk
  field_simp
  ring

theorem residual_mean (k i : Fin b) : (∫ p, residual T u k i p ∂twins T u) = 0 := by
  have hh (p) := (gaussian_linear_map (T := T) (u := u) (delta p)).integrable
  change (∫ p, (T-u i)/(T-u k) * delta k p - delta i p ∂twins T u) = 0
  rw [integral_sub ((hh k).const_mul _) (hh i),integral_const_mul,delta_mean,delta_mean]
  ring

theorem residual_var (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) {k i : Fin b}
    (hk : u k < T) (hi : u k ≤ u i) :
    Var[residual T u k i; twins T u] = 2*(u i-u k)*((T-u i)/(T-u k)) := by
  have hh (p) := (gaussian_linear_map (T := T) (u := u) (delta p)).memLp_two
  have hr := (gaussian_linear_map (T := T) (u := u) (residual T u k i)).memLp_two
  rw [← covariance_self hr.aemeasurable]
  change cov[residual T u k i,fun a => (T-u i)/(T-u k)*delta k a-delta i a; twins T u] = _
  rw [covariance_fun_sub_right hr ((hh k).const_mul _) (hh i),covariance_const_mul_right,
    residual_orthogonal hT hu hk hi le_rfl,residual_cov hT hu,min_eq_left hi,min_self]
  have hp := sub_pos.mpr hk
  field_simp
  ring

noncomputable def history (u : Fin b → ℝ) (k : Fin b) : Twins b →L[ℝ] (Fin b → ℝ) :=
  ContinuousLinearMap.pi fun j => if u j ≤ u k then delta j else 0

theorem history_eval {k j : Fin b} (h : u j ≤ u k) (p : Twins b) :
    history u k p j = delta j p := by simp [history,h]

theorem residual_indep (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) {k i : Fin b}
    (hk : u k < T) (hi : u k ≤ u i) :
    IndepFun (residual T u k i) (history u k) (twins T u) := by
  let A := ContinuousLinearMap.pi (fun _ : Unit => residual T u k i)
  have hh : HasGaussianLaw (fun p => (fun _ : Unit => residual T u k i p,
      fun j => history u k p j)) (twins T u) :=
    gaussian_linear_map (A.prod (history u k))
  have h := hh.indepFun_of_covariance_eval (by
    intro _ j
    by_cases e : u j ≤ u k
    · simp_rw [history_eval e]
      exact residual_orthogonal hT hu hk hi e
    simp [history,e,covariance])
  exact h.comp (φ := fun g : Unit → ℝ => g ()) (ψ := id) (measurable_pi_apply ()) measurable_id

run_cmd do
  for result in #[``residual_cov, ``residual_orthogonal, ``residual_mean, ``residual_var, ``history_eval, ``residual_indep] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
