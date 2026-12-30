import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TrialEnergy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ForecastCost
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CoefficientLower
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Bridge
open scoped ProbabilityTheory RealInnerProductSpace
variable {b : ℕ} {T a δ θ : ℝ} {u : Fin b → ℝ}
noncomputable section
open Empirical Shift Filter Topology
variable {m k : ℕ} {s : ℝ}

theorem linear_domination (hδ : 0 < δ) (hs : 0 < s) (ha : a^2 = 2/5*δ)
    (P : Space b m) (hP : ∀ i, intensity s (P i) = 1/4) (z y : Sample b) :
    ‖shifts δ s P z - shifts δ s P y‖^2 ≤ ‖a • z-a • y‖^2 + 5/8*(b*δ) := by
  rw [shifts_metric hδ.le hs,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ha,
    PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  have he : 5/8*((b:ℝ)*δ) = ∑ _ : Fin b, 5/8*δ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [hP i,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  have hx : |z i-y i| ≤ 2/5*(z i-y i)^2+5/8 := by
    nlinarith [sq_nonneg (4*|z i-y i|-5),sq_abs (z i-y i)]
  linarith [mul_le_mul_of_nonneg_left hx hδ.le]

attribute [local instance] finiteTwo
set_option maxHeartbeats 460000 in
theorem trial_alignment [NeZero b] (hδ : 0 < δ) (hδ' : δ ≤ 1/50) (hs : 0 < s)
    (P : Space b m) (hP : ∀ i, intensity s (P i) = 1/4) :
    alignment (bridge (b*δ) (clocks b δ)) id δ s P ≤ 381/800*(b*δ) := by
  let a := √(2/5*δ)
  have ha : a^2 = 2/5*δ := sq_sqrt (by positivity)
  let μ := bridge (b*δ) (clocks b δ)
  have hm := (shifts_continuous δ s P).measurable
  have hi := shifts_integrable hδ.le hs P (Z := id) (bridge_int (b*δ) (clocks b δ))
  unfold alignment hilbertInfo
  apply ciSup_le
  intro S
  have h := population_compare (μ := μ) (x := cut (basis b) S ∘ shifts δ s P) ((cut_measurable (basis b) S).comp hm)
    (show Measurable (fun z : Sample b => a • z) by fun_prop)
    (cut_integrable _ _ hm hi) (scaled_bridge_square _ _ _)
    (u := 5/8*(b*δ)) (integrable_const (0:ℝ)) (fun x y => by
      simp only [Function.comp_apply,add_zero,← cut_sub]
      exact (cut_bound _ _ _).trans (linear_domination hδ hs ha P hP x y))
  rw [integral_zero,zero_div,add_zero] at h
  apply h.trans
  have h' := scaled_info (b := b) hδ hδ' ha
  unfold μ
  linarith

theorem trial_objective [NeZero b] (hδ : 0 < δ) (hδ' : δ ≤ 1/50) (hs : 0 < s)
    (hk : 0 < k) (hm : 1 ≤ m) (hl : (k:ℝ)*s = 2) :
    ∃ ν : Prior b m, objective (b*δ) δ s (clocks b δ) ν ≤
      (1/3+381/800)*(b*δ) := by
  let P := trial b m hk
  refine ⟨⟨Measure.dirac P,inferInstance⟩,?_⟩
  have hd : divergence (Measure.dirac P) (signal δ s) = ‖signal δ s P‖^2/2 := by
    simp only [divergence,mixDensity,integral_dirac]
    exact (phi_row (signal δ s P)).2
  change divergence (Measure.dirac P) (signal δ s) + (∫ Q,
    alignment (bridge (b*δ) (clocks b δ)) id δ s Q ∂Measure.dirac P) ≤ _
  rw [hd,integral_dirac]
  have ha := trial_alignment hδ hδ' hs P (fun i => trial_intensity hk hm hl)
  have he : ‖signal δ s P‖^2 ≤ b*δ*(2/3) := trial_energy hδ.le hs hk hl
  linarith

set_option maxHeartbeats 500000 in
theorem value_upper {T : ℕ} (ht : 2 ≤ T) : value T ≤ 1/3+381/800 := by
  have ht' : 2 ≤ (T:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (T:ℝ) := by linarith
  have hδ : 0 < cell T := by unfold cell; positivity
  have hδ' : cell T ≤ 1/50 := by
    have hx : (50:ℝ) ≤ (T:ℝ)^56 :=
      le_trans (show (50:ℝ) ≤ 2^56 by norm_num) (pow_le_pow_left₀ (by norm_num) ht' _)
    unfold cell
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  have hs : 0 < lag T := by unfold lag; positivity
  have hb : 0 < cells T := by unfold cells; positivity
  haveI : NeZero (cells T) := ⟨hb.ne'⟩
  have hm : 1 ≤ width T := by
    have h : 2 ≤ (T:ℕ)^26 := ht.trans (Nat.le_self_pow (by norm_num) T)
    have := width_eq ht
    omega
  have hl : ((2*T^24:ℕ):ℝ)*lag T = 2 := by
    unfold lag
    push_cast
    field_simp
  obtain ⟨η,hη⟩ := trial_objective (b := cells T) hδ hδ' hs (by positivity) hm hl
  rw [(grid_size ht).1] at hη
  obtain ⟨ν,hν,hmin⟩ := value_attained ht
  rw [hν,div_le_iff₀ ht0]
  exact (hmin η).trans hη

theorem coefficient_upper {κ : ℝ} (h : Tendsto value atTop (𝓝 κ)) :
    κ ≤ 1/3+381/800 ∧ κ ≤ 1/3+3/(2*π) := by
  have he := le_of_tendsto h (eventually_atTop.2 ⟨2, fun _ ht => value_upper ht⟩)
  refine ⟨he,he.trans (add_le_add_right ?_ _)⟩
  rw [le_div_iff₀ (by positivity : 0 < 2*π)]
  linarith [pi_lt_d4]

end

run_cmd do
  for result in #[``linear_domination, ``trial_alignment, ``trial_objective, ``value_upper, ``coefficient_upper] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
