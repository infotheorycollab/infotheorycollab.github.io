import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Empirical

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def phi (z : ℝ) := term z - (z-1)

theorem phi_bracket {z : ℝ} (hz : 0 < z) : 0 ≤ phi z ∧ phi z ≤ (z-1)^2 := by
  obtain ⟨h1,h2⟩ := Shift.entropy_bracket hz
  unfold phi term
  constructor <;> linarith

theorem phi_error {z m : ℝ} (hz : 0 < z) (hm : 0 < m) :
    0 ≤ phi z - (phi m + log m * (z-m)) ∧
      phi z - (phi m + log m * (z-m)) ≤ (z-m)^2/m := by
  have he : phi z - (phi m + log m * (z-m)) = m*phi (z/m) := by
    unfold phi term
    rw [log_div hz.ne' hm.ne']
    field_simp
    ring
  rw [he]
  obtain ⟨h1,h2⟩ := phi_bracket (div_pos hz hm)
  exact ⟨mul_nonneg hm.le h1, (mul_le_mul_of_nonneg_left h2 hm.le).trans_eq (by field_simp)⟩

theorem phi_integrable {f : Ω → ℝ} (hp : ∀ z, 0 < f z) (hi : MemLp f 2 μ) :
    Integrable (fun z => phi (f z)) μ := by
  have h1 : MemLp (fun z => f z - 1) 2 μ := hi.sub (memLp_const _)
  have hf := hi.aemeasurable
  apply h1.integrable_sq.mono'
    ((hf.mul hf.log).sub (hf.sub aemeasurable_const)).aestronglyMeasurable
  filter_upwards with z
  change ‖phi (f z)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (phi_bracket (hp z)).1]
  exact (phi_bracket (hp z)).2

theorem mean_phi {f : Ω → ℝ} (hp : ∀ z, 0 < f z) (hi : MemLp f 2 μ) :
    let m := ∫ z, f z ∂μ
    0 ≤ (∫ z, phi (f z) ∂μ) - phi m ∧
    (∫ z, phi (f z) ∂μ) - phi m ≤ variance f μ/m := by
  let m := ∫ z, f z ∂μ
  have hu := hi.integrable (by norm_num)
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hu).mpr
    rw [show Function.support f = Set.univ by ext z; simp [Function.mem_support,(hp z).ne'],
      measure_univ]
    exact zero_lt_one
  have h1 : Integrable (fun z => f z - m) μ := hu.sub (integrable_const _)
  have h2 : MemLp (fun z => f z - m) 2 μ := hi.sub (memLp_const _)
  have hv : Integrable (fun z => phi m + log m*(f z-m)) μ :=
    (integrable_const _).add (h1.const_mul _)
  have he : ∫ z, (phi (f z) - (phi m + log m*(f z-m))) ∂μ =
      (∫ z, phi (f z) ∂μ) - phi m := by
    rw [integral_sub (phi_integrable hp hi) hv,integral_add (integrable_const _) (h1.const_mul _),
      integral_const_mul,integral_sub hu (integrable_const _),integral_const,integral_const,
      probReal_univ,one_smul,one_smul]
    unfold m
    ring
  dsimp only
  rw [← he]
  constructor
  · exact integral_nonneg (fun z => (phi_error (hp z) hm).1)
  · have hx : Integrable (fun z => phi (f z) - (phi m + log m*(f z-m))) μ :=
      (phi_integrable hp hi).sub hv
    apply (integral_mono hx (h2.integrable_sq.div_const m) (fun z => (phi_error (hp z) hm).2)).trans_eq
    rw [integral_div, variance_eq_integral hi.aemeasurable]

theorem average_phi {f : Ω → ℝ} (hp : ∀ z, 0 < f z) (hi : MemLp f 2 μ) :
    Tendsto (fun n => ∫ s, phi (average f n s) ∂law μ n) atTop
      (𝓝 (phi (∫ z, f z ∂μ))) := by
  have hn : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop
  have hl := ((tendsto_const_nhds (x := variance f μ)).div_atTop hn).div_const (∫ z, f z ∂μ)
  rw [zero_div] at hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n he
  have h := mean_phi (average_pos hp n) (average_mem hi n)
  dsimp only at h
  rw [average_integral (hi.integrable (by norm_num)),average_variance hi] at h
  rw [Real.dist_eq,abs_of_nonneg h.1]
  exact h.2.trans_lt he

run_cmd do
  for result in #[``phi_bracket, ``phi_error, ``phi_integrable, ``mean_phi, ``average_phi] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
