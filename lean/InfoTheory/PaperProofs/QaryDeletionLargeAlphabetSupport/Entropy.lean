import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod

/-! Shannon entropy in nats of a discrete random variable on a countable
probability space, with the Gibbs and submodularity inequalities. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace InfoTheory.PaperProofs.QaryDeletion

variable {Ω Ω' A B C : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
  [MeasurableSpace Ω'] [Countable Ω'] [DiscreteMeasurableSpace Ω']
  [Countable A] [Countable B] [Countable C]

/-- Point probability of a discrete random variable. -/
def pr (μ : Measure Ω) (X : Ω → A) (a : A) : ℝ := μ.real (X ⁻¹' {a})

/-- Shannon entropy in nats, `-∑ p log p` over the values of `X`. -/
def ent (μ : Measure Ω) (X : Ω → A) : ℝ := ∑' a, negMulLog (pr μ X a)

/-- The entropy series converges. -/
def FinEnt (μ : Measure Ω) (X : Ω → A) : Prop := Summable fun a => negMulLog (pr μ X a)

/-- Surprisal of the observed value. -/
def sur (μ : Measure Ω) (X : Ω → A) (ω : Ω) : ℝ := -log (pr μ X (X ω))

section fiber
theorem lintegral_fiber (μ : Measure Ω) (X : Ω → A) (f : A → ℝ≥0∞) :
    ∫⁻ ω, f (X ω) ∂μ = ∑' a, f a * μ (X ⁻¹' {a}) := by
  letI : MeasurableSpace A := ⊤
  have hX : Measurable X := .of_discrete
  rw [← lintegral_map (μ := μ) (f := f) (g := X) .of_discrete hX, lintegral_countable']
  simp_rw [Measure.map_apply hX (MeasurableSet.singleton _)]

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A)

theorem integrable_fiber (f : A → ℝ) :
    Integrable (fun ω => f (X ω)) μ ↔ Summable fun a => pr μ X a * f a := by
  letI : MeasurableSpace A := ⊤
  have hX : Measurable X := .of_discrete
  have h1 : Integrable (fun ω => f (X ω)) μ ↔ Integrable f (μ.map X) :=
    (integrable_map_measure (g := f) (f := X) .of_discrete hX.aemeasurable).symm
  rw [h1, ← Measure.sum_smul_dirac (μ.map X), integrable_sum_dirac_iff (by
    intro i; rw [Measure.map_apply hX (.singleton _)]; exact measure_ne_top _ _),
    ← summable_abs_iff (f := fun a => pr μ X a * f a)]
  refine summable_congr fun a => ?_
  rw [Measure.map_apply hX (.singleton _), abs_mul, norm_eq_abs, pr, measureReal_def,
    abs_of_nonneg ENNReal.toReal_nonneg]

theorem integral_fiber (f : A → ℝ) :
    ∫ ω, f (X ω) ∂μ = ∑' a, pr μ X a * f a := by
  letI : MeasurableSpace A := ⊤
  have hX : Measurable X := .of_discrete
  rw [← integral_map (φ := X) (f := f) hX.aemeasurable .of_discrete]
  nth_rw 1 [← Measure.sum_smul_dirac (μ.map X)]
  rw [integral_sum_dirac (by
    intro i; rw [Measure.map_apply hX (.singleton _)]; exact measure_ne_top _ _)]
  refine tsum_congr fun a => ?_
  rw [Measure.map_apply hX (.singleton _), smul_eq_mul, pr, measureReal_def]

theorem pr_nonneg (a : A) : 0 ≤ pr μ X a := measureReal_nonneg

theorem pr_le_one (a : A) : pr μ X a ≤ 1 := measureReal_le_one

theorem ofReal_pr (a : A) : ENNReal.ofReal (pr μ X a) = μ (X ⁻¹' {a}) :=
  ofReal_measureReal (measure_ne_top _ _)

theorem ae_pr_pos : ∀ᵐ ω ∂μ, 0 < pr μ X (X ω) := by
  rw [ae_iff_of_countable]
  intro ω hω
  refine ENNReal.toReal_pos (fun h => hω ?_) (measure_ne_top _ _)
  exact measure_mono_null (by simp) h

theorem sur_nonneg (ω : Ω) : 0 ≤ sur μ X ω :=
  neg_nonneg.mpr (log_nonpos (pr_nonneg _ _ _) (pr_le_one _ _ _))

theorem finEnt_iff : FinEnt μ X ↔ Integrable (sur μ X) μ := by
  unfold sur
  rw [integrable_fiber μ X (fun a => -log (pr μ X a))]
  unfold FinEnt negMulLog
  refine summable_congr fun a => by ring

theorem ent_eq : ent μ X = ∫ ω, sur μ X ω ∂μ := by
  unfold sur
  rw [integral_fiber μ X (fun a => -log (pr μ X a))]
  unfold ent negMulLog
  refine tsum_congr fun a => by ring

theorem ent_nonneg : 0 ≤ ent μ X :=
  tsum_nonneg fun a => negMulLog_nonneg (pr_nonneg _ _ _) (pr_le_one _ _ _)

theorem ratio_bound (g : A → ℝ) (hg : ∀ a, 0 ≤ g a) (hs : ∑' a, ENNReal.ofReal (g a) ≤ 1) :
    Integrable (fun ω => g (X ω) / pr μ X (X ω)) μ ∧ ∫ ω, g (X ω) / pr μ X (X ω) ∂μ ≤ 1 := by
  have hl : ∫⁻ ω, ENNReal.ofReal (g (X ω) / pr μ X (X ω)) ∂μ ≤ 1 := by
    rw [lintegral_fiber μ X (fun a => ENNReal.ofReal (g a / pr μ X a))]
    refine (ENNReal.summable.tsum_le_tsum (fun a => ?_) ENNReal.summable).trans hs
    rw [← ofReal_pr, ← ENNReal.ofReal_mul (div_nonneg (hg a) (pr_nonneg _ _ _))]
    apply ENNReal.ofReal_le_ofReal
    rcases (pr_nonneg μ X a).eq_or_lt with h | h
    · rw [← h]; simpa using hg a
    · rw [div_mul_cancel₀ _ h.ne']
  have hn : ∀ᵐ ω ∂μ, 0 ≤ g (X ω) / pr μ X (X ω) :=
    .of_forall fun ω => div_nonneg (hg _) (pr_nonneg _ _ _)
  have hi : Integrable (fun ω => g (X ω) / pr μ X (X ω)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable .of_discrete hn).mp (hl.trans_lt (by simp)).ne
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn .of_discrete]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hl)

/-- Gibbs inequality for a subprobability test function. -/
theorem gibbs {g : A → ℝ} (hg : ∀ a, 0 ≤ g a) (hs : ∑' a, ENNReal.ofReal (g a) ≤ 1)
    (hp : ∀ a, 0 < pr μ X a → 0 < g a) (hi : Integrable (fun ω => -log (g (X ω))) μ) :
    FinEnt μ X ∧ ent μ X ≤ ∫ ω, -log (g (X ω)) ∂μ := by
  obtain ⟨h1, h2⟩ := ratio_bound μ X g hg hs
  have hb : ∀ᵐ ω ∂μ, sur μ X ω ≤ -log (g (X ω)) + (g (X ω) / pr μ X (X ω) - 1) := by
    filter_upwards [ae_pr_pos μ X] with ω h
    have := log_le_sub_one_of_pos (div_pos (hp _ h) h)
    rw [log_div (hp _ h).ne' h.ne'] at this
    unfold sur
    linarith
  have hi2 : Integrable (fun ω => -log (g (X ω)) + (g (X ω) / pr μ X (X ω) - 1)) μ :=
    hi.add (h1.sub (integrable_const 1))
  have hf : Integrable (sur μ X) μ := hi2.mono' .of_discrete (by
    filter_upwards [hb] with ω h
    rwa [norm_eq_abs, abs_of_nonneg (sur_nonneg _ _ _)])
  refine ⟨(finEnt_iff _ _).mpr hf, ?_⟩
  rw [ent_eq]
  refine (integral_mono_ae hf hi2 hb).trans ?_
  have e := integral_add hi (h1.sub (integrable_const 1))
  have e' := integral_sub h1 (integrable_const (1:ℝ))
  simp only [Pi.sub_apply] at e
  rw [e, e']
  simp
  linarith

theorem comp_le (φ : A → B) :
    (∀ᵐ ω ∂μ, sur μ (fun ω => φ (X ω)) ω ≤ sur μ X ω) := by
  filter_upwards [ae_pr_pos μ X] with ω h
  refine neg_le_neg (log_le_log h (measureReal_mono ?_))
  intro ω' h'
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h' ⊢
  rw [h']

theorem finEnt_comp {X : Ω → A} (h : FinEnt μ X) (φ : A → B) :
    FinEnt μ (fun ω => φ (X ω)) :=
  (finEnt_iff _ _).mpr (((finEnt_iff _ _).mp h).mono' .of_discrete (by
    filter_upwards [comp_le μ X φ] with ω h
    rwa [norm_eq_abs, abs_of_nonneg (sur_nonneg _ _ _)]))

theorem ent_comp_le {X : Ω → A} (h : FinEnt μ X) (φ : A → B) :
    ent μ (fun ω => φ (X ω)) ≤ ent μ X := by
  rw [ent_eq, ent_eq]
  exact integral_mono_ae ((finEnt_iff _ _).mp (finEnt_comp μ h φ)) ((finEnt_iff _ _).mp h)
    (comp_le μ X φ)

/-- Marginalization of point probabilities. -/
theorem sum_pr_pair (Z : Ω → C) (c : C) :
    ∑' a, ENNReal.ofReal (pr μ (fun ω => (X ω, Z ω)) (a, c)) = ENNReal.ofReal (pr μ Z c) := by
  simp_rw [ofReal_pr]
  rw [← measure_iUnion]
  · congr 1
    ext ω
    simp
  · intro a b hab
    refine Set.disjoint_left.mpr fun ω h1 h2 => hab ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
    exact h1.1.symm.trans h2.1
  · exact fun _ => .of_discrete

theorem sum_pr : ∑' a, ENNReal.ofReal (pr μ X a) = 1 := by
  simp_rw [ofReal_pr]
  have := lintegral_fiber μ X (fun _ => 1)
  simpa using this.symm

variable {μ} in
/-- Submodularity: `H(X,Y,Z) + H(Z) ≤ H(X,Z) + H(Y,Z)`. -/
theorem submodular {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hx : FinEnt μ fun ω => (X ω, Z ω)) (hy : FinEnt μ fun ω => (Y ω, Z ω)) :
    FinEnt μ (fun ω => (X ω, Y ω, Z ω)) ∧
    ent μ (fun ω => (X ω, Y ω, Z ω)) + ent μ Z ≤
      ent μ (fun ω => (X ω, Z ω)) + ent μ (fun ω => (Y ω, Z ω)) := by
  have hz : FinEnt μ Z := finEnt_comp μ hx (fun p => p.2)
  let g : A × B × C → ℝ := fun t => pr μ (fun ω => (X ω, Z ω)) (t.1, t.2.2) *
    pr μ (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) / pr μ Z t.2.2
  have hg (t) : 0 ≤ g t := div_nonneg (mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _))
    (pr_nonneg _ _ _)
  have hs : ∑' t, ENNReal.ofReal (g t) ≤ 1 := by
    have e (a : A) (b : B) (c : C) : ENNReal.ofReal (g (a, b, c)) =
        ENNReal.ofReal (pr μ (fun ω => (X ω, Z ω)) (a, c)) *
        (ENNReal.ofReal (pr μ (fun ω => (Y ω, Z ω)) (b, c)) *
          ENNReal.ofReal (pr μ Z c)⁻¹) := by
      simp only [g]
      rw [div_eq_mul_inv, mul_assoc, ENNReal.ofReal_mul (pr_nonneg _ _ _),
        ENNReal.ofReal_mul (pr_nonneg _ _ _)]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_prod', e]
    calc ∑' a, ∑' b, ∑' c, ENNReal.ofReal (pr μ (fun ω => (X ω, Z ω)) (a, c)) *
        (ENNReal.ofReal (pr μ (fun ω => (Y ω, Z ω)) (b, c)) * ENNReal.ofReal (pr μ Z c)⁻¹)
        = ∑' c, ∑' a, ∑' b, ENNReal.ofReal (pr μ (fun ω => (X ω, Z ω)) (a, c)) *
        (ENNReal.ofReal (pr μ (fun ω => (Y ω, Z ω)) (b, c)) * ENNReal.ofReal (pr μ Z c)⁻¹) := by
          exact (tsum_congr fun a => ENNReal.tsum_comm).trans ENNReal.tsum_comm
      _ ≤ ∑' c, ENNReal.ofReal (pr μ Z c) := by
          refine ENNReal.summable.tsum_le_tsum (fun c => ?_) ENNReal.summable
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_pr_pair]
          rw [← ENNReal.ofReal_mul (pr_nonneg _ _ _)]
          refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (q := 1) ?_) _).trans (by simp)
          exact mul_inv_le_one
      _ = 1 := sum_pr μ Z
  have h1 (ω : Ω) (h : 0 < pr μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω)) :
      0 < pr μ (fun ω => (X ω, Z ω)) (X ω, Z ω) := h.trans_le (measureReal_mono (by
    intro ω' h; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢; tauto))
  have h2 (ω : Ω) (h : 0 < pr μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω)) :
      0 < pr μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω) := h.trans_le (measureReal_mono (by
    intro ω' h; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢; tauto))
  have h3 (ω : Ω) (h : 0 < pr μ (fun ω => (X ω, Y ω, Z ω)) (X ω, Y ω, Z ω)) :
      0 < pr μ Z (Z ω) := h.trans_le (measureReal_mono (by
    intro ω' h; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢; tauto))
  have hp (t : A × B × C) (h : 0 < pr μ (fun ω => (X ω, Y ω, Z ω)) t) : 0 < g t := by
    obtain ⟨ω, hω⟩ : ((fun ω => (X ω, Y ω, Z ω)) ⁻¹' {t}).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      simp [pr, hn] at h
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    subst hω
    exact div_pos (mul_pos (h1 ω h) (h2 ω h)) (h3 ω h)
  have hx' := (finEnt_iff _ _).mp hx
  have hy' := (finEnt_iff _ _).mp hy
  have hz' := (finEnt_iff _ _).mp hz
  have he : ∀ᵐ ω ∂μ, sur μ (fun ω => (X ω, Z ω)) ω + sur μ (fun ω => (Y ω, Z ω)) ω - sur μ Z ω =
      -log (g (X ω, Y ω, Z ω)) := by
    filter_upwards [ae_pr_pos μ (fun ω => (X ω, Y ω, Z ω))] with ω h
    simp only [g, sur]
    rw [log_div (mul_pos (h1 ω h) (h2 ω h)).ne' (h3 ω h).ne',
      log_mul (h1 ω h).ne' (h2 ω h).ne']
    ring
  have hi := ((hx'.add hy').sub hz').congr he
  obtain ⟨k1, k2⟩ := gibbs μ (fun ω => (X ω, Y ω, Z ω)) hg hs hp hi
  refine ⟨k1, ?_⟩
  rw [← integral_congr_ae he] at k2
  have e1 := integral_sub (hx'.add hy') hz'
  have e2 := integral_add hx' hy'
  simp only [Pi.add_apply] at e1
  rw [e1, e2, ← ent_eq, ← ent_eq, ← ent_eq] at k2
  linarith

end fiber
end InfoTheory.PaperProofs.QaryDeletion
end
