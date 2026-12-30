import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Power

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem phi_average_le {f : Ω → ℝ} (h : ∀ z, 0 < f z) (n : ℕ) (s : Batch Ω n) :
    phi (average f n s) ≤ average (fun z => phi (f z)) n s := by
  let m := average f n s
  have hp := average_pos h n s
  have hh (i : Fin (n+1)) : phi m + log m * (f (s i)-m) ≤ phi (f (s i)) :=
    sub_nonneg.mp (phi_error (h _) hp).1
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hs
  have he : (n+1:ℝ)*m = ∑ i, f (s i) := by
    unfold m average
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rw [he,sub_self,mul_zero,add_zero] at hs
  exact (le_inv_mul_iff₀ (by positivity : (0:ℝ)<n+1)).mpr hs

noncomputable def empirical (x : Ω → E) (n : ℕ) (y : E) (s : Batch Ω n) :=
  phi (average (fun z => likelihood (x z) y) n s)

theorem empirical_nonneg (x : Ω → E) (n : ℕ) (y : E) (s : Batch Ω n) :
    0 ≤ empirical x n y s :=
  (phi_bracket (average_pos (f := fun z => likelihood (x z) y) (fun _ => lik_pos _ _) n s)).1

theorem empirical_measurable {x : Ω → E} (hx : Measurable x) (n : ℕ) :
    Measurable (Function.uncurry (empirical x n)) := by
  have h : Measurable (fun z : E × Batch Ω n =>
      average (fun a => likelihood (x a) z.1) n z.2) := by
    unfold average likelihood
    fun_prop
  exact (h.mul h.log).sub (h.sub measurable_const)

theorem empirical_bound {x : Ω → E} (hx : Measurable x) (n : ℕ) (y : E) :
    Integrable (empirical x n y) (law μ n) ∧
    (∫ s, empirical x n y s ∂law μ n) ≤ powerDensity μ x y := by
  have hf := likelihood_mem (μ := μ) x hx y
  have hp (z : Ω) : 0 < likelihood (x z) y := lik_pos _ _
  have h1 := phi_integrable hp hf
  have h2 := phi_integrable (average_pos hp n) (average_mem hf n)
  exact ⟨h2,(integral_mono h2 (average_integrable h1 n) (phi_average_le hp n)).trans_eq
    (average_integral h1 n)⟩

theorem empirical_integrable {x : Ω → E} (hx : Measurable x)
    (h2 : Integrable (fun a => ‖x a‖^2) μ) (n : ℕ) :
    Integrable (Function.uncurry (empirical x n)) ((stdGaussian E).prod (law μ n)) := by
  have hm : AEStronglyMeasurable (Function.uncurry (empirical x n))
      ((stdGaussian E).prod (law μ n)) := (empirical_measurable hx n).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨Filter.Eventually.of_forall (fun y => (empirical_bound hx n y).1),?_⟩
  apply (power_density hx h2).1.mono' hm.norm.integral_prod_right'
  filter_upwards with y
  simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (empirical_nonneg _ _ _ _)]
  rw [abs_of_nonneg (integral_nonneg (empirical_nonneg x n y))]
  exact (empirical_bound hx n y).2

run_cmd do
  for result in #[``phi_average_le, ``empirical_nonneg, ``empirical_measurable, ``empirical_bound, ``empirical_integrable] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
