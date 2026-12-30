import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Continuity of invariant probability laws when both the weights and
the transition probabilities converge pointwise on a countable state space. -/

open Filter
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem pmf_tsum_real_one {S : Type*} (p : PMF S) : ∑' q, (p q).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- Pointwise mass convergence between probability laws implies total
variation convergence. The pointwise minimum is dominated by the limit law. -/
theorem aloha_pmf_total_variation_of_pointwise {S : Type*} {ι : Type*} {F : Filter ι}
    (p : ι → PMF S) (p₀ : PMF S)
    (h : ∀ q, Tendsto (fun n => (p n q).toReal) F (𝓝 (p₀ q).toReal)) :
    Tendsto (fun n => ∑' q, |(p n q).toReal - (p₀ q).toReal|) F (𝓝 0) := by
  let m := fun n q => min (p n q).toReal (p₀ q).toReal
  have hp₀ := ENNReal.summable_toReal p₀.tsum_coe_ne_top
  have hm0 (n : ι) (q : S) : 0 ≤ m n q := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hm1 (n : ι) (q : S) : m n q ≤ (p₀ q).toReal := min_le_right _ _
  have hm (n : ι) : Summable (m n) := Summable.of_nonneg_of_le (hm0 n) (hm1 n) hp₀
  have hml : Tendsto (fun n => ∑' q, m n q) F (𝓝 (1 : ℝ)) := by
    rw [← pmf_tsum_real_one p₀]
    apply tendsto_tsum_of_dominated_convergence hp₀
    · intro q
      simpa only [m, min_self] using (h q).min (tendsto_const_nhds (x := (p₀ q).toReal))
    · exact Eventually.of_forall fun n q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hm0 n q)]
        exact hm1 n q
  have habs (x y : ℝ) : |x-y| = x+y-2*min x y := by
    rcases le_total x y with hh | hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh), min_eq_left hh]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hh), min_eq_right hh]
      ring
  have hEq (n : ι) : (∑' q, |(p n q).toReal - (p₀ q).toReal|) = 2 - 2 * (∑' q, m n q) := by
    have hp := ENNReal.summable_toReal (p n).tsum_coe_ne_top
    simp_rw [habs]
    change (∑' q : S, ((p n q).toReal + (p₀ q).toReal - 2 * m n q)) = _
    rw [(hp.add hp₀).tsum_sub ((hm n).mul_left 2), hp.tsum_add hp₀,
      tsum_mul_left, pmf_tsum_real_one (p n), pmf_tsum_real_one p₀]
    norm_num
  simpa only [hEq, mul_one, sub_self] using (tendsto_const_nhds (x := (2 : ℝ))).sub (hml.const_mul 2)

private theorem pmf_kernel_mass_real {S : Type*} (p : PMF S) (K : S → PMF S) (y : S) :
    ((p.bind K) y).toReal = ∑' x, (p x).toReal*(K x y).toReal := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq
    (fun x => ENNReal.mul_ne_top (p.apply_ne_top x) ((K x).apply_ne_top y))]
  simp only [ENNReal.toReal_mul]

private theorem pmf_real_weighted_summable {S : Type*} (p : PMF S) {f : S → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Summable (fun x => (p x).toReal*f x) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hf0 x))
    (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 x))
    (ENNReal.summable_toReal p.tsum_coe_ne_top)

/-- The one-step law depends continuously on pointwise PMF limits of both
the initial law and the transition kernel. The limiting initial law is a PMF. -/
theorem aloha_pmf_bind_tendsto_pointwise {S : Type*} {ι : Type*} {F : Filter ι}
    (p : ι → PMF S) (p₀ : PMF S) (K : ι → S → PMF S) (K₀ : S → PMF S)
    (hp : ∀ x, Tendsto (fun n => (p n x).toReal) F (𝓝 (p₀ x).toReal))
    (hK : ∀ x y, Tendsto (fun n => (K n x y).toReal) F (𝓝 (K₀ x y).toReal))
    (y : S) : Tendsto (fun n => (((p n).bind (K n)) y).toReal) F
      (𝓝 (((p₀.bind K₀) y).toReal)) := by
  have h₁ (P : PMF S) (x : S) : (P x).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x)
  let U := fun n => ∑' x, (p n x).toReal*(K n x y).toReal
  let V := fun n => ∑' x, (p₀ x).toReal*(K n x y).toReal
  let D := fun n => ∑' x, |(p n x).toReal-(p₀ x).toReal|
  have hD := aloha_pmf_total_variation_of_pointwise p p₀ hp
  have hV : Tendsto V F (𝓝 (∑' x, (p₀ x).toReal*(K₀ x y).toReal)) := by
    apply tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal p₀.tsum_coe_ne_top)
    · intro x
      exact (hK x y).const_mul _
    · exact Eventually.of_forall fun n x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (h₁ _ _)
  have hb (n : ι) : |U n-V n| ≤ D n := by
    have hu := pmf_real_weighted_summable (p n) (fun x => ENNReal.toReal_nonneg (a := K n x y))
      (fun x => h₁ (K n x) y)
    have hv := pmf_real_weighted_summable p₀ (fun x => ENNReal.toReal_nonneg (a := K n x y))
      (fun x => h₁ (K n x) y)
    have hL := ((ENNReal.summable_toReal (p n).tsum_coe_ne_top).sub
      (ENNReal.summable_toReal p₀.tsum_coe_ne_top)).norm
    change ‖U n-V n‖ ≤ D n
    rw [← hu.tsum_sub hv]
    calc
      _ ≤ ∑' x, ‖(p n x).toReal*(K n x y).toReal-(p₀ x).toReal*(K n x y).toReal‖ := norm_tsum_le_tsum_norm (hu.sub hv).norm
      _ ≤ D n := by
        apply (hu.sub hv).norm.tsum_le_tsum _ hL
        intro x
        rw [← sub_mul, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right (abs_nonneg _) (h₁ _ _)
  have hdiff : Tendsto (fun n => U n-V n) F (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs] using hb n) hD
  have hU : Tendsto U F (𝓝 (∑' x, (p₀ x).toReal*(K₀ x y).toReal)) := by
    simpa only [sub_add_cancel,zero_add] using hdiff.add hV
  have hUp : U = fun n => (((p n).bind (K n)) y).toReal := by
    funext n
    exact (pmf_kernel_mass_real (p n) (K n) y).symm
  rw [hUp] at hU
  rwa [pmf_kernel_mass_real]

/-- A probability-mass limit of stationary laws is stationary for the
limiting kernel. -/
theorem aloha_invariant_of_pointwise_limit {S : Type*} {ι : Type*} {F : Filter ι} [F.NeBot]
    (p : ι → PMF S) (p₀ : PMF S) (K : ι → S → PMF S) (K₀ : S → PMF S)
    (hp : ∀ x, Tendsto (fun n => (p n x).toReal) F (𝓝 (p₀ x).toReal))
    (hK : ∀ x y, Tendsto (fun n => (K n x y).toReal) F (𝓝 (K₀ x y).toReal))
    (hinv : ∀ n, (p n).bind (K n) = p n) :
    p₀.bind K₀ = p₀ := by
  ext y
  have h := aloha_pmf_bind_tendsto_pointwise p p₀ K K₀ hp hK y
  simp_rw [hinv] at h
  exact (ENNReal.toReal_eq_toReal_iff' ((p₀.bind K₀).apply_ne_top y) (p₀.apply_ne_top y)).1
    (tendsto_nhds_unique h (hp y))

open Lean Elab Command in
run_cmd do
  for n in [``aloha_pmf_total_variation_of_pointwise, ``aloha_pmf_bind_tendsto_pointwise,
      ``aloha_invariant_of_pointwise_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
