import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WindowScores
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.HilbertAffinity
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
open ScalarIntegral
variable {m h k : ℕ} [NeZero b] {δ s : ℝ}

attribute [local instance] finiteTwo

theorem shifts_affinity (hδ : 0 < δ) (hs : 0 < s) (P : Space b m) :
    exp (-alignment (bridge (b*δ) (clocks b δ)) id δ s P) ≤ affinity δ s P b := by
  haveI : Countable (axes b) := countable_basis (basis b)
  have he := hilbert_affinity (basis b) (shifts_continuous δ s P).measurable
    (shifts_integrable hδ.le hs P (Z := id) (bridge_int (b*δ) (clocks b δ)))
  refine he.trans_eq ?_
  unfold affinity
  apply integral_congr_ae
  filter_upwards with p
  rw [shifts_metric hδ.le hs,initialWeight,← Fin.sum_univ_eq_sum_range,
    ← Finset.sum_neg_distrib,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [weight,differences,delta_apply,show ix b i.val = i from Fin.ext (ix_val i.isLt)]
  ring

theorem conditional_bound (hδ : 0 < δ) (hs : 0 < s) (P : Space b m)
    (hh : 0 < h) (hb : h ≤ b) (hl : (h:ℝ)*δ = 7/5) (hp : 5/12 ≤ psiMean h) :
    exp (-(h/(b:ℝ))*alignment (bridge (b*δ) (clocks b δ)) id δ s P) ≤
      1-(5/12)*clipped s P + h/(b:ℝ) := by
  have h₀ := window_telescoping b h (NeZero.pos b) hh hb (affinity δ s P)
    (affinity_pos hδ hs P) (affinity_decreasing hδ hs P) (affinity_zero δ s P)
    (windowScore h s P) (fun k hk => window_decay hδ hs P hk hl)
  have he := log_le_log (exp_pos _) (shifts_affinity hδ hs P)
  rw [log_exp] at he
  refine le_trans (exp_le_exp.mpr ?_) (h₀.trans ?_)
  · have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ h/(b:ℝ) by positivity)
    simpa only [neg_mul,mul_neg,div_mul_eq_mul_div] using ht
  have hu : psiMean h ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (h:ℝ))).mpr
    exact (Finset.sum_le_sum fun i _ => (psi_range _).2).trans_eq (by simp)
  linarith only [score_lower hs P hh hb,mul_le_mul_of_nonneg_right hp
    (clipped_bound hs (NeZero.pos b) P).1,mul_le_mul_of_nonneg_left hu (show 0 ≤ h/(b:ℝ) by positivity)]

theorem average_bound (hδ : 0 < δ) (hs : 0 < s) (ν : Prior b m)
    (hh : 0 < h) (hb : h ≤ b) (hl : (h:ℝ)*δ = 7/5) (hp : 5/12 ≤ psiMean h) :
    exp (-(h/(b:ℝ))*(∫ P : Space b m, alignment (bridge (b*δ) (clocks b δ)) id δ s P
      ∂(ν : Measure (Space b m)))) ≤ 1-(5/12)*fraction s ν + h/(b:ℝ) := by
  let μ := (ν : Measure (Space b m))
  let f := alignment (m := m) (bridge (b*δ) (clocks b δ)) id δ s
  let p := -(h/(b:ℝ))
  let t := p * (∫ P, f P ∂μ)
  have hc : Continuous f := alignment_continuous hδ.le hs measurable_id (bridge_int _ _)
  have hi : Integrable f μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (clipped s) μ :=
    (clipped_continuous s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : Integrable (fun P => p*f P) μ := hi.const_mul _
  have hB : Integrable (fun P => p*f P-t) μ := hA.sub (integrable_const _)
  have hC : Integrable (fun P => 1-5/12*clipped s P) μ :=
    (integrable_const _).sub (hj.const_mul _)
  have he := integral_mono (((hB.add (integrable_const 1)).mul_const (exp t)))
    (hC.add (integrable_const (h/(b:ℝ)))) (fun P => by
      simp only [Pi.add_apply]
      refine le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp (p*f P-t)) (exp_pos _).le) ?_
      rw [← exp_add,sub_add_cancel]
      exact conditional_bound hδ hs P hh hb hl hp)
  simp only [Pi.add_apply] at he
  rw [integral_mul_const,integral_add hB (integrable_const 1),
    integral_sub hA (integrable_const t),integral_const_mul,
    integral_add hC (integrable_const _),integral_sub (integrable_const _) (hj.const_mul _),
    integral_const_mul] at he
  simp only [integral_const,probReal_univ,one_smul,t,sub_self,zero_add,one_mul] at he
  simp only [integral_const_mul] at he
  exact he

run_cmd do
  for result in #[``shifts_affinity, ``conditional_bound, ``average_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
