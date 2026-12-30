import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Divergence

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι]
open InfoTheory

noncomputable def mean (p : ProbDist ι) (x : ι → E) := ∑ i, p.pmf i • x i

theorem centered_bound (p : ProbDist ι) (x : ι → E) (hx : mean p x = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hb : ∀ i, ‖x i‖ ≤ r) :
    divergence p x ≤ r^4 := by
  have h (i j : ι) : exp ⟪x i,x j⟫ ≤ 1 + r^4 + ⟪x i,x j⟫ := by
    have ha : |⟪x i,x j⟫| ≤ r^2 := by
      rw [sq]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb i) (hb j) (norm_nonneg _) hr)
    have hl := (abs_le.mp (abs_exp_sub_one_sub_id_le (ha.trans (by nlinarith)))).2
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) ha 2,sq_abs ⟪x i,x j⟫]
  apply (divergence_bound p x).2.trans
  rw [sub_le_iff_le_add]
  calc
    _ ≤ ∑ i, ∑ j, p.pmf i*p.pmf j*(1+r^4+⟪x i,x j⟫) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (p.nonneg i) (p.nonneg j))
    _ = ∑ i, p.pmf i * (1+r^4) := by
      apply Finset.sum_congr rfl
      intro i _
      have hz : ∑ j, p.pmf j * ⟪x i,x j⟫ = 0 := by
        simpa only [mean,inner_sum,real_inner_smul_right,inner_zero_right] using
          congrArg (fun b => ⟪x i,b⟫) hx
      simp only [mul_assoc,← Finset.mul_sum,mul_add,Finset.sum_add_distrib,
        ← Finset.sum_mul,p.sum_one,hz]
      ring
    _ = _ := by rw [← Finset.sum_mul,p.sum_one]; ring

noncomputable def center (p : ProbDist ι) (x : ι → E) (i : ι) := x i - mean p x

theorem center_mean (p : ProbDist ι) (x : ι → E) : mean p (center p x) = 0 := by
  unfold mean center
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,p.sum_one,one_smul]
  exact sub_self _

theorem center_radius (p : ProbDist ι) (x : ι → E) {r : ℝ} (hb : ∀ i, ‖x i‖ ≤ r) :
    ∀ i, ‖center p x i‖ ≤ 2*r := by
  have hm : ‖mean p x‖ ≤ r := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, p.pmf i * r := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (p.nonneg _)]
        exact mul_le_mul_of_nonneg_left (hb i) (p.nonneg _)
      _ = _ := by rw [← Finset.sum_mul,p.sum_one,one_mul]
  intro i
  exact (norm_sub_le _ _).trans (by linarith [hb i])

run_cmd do
  for result in #[``centered_bound, ``center_mean, ``center_radius] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
