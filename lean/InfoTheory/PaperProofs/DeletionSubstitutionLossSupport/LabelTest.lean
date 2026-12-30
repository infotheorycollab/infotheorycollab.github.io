import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianInfo
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AtomicDivergence
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace BoundedContinuousFunction
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {R ε : ℝ}
noncomputable section

def labelScore (P : ProbDist ι) (x : ι → E) (ε : ℝ) (i : ι) (y : E) :=
  if 0 < P.pmf i then max (log ε) (log (likelihood (x i) y / mixture P x y)) else 0

theorem label_normalization (P : ProbDist ι) (x : ι → E) (he : 0 < ε) (y : E) :
    ∑ i, P.pmf i * exp (labelScore P x ε i y) ≤ 1+ε := by
  have hm := mixture_pos P x y
  have hi (i) : P.pmf i * exp (labelScore P x ε i y) ≤
      P.pmf i * ((likelihood (x i) y / mixture P x y)+ε) := by
    unfold labelScore
    split_ifs with hp
    · apply mul_le_mul_of_nonneg_left _ hp.le
      rw [(Real.exp_strictMono.monotone).map_max,exp_log he,exp_log (div_pos (lik_pos _ _) hm)]
      exact max_le (le_add_of_nonneg_left (div_pos (lik_pos _ _) hm).le)
        (le_add_of_nonneg_right he.le)
    · simp [le_antisymm (not_lt.mp hp) (P.nonneg i)]
  apply le_trans (Finset.sum_le_sum fun i _ => hi i)
  simp only [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.sum_mul,P.sum_one,one_mul]
  exact le_of_eq (congrArg (· + ε) (div_self hm.ne'))

theorem label_bound (P : ProbDist ι) (x : ι → E) (ε : ℝ) (i : ι) (y : E) :
    |labelScore P x ε i y| ≤ |log ε|+|log (P.pmf i)| := by
  unfold labelScore
  split_ifs with hp
  · have hm := mixture_pos P x y
    have h : P.pmf i * likelihood (x i) y ≤ mixture P x y :=
      Finset.single_le_sum (fun j _ => mul_nonneg (P.nonneg j) (lik_pos (x j) y).le)
        (Finset.mem_univ i)
    have hu := log_le_log (div_pos (lik_pos (x i) y) hm)
      (show likelihood (x i) y / mixture P x y ≤ 1 / P.pmf i by
        rw [div_le_div_iff₀ hm hp,one_mul,mul_comm]; exact h)
    rw [one_div,log_inv] at hu
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_le_abs (log ε),abs_nonneg (log (P.pmf i))])
      (le_max_left _ _),max_le (by linarith [le_abs_self (log ε),abs_nonneg (log (P.pmf i))])
      (by linarith [neg_le_abs (log (P.pmf i)),abs_nonneg (log ε)])⟩
  · simp; positivity

theorem label_continuous (P : ProbDist ι) (x : ι → E) (ε : ℝ) (i : ι) :
    Continuous (labelScore P x ε i) := by
  unfold labelScore
  split_ifs
  · have hh : Continuous (mixture P x) := by unfold mixture likelihood; fun_prop
    exact continuous_const.max (((show Continuous (likelihood (x i)) by unfold likelihood; fun_prop).div
      hh (fun y => (mixture_pos _ _ y).ne')).log (fun y => (div_pos
        (lik_pos _ _) (mixture_pos _ _ y)).ne'))
  · exact continuous_const

def labelTest (P : ProbDist ι) (x : ι → E) (ε : ℝ) (i : ι) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_,label_continuous P x ε i⟩
    (2*(|log ε|+|log (P.pmf i)|)) (by
      intro y z
      rw [Real.dist_eq,two_mul]
      exact (abs_sub _ _).trans (add_le_add (label_bound P x ε i y) (label_bound P x ε i z)))

end

run_cmd do
  for result in #[``label_normalization, ``label_bound, ``label_continuous] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
