import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridIntegral
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.QuadraticJoint

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

variable {T B : ℝ}

noncomputable def combine (b : J → Test) (t : EuclideanSpace ℝ J) : Test :=
  fun z => ∑ i, t i*b i z

theorem combined_regular {b : J → Test} (hb : ∀ i, Regular (b i) T B) (t : EuclideanSpace ℝ J) :
    Regular (combine b t) T B := by
  constructor
  · exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hb i).measurable
  · choose C hC hc using fun i => (hb i).bounded
    refine ⟨∑ i, |t i| * C i,Finset.sum_nonneg (fun i _ =>
      mul_nonneg (abs_nonneg _) (hC i)),?_⟩
    intro z
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc i z) (abs_nonneg _)
  · intro z hz
    exact Finset.sum_eq_zero (fun i _ => by rw [(hb i).support z hz,mul_zero])
  · have ha : ∀ᵐ z ∂volume, ∀ i, ContinuousAt (b i) z :=
      ae_all_iff.mpr fun i => (hb i).continuous
    filter_upwards [ha] with z hz
    unfold ContinuousAt combine
    exact tendsto_finsetSum _ fun i _ => (hz i).tendsto.const_mul (t i)

noncomputable def testCov (b : J → Test) : Matrix J J ℝ :=
  Matrix.of fun i j => ∫ z, b i z * b j z

theorem testCov_symm (b : J → Test) : (testCov b).IsHermitian := by
  ext i j
  simp [testCov, mul_comm]

theorem combined_variance {b : J → Test} (hb : ∀ i, Regular (b i) T B) (t : EuclideanSpace ℝ J) :
    (∫ z, combine b t z ^ 2) = t ⬝ᵥ testCov b *ᵥ t := by
  have hi (i j : J) : Integrable (fun z => b i z * b j z) := by
    apply ((regular_energy (hb i)).add (regular_energy (hb j))).mono'
      ((hb i).measurable.mul (hb j).measurable).aestronglyMeasurable
    filter_upwards with z
    simp only [Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (b i z + b j z),sq_nonneg (b i z-b j z)],
      by nlinarith [sq_nonneg (b i z + b j z),sq_nonneg (b i z-b j z)]⟩
  let f (i j : J) (z : ℝ × ℝ) := (t i*t j) * (b i z*b j z)
  have h (i j : J) : Integrable (f i j) := (hi i j).const_mul _
  have he (z : ℝ × ℝ) : combine b t z ^ 2 = ∑ i, ∑ j, f i j z := by
    simp only [combine,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold f; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  simp only [dotProduct, Matrix.mulVec, testCov, Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h i j)]
  exact Finset.sum_congr rfl fun j _ => by unfold f; rw [integral_const_mul]; ring

variable {k : ℕ}

theorem combined_quad (b : J → Test) (t : EuclideanSpace ℝ J) (H m ρ : ℝ) (x : Fin k → ℝ) :
    (∑ a, t a * quad (pairForm k (b a) H m ρ) x) = quad (pairForm k (combine b t) H m ρ) x := by
  simp only [pair_quad, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i.val < j.val
  · simp only [forward,if_pos hij,combine,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp [forward,hij]

noncomputable def jointStatistic (b : J → Test) (H m ρ : ℝ) (p : Bias (Fin k)) (y : Outcome (Fin k)) :
    EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun i => statistic (pairForm k (b i) H m ρ) p y

theorem combined_statistic (b : J → Test) (t : EuclideanSpace ℝ J) (H m ρ : ℝ) (p : Bias (Fin k))
    (y : Outcome (Fin k)) :
    ⟪jointStatistic b H m ρ p y,t⟫ = statistic (pairForm k (combine b t) H m ρ) p y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  simp only [jointStatistic,dotProduct,WithLp.ofLp_toLp,statistic,mul_sub,
    Finset.sum_sub_distrib,combined_quad]

run_cmd do
  for result in #[``combined_regular, ``testCov_symm, ``combined_variance, ``combined_quad, ``combined_statistic] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
