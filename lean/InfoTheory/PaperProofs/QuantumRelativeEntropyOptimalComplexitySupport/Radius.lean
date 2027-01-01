import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Jordan
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Both applications of Tropp's rectangular Bernstein theorem have
self-adjoint summands. We retain its variance and exponential constants. -/
noncomputable section
open Matrix Real Finset MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
variable {d : ℕ} {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ}

def radius (d : ℕ) (δ : ℝ) :=
  4*√(d*log (2*d/δ))+4*log (2*d/δ)

lemma radius_pos (hd : 0 < d) (hp : 0 < δ) (hh : δ ≤ 1) : 0 < radius d δ := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl := log_pos (show 1 < 2*d/δ by rw [lt_div_iff₀ hp];linarith)
  unfold radius
  positivity

lemma tail_calibration (hd : 0 < d) (hp : 0 < δ) (hh : δ ≤ 1) :
    2*d*exp (-(radius d δ)^2/(2*(d+radius d δ/3))) ≤ δ := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  let b := log (2*d/δ)
  have hb : 0 < b := log_pos (by rw [lt_div_iff₀ hp];linarith)
  have hr : 0 < radius d δ := radius_pos hd hp hh
  have ht : -(radius d δ)^2/(2*(d+radius d δ/3)) ≤ -b := by
    apply (div_le_iff₀ (by positivity : 0 < 2*((d:ℝ)+radius d δ/3))).mpr
    change -(4*√(d*b)+4*b)^2 ≤ -b*(2*(d+(4*√(d*b)+4*b)/3))
    nlinarith [Real.sq_sqrt (show 0 ≤ d*b by positivity),
      mul_nonneg hb.le (sqrt_nonneg (d*b)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (show 0 ≤ b from hb.le)]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by positivity : (0:ℝ) ≤ 2*d)).trans
  rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 2*d/δ)]
  exact le_of_eq (by field_simp)

def Tropp (I : Type) [Fintype I] [DecidableEq I] (d : ℕ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :=
  ∀ (Y : I → Ω → Mat d),
    (∀ i, Integrable (Y i) μ) → (∀ i, ∀ ω, (Y i ω).IsHermitian) →
    (∀ i, ∫ ω, Y i ω ∂μ = 0) → (∀ i ω, ‖Y i ω‖ ≤ 1) →
    ∀ v : ℝ, 0 < v → ‖∑ i, ∫ ω, Y i ω * Y i ω ∂μ‖ ≤ v →
    ∀ t : ℝ, 0 < t →
      (Measure.pi (fun _ : I => μ)).real {x | t ≤ ‖∑ i, Y i (x i)‖} ≤
        2*d*exp (-t^2/(2*(v+t/3)))

theorem bernstein (ht : Tropp I d μ) (B : I → Mat d) (hb : ∀ i, (B i).IsHermitian)
    (hn : ∀ i, ‖B i‖ ≤ 1) (hs : ∑ i, B i*B i = (d:ℝ) • (1 : Mat d))
    (f : Ω → ℝ) (hf : Integrable f μ) (hf' : ∫ ω, f ω ∂μ = 0) (hu : ∀ ω, |f ω| ≤ 1)
    (hd : 0 < d) (hp : 0 < δ) (hh : δ ≤ 1) :
    (Measure.pi (fun _ : I => μ)).real {x | radius d δ ≤ ‖∑ i, f (x i) • B i‖} ≤ δ := by
  apply le_trans _ (tail_calibration hd hp hh)
  apply ht (fun i ω => f ω • B i) _ _ _ _ d (by positivity) _ _ (radius_pos hd hp hh)
  · exact fun i => hf.smul_const _
  · intro i ω
    simp [Matrix.IsHermitian,(hb i).eq]
  · intro i
    rw [integral_smul_const,hf',zero_smul]
  · intro i ω
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ (hu _) (norm_nonneg _) (hn _)
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,integral_smul_const,← Finset.smul_sum,hs]
  have hq : ‖∫ ω, f ω*f ω ∂μ‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have he : ∀ ω, ‖f ω*f ω‖ ≤ (1:ℝ) := by
      intro ω
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_one₀ (hu _) (abs_nonneg _) (hu _)
    simpa using integral_mono_of_nonneg (ae_of_all μ (fun ω => norm_nonneg _))
      (integrable_const (μ:=μ) (1:ℝ)) (ae_of_all _ he)
  letI : NeZero d := ⟨hd.ne'⟩
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_one,mul_one]
  exact mul_le_of_le_one_left (by positivity) hq
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
