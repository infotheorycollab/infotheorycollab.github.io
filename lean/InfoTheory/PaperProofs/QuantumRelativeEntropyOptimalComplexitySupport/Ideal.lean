import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.JointTail
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Noise
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Grid

noncomputable section
open Matrix Real Finset InfoTheory MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window
variable {d L q : ℕ} {I : Type} [Fintype I] [DecidableEq I] {δ ε F : ℝ}

def estimate (A : Frame d I) (x : I → ℝ) := ∑ i, (2*wrap (x i)) • A.B i

def center (A : Frame d I) (ρ : DensityMatrix d) (i : I) := (A.B i*ρ.mat).trace.re/2

lemma center_bound (A : Frame d I) (ρ : DensityMatrix d) (i : I) :
    |center A ρ i| ≤ 1/2 := by
  have h := coord_range ρ (show (0:ℝ)<1 by norm_num) (A.B i) (A.herm i)
  rw [coord_eval,if_pos (A.norm i),div_one] at h
  rw [center,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

lemma exact_error (hl : 70 ≤ L) (A : Frame d I) (ρ : DensityMatrix d)
    (hr : ρ.mat = ∑ i, (A.B i*ρ.mat).trace.re • A.B i)
    (x : I → ℝ) (hx : ∀ i, ¬ width L < |x i|) :
    estimate A (center A ρ+x)-ρ.mat = (2*width L) • ∑ i, bounded L (x i) • A.B i := by
  unfold estimate
  conv_lhs => rhs;rw [hr]
  rw [← Finset.sum_sub_distrib,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  have hu := abs_le.mp (le_of_not_gt (hx i))
  have hc := abs_le.mp (center_bound A ρ i)
  have hw := width_bounds hl
  have h : wrap ((center A ρ+x) i) = center A ρ i + x i := by
    rw [Pi.add_apply,wrap,toIocMod_eq_self]
    constructor <;> linarith [pi_gt_three,hw.2]
  rw [h,← sub_smul,smul_smul,bounded,if_pos (le_of_not_gt (hx i))]
  congr 1
  unfold center
  field_simp [hw.1.ne']
  ring

theorem simultaneous (hl : 70 ≤ L) (hq : 2 ≤ q) (hd : 0 < d)
    (hp : 0 < δ) (hh : δ ≤ 1)
    (ht : letI := noise_prob (show 1 ≤ L by omega) (show 1 ≤ q by omega)
          Tropp I d (noise L q))
    (A : Frame d I) (ρ : DensityMatrix d)
    (hr : ρ.mat = ∑ i, (A.B i*ρ.mat).trace.re • A.B i)
    (htail : (d:ℝ)^2*exp (-(2*q)) ≤ δ/8)
    (hop : 2*width L * radius d (δ/4) ≤ ε) (hF : d*(2*width L) ≤ F) :
    letI := noise_prob (show 1 ≤ L by omega) (show 1 ≤ q by omega)
    let X := fun x => estimate A (center A ρ+x)-ρ.mat
    (Measure.pi (fun _ : I => noise L q)).real {x | ε < ‖X x‖ ∨ F < frob (X x)} ≤ 3*δ/8 := by
  letI := noise_prob (show 1 ≤ L by omega) (show 1 ≤ q by omega)
  apply ideal_tail ht A (bounded L) (bounded_integrable hl hq) (bounded_centered hl hq)
    (bounded_abs hl) hd hp hh (s:={x | width L < |x|})
    (measurableSet_lt measurable_const continuous_abs.measurable)
    ((mul_le_mul_of_nonneg_left (noise_tail hl hq) (sq_nonneg _)).trans htail)
    (by have := (width_bounds hl).1;positivity) hop hF
  exact exact_error hl A ρ hr
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
