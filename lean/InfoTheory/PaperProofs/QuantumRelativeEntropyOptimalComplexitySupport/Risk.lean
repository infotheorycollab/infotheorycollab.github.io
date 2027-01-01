import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Shifts
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Ideal

/-! A measurable majorant of the actual failure probability over all
phase shifts. It includes every outcome outside the clean ancilla space. -/
noncomputable section
open Matrix Real Finset InfoTheory MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Classical
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window
variable {L q N d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {ε F δ : ℝ}

def failures (A : Frame d I) (ρ : DensityMatrix d) (ε F : ℝ) :=
  {x : I → ℝ | ε < ‖estimate A (center A ρ+x)-ρ.mat‖ ∨
    F < frob (estimate A (center A ρ+x)-ρ.mat)}

lemma measurable_failure (A : Frame d I) (ρ : DensityMatrix d) :
    MeasurableSet (failures A ρ ε F) := by
  let a := fun x : I → ℝ => fun i => wrap ((center A ρ+x) i)
  have hm : Measurable a := by
    apply measurable_pi_lambda
    intro i
    exact measurable_wrap.comp (show Measurable (fun x : I → ℝ => center A ρ i+x i) by fun_prop)
  let g := fun y : I → ℝ => (∑ i, (2*y i) • A.B i) - ρ.mat
  have hg : Continuous g := by unfold g;fun_prop
  have hf : Continuous (fun y => frob (g y)) := by
    unfold frob hs Matrix.trace;fun_prop
  exact (measurableSet_lt measurable_const (hg.norm.measurable.comp hm)).union
    (measurableSet_lt measurable_const (hf.measurable.comp hm))

lemma unwrap (a x : ℝ) : wrap (a+wrap (x-a)) = wrap x := by
  unfold wrap
  let hp : 0<2*π := by positivity
  have h := toIocMod_add_toIocDiv_zsmul hp (-π) (x-a)
  rw [← toIocMod_add_zsmul hp (-π) _ (toIocDiv hp (-π) (x-a)),add_assoc,h,add_sub_cancel]

def reject (N : ℕ) (A : Frame d I) (ρ : DensityMatrix d) (ε F : ℝ) (φ : I → ℝ) :=
  univ.filter fun y : I → Fin N =>
    let T := estimate A (fun i => Grover.grid N (y i)-φ i)-ρ.mat
    ε < ‖T‖ ∨ F < frob T

lemma reject_iff (A : Frame d I) (ρ : DensityMatrix d) (φ : I → ℝ) (y : I → Fin N) :
    y ∈ reject N A ρ ε F φ ↔ residual (center A ρ) y φ ∈ failures A ρ ε F := by
  have he : estimate A (center A ρ+residual (center A ρ) y φ) =
      estimate A (fun i => Grover.grid N (y i)-φ i) := by
    unfold estimate
    exact sum_congr rfl fun i _ => by
      simp only [Pi.add_apply,residual,sub_right_comm (Grover.grid N (y i)) _ (φ i),unwrap]
  simp only [reject,mem_filter,mem_univ,true_and,failures,Set.mem_ofPred_eq,he]

theorem averaged (hl : 70 ≤ L) (hq : 2 ≤ q) (hd : 0 < d)
    (hn : 0<N) (hm : size L q ≤ N) (hp : 0 < δ) (hh : δ ≤ 1)
    (ht : letI := noise_prob (show 1 ≤ L by omega) (show 1 ≤ q by omega)
          Tropp I d (noise L q))
    (A : Frame d I) (ρ : DensityMatrix d)
    (hr : ρ.mat = ∑ i, (A.B i*ρ.mat).trace.re • A.B i)
    (htail : (d:ℝ)^2*exp (-(2*q)) ≤ δ/8)
    (hop : 2*width L * radius d (δ/4) ≤ ε) (hF : d*(2*width L) ≤ F) :
    ∃ g : (I → ℝ) → ℝ, Integrable g (Measure.pi (fun _ : I => phaseLaw)) ∧
      (∫ φ, g φ ∂Measure.pi (fun _ : I => phaseLaw)) ≤ δ ∧
      ∀ φ, 2*(∑ y ∈ reject N A ρ ε F φ, likelihood L q (center A ρ) y φ)+δ/4 ≤ g φ := by
  let μ := Measure.pi (fun _ : I => phaseLaw)
  let α := center A ρ
  let s := failures A ρ ε F
  have hs : MeasurableSet s := measurable_failure A ρ
  let f := fun φ => ∑ y : I → Fin N, s.indicator (fun _ => (1:ℝ)) (residual α y φ) *
    likelihood L q α y φ
  have he φ : f φ = ∑ y ∈ reject N A ρ ε F φ, likelihood L q α y φ := by
    have h : reject N A ρ ε F φ = univ.filter (fun y => residual α y φ ∈ s) := by
      ext y; simp [reject_iff,s,α]
    rw [h,Finset.sum_filter]
    exact sum_congr rfl fun y _ => by
      by_cases hy : residual α y φ ∈ s <;> simp [hy]
  have hL : 1 ≤ L := by omega
  have hq' : 1 ≤ q := by omega
  letI := noise_prob hL hq'
  have hpos φ : 0 ≤ f φ := by rw [he];exact sum_nonneg fun _ _ => like_nonneg _ _ _ _ _
  have hi : Integrable f μ := by
    refine Integrable.mono' (integrable_const (1:ℝ)) ?_ (ae_of_all _ fun φ => ?_)
    · have hm' (y : I → Fin N) : Continuous (likelihood L q α y) := by
        unfold likelihood Grover.prob weight poly z;fun_prop
      exact (Finset.measurable_sum _ fun y _ =>
        ((measurable_const.indicator hs).comp (measurable_residual α y)).mul (hm' y).measurable).aestronglyMeasurable
    rw [Real.norm_of_nonneg (hpos φ),he]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => like_nonneg _ _ _ _ _)).trans_eq
      (like_normalized hL hq' hn hm _ _)
  have hb : (∫ φ, f φ ∂μ) ≤ 3*δ/8 := by
    have ha : (Measure.pi (fun _ : I => noise L q)).real s ≤ 3*δ/8 :=
      simultaneous hl hq hd hp hh ht A ρ hr htail hop hF
    rw [Measure.real,← observed_eq hL hq' hn hm α,observed_apply hL hq' hn hm α hs,
      ENNReal.toReal_ofReal (integral_nonneg hpos)] at ha
    exact ha
  refine ⟨fun φ => 2*f φ+δ/4,(hi.const_mul _).add (integrable_const _),?_,fun φ => by dsimp only; rw [he]⟩
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  unfold μ at hb
  linarith
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
