import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Radius
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Hellinger

/-! Operator and Frobenius risks for one and the same ideal product readout. -/
noncomputable section
open Matrix Real Finset MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
variable {d : ℕ} {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {δ w ε F : ℝ}

structure Frame (d : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  B : I → Mat d
  card : Fintype.card I = d^2
  herm : ∀ i, (B i).IsHermitian
  orth : ∀ i j, hs (B i) (B j) = if i=j then 1 else 0
  norm : ∀ i, ‖B i‖ ≤ 1
  variance : ∑ i, B i * B i = (d:ℝ) • (1:Mat d)

lemma frame_frob (A : Frame d I) (x : I → ℝ) :
    frob (∑ i, x i • A.B i) = √(∑ i, x i^2) := by
  have hu := A.orth
  unfold hs at hu
  unfold frob hs
  simp only [conjTranspose_sum,conjTranspose_smul,star_trivial,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum]
  simp [hu,mul_ite,sq]

lemma frame_bound (A : Frame d I) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hw : 0 ≤ w) :
    frob (w • ∑ i, x i • A.B i) ≤ d*w := by
  rw [Finset.smul_sum]
  simp only [smul_smul]
  rw [frame_frob,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have h (i : I) : (w*x i)^2 ≤ w^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_abs (x i),hx i,abs_nonneg (x i)])
  apply (sum_le_sum (s:=univ) (fun i _ => h i)).trans
  simp [A.card,mul_pow]

lemma width_union (A : Frame d I) {s : Set Ω} (hs : MeasurableSet s)
    (ht : (d:ℝ)^2*μ.real s ≤ δ/8) :
    (Measure.pi (fun _ : I => μ)).real (⋃ i, {x : I → Ω | x i ∈ s}) ≤ δ/8 := by
  apply (measureReal_iUnion_fintype_le _).trans
  have h (i : I) :
      (Measure.pi (fun _ : I => μ)).real {x : I → Ω | x i ∈ s} = μ.real s := by
    unfold Measure.real
    exact congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : I => μ) i).measure_preimage hs.nullMeasurableSet)
  simp only [h,sum_const,card_univ,A.card,nsmul_eq_mul,Nat.cast_pow]
  exact ht

theorem ideal_tail (ht : Tropp I d μ) (A : Frame d I)
    (f : Ω → ℝ) (hf : Integrable f μ) (hf' : ∫ ω, f ω ∂μ = 0) (hu : ∀ ω, |f ω| ≤ 1)
    (hd : 0 < d) (hp : 0 < δ) (hh : δ ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) (htail : (d:ℝ)^2*μ.real s ≤ δ/8)
    (hw : 0 ≤ w) (hop : w * radius d (δ/4) ≤ ε) (hF : d*w ≤ F)
    (X : (I → Ω) → Mat d)
    (hx : ∀ x : I → Ω, (∀ i, x i ∉ s) → X x = w • ∑ i, f (x i) • A.B i) :
    (Measure.pi (fun _ : I => μ)).real {x | ε < ‖X x‖ ∨ F < frob (X x)} ≤ 3*δ/8 := by
  have h1 := width_union A hs htail
  have h2 := bernstein ht A.B A.herm A.norm A.variance f hf hf' hu hd
    (show 0 < δ/4 by positivity) (by linarith)
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h1 h2) |>.trans
    (show δ/8+δ/4 ≤ 3*δ/8 by linarith))
  refine measureReal_mono ?_
  intro x hx'
  by_contra h
  simp only [Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq,not_or,not_exists,not_le] at h
  change ε < ‖X x‖ ∨ F < frob (X x) at hx'
  rw [hx _ h.1,norm_smul,Real.norm_of_nonneg hw] at hx'
  exact hx'.elim (not_lt_of_ge ((mul_le_mul_of_nonneg_left h.2.le hw).trans hop))
    (not_lt_of_ge ((frame_bound A _ (fun i => hu _) hw).trans hF))
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
