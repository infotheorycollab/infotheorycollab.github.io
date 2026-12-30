import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartDimension

/-! The harmonic family has two independent parameters. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def symmetricHarmonicParameters : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Icc 0 1

def symmetricHarmonicMap {N : ℕ} (x : ℝ × ℝ) (i : Fin N) : ℝ :=
  x.1 / (1 + (i.val : ℝ) * x.2)

def symmetricHarmonicRead {N : ℕ} (hN : 2 ≤ N) (q : Fin N → ℝ) : ℝ × ℝ :=
  (q ⟨0,by omega⟩, q ⟨0,by omega⟩ / q ⟨1,by omega⟩ - 1)

theorem symmetricHarmonic_leftInvOn {N : ℕ} (hN : 2 ≤ N) :
    LeftInvOn (symmetricHarmonicRead hN) symmetricHarmonicMap symmetricHarmonicParameters := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  have hden : 0 < 1+b := by linarith [hb.1]
  apply Prod.ext
  · simp [symmetricHarmonicRead, symmetricHarmonicMap]
  · simp only [symmetricHarmonicRead, symmetricHarmonicMap, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul]
    field_simp [ha.1.ne',hden.ne']
    ring

theorem symmetricHarmonic_dimension {N : ℕ} (hN : 2 ≤ N) :
    dimH ((symmetricHarmonicMap (N := N)) '' symmetricHarmonicParameters) = 2 := by
  let s := symmetricHarmonicParameters
  let u : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have hf : DifferentiableOn ℝ (symmetricHarmonicMap (N := N)) s := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro i
    have hc : 0 < 1 + (i.val : ℝ)*x.2 := by positivity [hx.2.1]
    have hfst : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1) x :=
      differentiable_fst.differentiableAt
    have hden : DifferentiableAt ℝ (fun z : ℝ × ℝ => 1 + (i.val : ℝ) * z.2) x := by
      fun_prop
    change DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1 / (1 + (i.val : ℝ) * z.2)) x
    simp only [div_eq_mul_inv]
    exact hfst.mul (hden.inv hc.ne')
  have hg : DifferentiableOn ℝ (symmetricHarmonicRead hN) (symmetricHarmonicMap '' u) := by
    rintro q ⟨x,hx,rfl⟩
    have hc : (symmetricHarmonicMap (N := N) x) ⟨1,by omega⟩ ≠ 0 := by
      exact (div_pos hx.1.1 (by positivity [hx.2.1])).ne'
    apply DifferentiableAt.differentiableWithinAt
    unfold symmetricHarmonicRead
    fun_prop
  have hu : IsOpen u := isOpen_Ioo.prod isOpen_Ioo
  have hn : u.Nonempty := ⟨(1/2,1/2), by norm_num [u]⟩
  have hs : u ⊆ s := fun _ hx => ⟨⟨hx.1.1,hx.1.2.le⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩
  have hd := chart_dimH_of_leftInvOn hf hg hu hn hs ((symmetricHarmonic_leftInvOn hN).mono hs)
  simpa [Module.finrank_prod, Module.finrank_self] using hd

open Lean Elab Command in
run_cmd do
  for n in [``symmetricHarmonic_leftInvOn, ``symmetricHarmonic_dimension] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
