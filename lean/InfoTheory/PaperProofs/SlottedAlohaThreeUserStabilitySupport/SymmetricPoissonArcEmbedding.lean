import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonCoordinates
import Lean.Util.CollectAxioms

/-! The Poisson conjugate kernel has an actual simple upper arc with
endpoints one and zero. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable def poissonArcPoint (lam s u : ℝ) : ℂ :=
  let X := poissonArcX lam s u
  ⟨X, Real.sqrt (X/(1+u)-X^2)⟩

theorem symmetric_poisson_contour_embedding {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) :
    let E := poissonArcEndpoint lam s
    ContinuousOn (poissonArcPoint lam s) (Icc 0 E) ∧
    InjOn (poissonArcPoint lam s) (Icc 0 E) ∧
    poissonArcPoint lam s 0 = 1 ∧ poissonArcPoint lam s E = 0 ∧
    (∀ u ∈ Ioo 0 E, 0 < (poissonArcPoint lam s u).im ∧
      poissonArcPoint lam s u ∈ ball ((1/2 : ℝ) : ℂ) (1/2) ∧
      Complex.exp ((lam : ℂ)*(poissonArcPoint lam s u-1)) *
        Complex.exp ((lam : ℂ)*(starRingEnd ℂ (poissonArcPoint lam s u)-1)) =
        ((1+2*s*u : ℝ) : ℂ)⁻¹) := by
  obtain ⟨hE,h0,h1,hcoords⟩ := symmetric_poisson_arc_coordinates hl hls hl1
  let E := poissonArcEndpoint lam s
  let X := poissonArcX lam s
  let z := poissonArcPoint lam s
  have hs := hl.trans hls
  have hX : ContinuousOn X (Icc 0 E) := by
    have hlin : ContinuousOn (fun u : ℝ => 1+2*s*u) (Icc 0 E) := by fun_prop
    have hlog := hlin.log (fun u hu => show 1+2*s*u ≠ 0 from by
      have hu0 := hu.1
      positivity)
    exact continuousOn_const.sub (hlog.div_const _)
  have hd : ContinuousOn (fun u : ℝ => 1+u) (Icc 0 E) := by fun_prop
  have hXi := hX.div hd (fun u hu => show 1+u ≠ 0 from by have hu0 := hu.1; positivity)
  have hY := Real.continuous_sqrt.comp_continuousOn (hXi.sub (hX.pow 2))
  have hz_eq (u : ℝ) : z u = (X u : ℂ) + (Real.sqrt (X u/(1+u)-(X u)^2) : ℂ)*I := by
    apply Complex.ext <;> simp [z,poissonArcPoint,X]
  have hz : ContinuousOn z (Icc 0 E) :=
    ((Complex.continuous_ofReal.comp_continuousOn hX).add
      ((Complex.continuous_ofReal.comp_continuousOn hY).mul continuousOn_const)).congr
        (fun u _ => hz_eq u)
  refine ⟨hz, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have hEq : X u = X v := congrArg Complex.re huv
    have heq : (fun t : ℝ => Real.log (1+2*s*t)/(2*lam)) u =
        (fun t : ℝ => Real.log (1+2*s*t)/(2*lam)) v := by
      dsimp only [X,poissonArcX] at hEq
      linarith only [hEq]
    have hL : Real.log (1+2*s*u) = Real.log (1+2*s*v) :=
      (div_left_inj' (show (2*lam : ℝ) ≠ 0 by positivity)).mp heq
    have he := Real.log_injOn_pos (show 1+2*s*u ∈ Ioi (0 : ℝ) by
        have hu0 := hu.1; apply mem_Ioi.mpr; positivity)
      (show 1+2*s*v ∈ Ioi (0 : ℝ) by
        have hv0 := hv.1; apply mem_Ioi.mpr; positivity) hL
    exact (mul_right_cancel₀ (show 2*s ≠ 0 by positivity)) (by linarith only [he])
  · apply Complex.ext <;> simp [poissonArcPoint,h0]
  · apply Complex.ext <;> simp [z,poissonArcPoint,E,h1]
  · intro u hu
    obtain ⟨hX0,_,hY0⟩ := hcoords u hu
    let q := X u/(1+u)
    have hY : (z u).im^2=q-(X u)^2 := Real.sq_sqrt hY0.le
    have hr : (z u).re = X u := rfl
    have hnorm : (z u).normSq=q := by
      rw [Complex.normSq_apply,hr,← pow_two,← pow_two,hY]
      ring
    have hXq : q < X u := by
      apply (div_lt_iff₀ (show 0 < 1+u by have hu0:=hu.1; positivity)).2
      exact (by linarith only [mul_pos hX0 hu.1])
    refine ⟨Real.sqrt_pos.mpr hY0, ?_, ?_⟩
    · apply mem_ball.mpr
      rw [Complex.dist_eq]
      have hsq : (z u-((1/2 : ℝ) : ℂ)).normSq < 1/4 := by
        simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
          Complex.ofReal_re,Complex.ofReal_im,sub_zero,hr,← pow_two,hY]
        linarith only [hXq]
      rw [Complex.normSq_eq_norm_sq] at hsq
      by_contra! hf
      have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hf 2
      nlinarith only [hsq,hle]
    · rw [← Complex.exp_add]
      have he : (lam : ℂ)*(z u-1)+(lam : ℂ)*(starRingEnd ℂ (z u)-1) =
          ((2*lam*(X u-1) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr] <;> ring
      rw [he,← Complex.ofReal_exp,← Complex.ofReal_inv]
      congr 1
      have hzlog : 2*lam*(X u-1) = -Real.log (1+2*s*u) := by
        dsimp [X,poissonArcX]
        field_simp [hl.ne']
        ring
      rw [hzlog,Real.exp_neg,Real.exp_log (show 0 < 1+2*s*u by have hu0 := hu.1; positivity)]

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_poisson_contour_embedding
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
