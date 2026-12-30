import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenPool
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Theorem 1, Case A. First-order tilted mean and continuity of the
second moment for the actual finite rows. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z]

private theorem tiltScale :
    Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹) atTop (𝓝[>] (0:ℝ)) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem multiWardenTilt_pmf_limit (Q : ProbDist Z) (f : Z → ℝ) (z : Z) :
    Tendsto (fun n : ℕ => (multiWardenTilt Q (fun a => f a / √(n:ℝ))).pmf z)
      atTop (𝓝 (Q.pmf z)) := by
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h (a) : Tendsto (fun n : ℕ => Q.pmf a * exp (f a / √(n:ℝ))) atTop (𝓝 (Q.pmf a)) := by
    simpa only [Real.exp_zero,mul_one] using
      ((tendsto_const_nhds (x := f a)).div_atTop hs).rexp.const_mul (Q.pmf a)
  have hd := tendsto_finsetSum univ (fun a _ => h a)
  rw [Q.sum_one] at hd
  have hr := (h z).div hd one_ne_zero
  rw [div_one] at hr
  exact hr

theorem multiWardenTilt_first (Q : ProbDist Z) (f g : Z → ℝ)
    (hg : finiteMean Q g = 0) :
    Tendsto (fun n : ℕ => √(n:ℝ) *
      finiteMean (multiWardenTilt Q (fun a => f a / √(n:ℝ))) g)
      atTop (𝓝 (finiteMean Q (fun a => f a * g a))) := by
  let F := fun a (t : ℝ) => Q.pmf a * exp (f a * t) * g a
  have h (a) : HasDerivAt (F a) (Q.pmf a * (f a * g a)) 0 := by
    have h' := ((((hasDerivAt_id' (0:ℝ)).const_mul (f a)).exp).const_mul (Q.pmf a)).mul_const (g a)
    simpa only [mul_zero,Real.exp_zero,one_mul,mul_one,mul_assoc,F] using h'
  have hs : HasDerivAt (fun t => ∑ a, F a t) (finiteMean Q (fun a => f a * g a)) 0 :=
    HasDerivAt.fun_sum fun a _ => h a
  have he : ∑ a, F a 0 = 0 := by
    simpa only [F,mul_zero,Real.exp_zero,mul_one,finiteMean] using hg
  have hnum := hs.tendsto_slope_zero_right.comp tiltScale
  simp only [Function.comp_def,zero_add,he,sub_zero,inv_inv,smul_eq_mul] at hnum
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hm (a) : Tendsto (fun n : ℕ => Q.pmf a * exp (f a / √(n:ℝ))) atTop (𝓝 (Q.pmf a)) := by
    simpa only [Real.exp_zero,mul_one] using
      ((tendsto_const_nhds (x := f a)).div_atTop ht).rexp.const_mul (Q.pmf a)
  have hd := tendsto_finsetSum univ (fun a _ => hm a)
  rw [Q.sum_one] at hd
  have hr := hnum.div hd one_ne_zero
  rw [div_one] at hr
  apply hr.congr'
  filter_upwards with n
  simp only [Pi.div_apply,finiteMean,multiWardenTilt,multiWardenMGF,F,div_mul_eq_mul_div,
    ← sum_div,← mul_div_assoc,← div_eq_mul_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem multiWardenTilt_cov_limit (Q : ProbDist Z) (f : Z → ℝ) (G : Z → E) (t : E) :
    Tendsto (fun n : ℕ =>
      multiWardenCov (multiWardenTilt Q (fun a => f a / √(n:ℝ))) G t t)
      atTop (𝓝 (multiWardenCov Q G t t)) := by
  let P := fun n : ℕ => multiWardenTilt Q (fun a => f a / √(n:ℝ))
  have hm : Tendsto (fun n => ∑ a, (P n).pmf a • G a) atTop (𝓝 (∑ a, Q.pmf a • G a)) :=
    tendsto_finsetSum univ fun a _ => (multiWardenTilt_pmf_limit Q f a).smul tendsto_const_nhds
  refine tendsto_finsetSum univ fun z _ => ?_
  have h := (tendsto_const_nhds (x := t)).inner (𝕜 := ℝ) ((tendsto_const_nhds (x := G z)).sub hm)
  exact (multiWardenTilt_pmf_limit Q f z).mul (h.mul h)

/-- The first moment along each frequency converges to s⟨t,g⟩. -/
theorem multiWardenTilt_projected [DecidableEq Z] (Q : ProbDist Z)
    (g t : EuclideanSpace ℝ Z) (s : ℝ) :
    let G := multiWardenEval Q
    let P := fun n => multiWardenTilt Q (multiWardenTiltScore Q g s n)
    Tendsto (fun n : ℕ => √(n:ℝ) * finiteMean (P n) (fun z => ⟪t,G z⟫_ℝ))
      atTop (𝓝 (s * multiWardenCov Q G t g)) := by
  intro G P
  have hzero : (∑ z, Q.pmf z • G z) = 0 := by
    unfold G
    rw [multiWardenEval_mean]
    apply PiLp.ext
    intro z
    change (Q.pmf z - Q.pmf z) / √(Q.pmf z) = 0
    simp
  have hm : finiteMean Q (fun z => ⟪t,G z⟫_ℝ) = 0 := by
    simp only [finiteMean,← real_inner_smul_right,← inner_sum,hzero,inner_zero_right]
  have he : s * multiWardenCov Q G t g =
      finiteMean Q (fun z => (s * ⟪g,G z⟫_ℝ) * ⟪t,G z⟫_ℝ) := by
    simp only [multiWardenCov,hzero,sub_zero,finiteMean,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact multiWardenTilt_first Q (fun z => s * ⟪g,G z⟫_ℝ) _ hm

end

open Lean in
run_cmd do
  for decl in [``tiltScale, ``multiWardenTilt_pmf_limit, ``multiWardenTilt_first,
      ``multiWardenTilt_cov_limit, ``multiWardenTilt_projected] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
