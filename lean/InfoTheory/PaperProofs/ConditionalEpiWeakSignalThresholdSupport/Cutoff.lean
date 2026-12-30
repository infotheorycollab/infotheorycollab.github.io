import Mathlib.Tactic.FieldSimp
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Variational
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Algebra.ConstMulAction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped Topology

open scoped ContDiff RealInnerProductSpace
namespace CR
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def bump : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩

def base (L : E →L[ℝ] ℝ) (x : E) := (bump (E := E)) x * L x

def test (L : E →L[ℝ] ℝ) (a : E) (n : ℕ) (x : E) : ℝ :=
  ((n:ℝ)+1) • base L (((n:ℝ)+1)⁻¹ • (x - a))

variable (L : E →L[ℝ] ℝ) (a : E) (n : ℕ)

theorem base_smooth : ContDiff ℝ ∞ (base L) :=
  (bump (E := E)).contDiff.mul L.contDiff

theorem base_compact : HasCompactSupport (base L) :=
  (bump (E := E)).hasCompactSupport.mul_right (f' := fun y => L y)

theorem test_smooth : ContDiff ℝ ∞ (test L a n) :=
  (contDiff_const (c := (n:ℝ)+1)).smul ((base_smooth L).comp
    ((contDiff_const (c := ((n:ℝ)+1)⁻¹)).smul (contDiff_id.sub (contDiff_const (c := a)))))

theorem test_compact : HasCompactSupport (test L a n) := by
  have hs := (base_compact L).comp_smul (by positivity : ((n:ℝ)+1)⁻¹ ≠ 0)
  have ht : HasCompactSupport (fun x => base L (((n:ℝ)+1)⁻¹ • (x-a))) := by
    simp only [sub_eq_add_neg]
    exact hs.comp_homeomorph (Homeomorph.addRight (-a))
  exact ht.smul_left (f := fun _ => (n:ℝ)+1)

theorem test_formula (x : E) :
    test L a n x = (bump (E := E)) (((n:ℝ)+1)⁻¹ • (x-a)) * L (x-a) := by
  simp only [test,base,map_smul,smul_eq_mul]
  field_simp

theorem bounded (x : E) : ‖test L a n x‖ ≤ ‖L (x-a)‖ := by
  rw [test_formula,norm_mul,Real.norm_of_nonneg (bump (E := E)).nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (bump (E := E)).le_one

theorem derivative (x : E) :
    fderiv ℝ (test L a n) x =
      fderiv ℝ (base L) (((n:ℝ)+1)⁻¹ • (x-a)) := by
  let c := (n:ℝ)+1
  have hc : c ≠ 0 := by unfold c; positivity
  have hu := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul c⁻¹
  have hg := (((base_smooth L).differentiable (by simp) (c⁻¹ • (x-a))).hasFDerivAt.comp x hu).const_smul c
  change fderiv ℝ (fun y => c • (base L ∘ fun z => c⁻¹ • (id z-a)) y) x = _
  refine hg.fderiv.trans ?_
  ext y
  simp [c,smul_smul,show (n:ℝ)+1 ≠ 0 from hc]

theorem uniform : ∃ M : ℝ, ∀ n x, ‖fderiv ℝ (test L a n) x‖ ≤ M := by
  obtain ⟨M,hM⟩ := ((base_smooth L).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((base_compact L).fderiv ℝ)
  exact ⟨M,fun n x => by rw [derivative]; exact hM _⟩

theorem exact_near (x : E) :
    ∀ᶠ n : ℕ in atTop, test L a n =ᶠ[𝓝 x] (fun y => L (y-a)) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ • (x-a)) atTop (𝓝 0) := by
    simpa using (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop.smul
      (tendsto_const_nhds (x := x-a))
  have hh := h.eventually (Metric.ball_mem_nhds (0:E) (bump (E := E)).rIn_pos)
  filter_upwards [hh] with n hn
  have ht : Continuous (fun y => ((n:ℝ)+1)⁻¹ • (y-a)) :=
    continuous_const.smul (continuous_id.sub continuous_const)
  filter_upwards [ht.continuousAt.eventually ((bump (E := E)).eventuallyEq_one_of_mem_ball hn)] with y hy
  rw [test_formula,show (bump (E := E)) (((n:ℝ)+1)⁻¹ • (y-a)) = 1 from hy,one_mul]

end CR

open Lean in
run_cmd do
  for n in #[``CR.base_smooth, ``CR.base_compact, ``CR.test_smooth, ``CR.test_compact, ``CR.test_formula, ``CR.bounded, ``CR.derivative, ``CR.uniform, ``CR.exact_near] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
