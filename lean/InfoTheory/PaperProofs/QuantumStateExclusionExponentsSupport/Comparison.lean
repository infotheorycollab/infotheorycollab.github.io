module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.BinaryBlock
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Strictness
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J] {A B : Op J}

theorem op_power_exp (hA : A.PosDef) (s : ℝ) :
    A ^ s = NormedSpace.exp (s • CFC.log A) := by
  have hh := hA.isStrictlyPositive
  have hp : ∀ x ∈ spectrum ℝ A, 0 < x := fun _ hx => hh.spectrum_pos hx
  have hc : ContinuousOn log (spectrum ℝ A) := continuousOn_log.mono fun x hx => (hp x hx).ne'
  have he : IsSelfAdjoint (s • CFC.log A) := by cfc_tac
  rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg,← CFC.real_exp_eq_normedSpace_exp he,
    CFC.log,← cfc_const_mul _ _ A hc]
  refine Eq.trans ?_ (cfc_comp' Real.exp (fun x => s*log x) A (by fun_prop)
    (continuousOn_const.mul hc) (show IsSelfAdjoint A from hA.isHermitian))
  apply cfc_congr
  intro x hx
  simp [rpow_def_of_pos (hp x hx),mul_comm]

theorem op_power_continuous {f : ℝ → Op J} {g : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hp : ∀ t ∈ S, (f t).PosDef) :
    ContinuousOn (fun t => (f t) ^ (g t)) S := by
  have hl : ContinuousOn (fun t => CFC.log (f t)) S :=
    CFC.continuousOn_log.comp hf (fun t ht => ⟨(hp t ht).isHermitian,(hp t ht).isUnit⟩)
  refine ContinuousOn.congr (f := fun t => NormedSpace.exp (g t • CFC.log (f t))) ?_
    (fun t ht => op_power_exp (hp t ht) _)
  let : NormedAlgebra ℚ (Op J) := NormedAlgebra.restrictScalars ℚ ℂ (Op J)
  exact NormedSpace.exp_continuous.comp_continuousOn (hg.smul hl)

theorem op_power_pd (hA : A.PosDef) (s : ℝ) : (A ^ s).PosDef :=
  (IsStrictlyPositive.rpow A s hA.isStrictlyPositive).posDef

omit [DecidableEq J] in
theorem trace_positive [Nonempty J] (hA : A.PosDef) : 0 < A.trace.re := by
  rw [Matrix.trace,Complex.re_sum]
  exact sum_pos (fun i _ => (Complex.pos_iff.mp (hA.diag_pos (i := i))).1) univ_nonempty

theorem sandwich_continuous [Nonempty J] (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn (sandwichProfile A B) (Set.Icc (1/2:ℝ) 1) := by
  let K := Set.Icc (1/2:ℝ) 1
  let W (s : ℝ) := B ^ ((1-s)/(2*s))
  have hw : ContinuousOn W K := by
    refine op_power_continuous (f := fun _ => B) continuousOn_const ?_ (fun _ _ => hB)
    exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.mul continuousOn_id)
      (fun t ht => ne_of_gt (by linarith [ht.1]))
  have hv t : (W t * A * W t).PosDef := sandwich_pd (op_power_pd hB _) hA
  have hc := op_power_continuous ((hw.mul (continuousOn_const (c := A))).mul hw)
    (continuousOn_id (s := K)) (fun t _ => hv t)
  change ContinuousOn (fun t => -log (((W t * A * W t) ^ t).trace.re)) K
  apply ContinuousOn.neg
  apply ContinuousOn.log _ (fun t _ => (trace_positive (op_power_pd (hv t) t)).ne')
  fun_prop

def petzProfile (A B : Op J) (s : ℝ) := -log (((A ^ s) * (B ^ (1-s))).trace.re)

theorem petz_continuous [Nonempty J] (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn (petzProfile A B) (Set.Icc (0:ℝ) 1) := by
  let K := Set.Icc (0:ℝ) 1
  have hc := op_power_continuous (f := fun _ => A) continuousOn_const (continuousOn_id (s := K))
    (fun _ _ => hA)
  have hd := op_power_continuous (f := fun _ => B) continuousOn_const
    ((continuousOn_const (c := (1:ℝ))).sub (continuousOn_id (s := K))) (fun _ _ => hB)
  unfold petzProfile
  apply ContinuousOn.neg
  apply ContinuousOn.log
  · fun_prop
  intro s _
  have hh := trace_positive (sandwich_pd (sqrt_pd (op_power_pd hB (1-s))) (op_power_pd hA s))
  rw [sandwich,trace_mul_cycle,CFC.sqrt_mul_sqrt_self _ (op_power_pd hB _).posSemidef.nonneg,
    trace_mul_comm] at hh
  exact hh.ne'

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
