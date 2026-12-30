import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Gap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def Smooth (f : ℝ → ℝ) := ∀ x, 0 < x → DifferentiableAt ℝ f x

def path (v : X → ℝ) (u : ℝ) (x : X) := 1 + u*v x
def shift (A : X → ℝ) (x : X) := A x-1

@[simp] theorem path_zero (v : X → ℝ) : path v 0 = fun _ => 1 := by ext; simp [path]
@[simp] theorem path_shift (A : X → ℝ) : path (shift A) 1 = A := by ext; simp [path,shift]
@[simp] theorem shift_path (v : X → ℝ) : shift (path v 1) = v := by ext; simp [path,shift]

theorem shift_mean (ha : p.E A = 1) : p.E (shift A) = 0 := by unfold shift; simp [shift,Law.sub,ha]

theorem path_mean (hv : p.E v = 0) (u : ℝ) : p.E (path v u) = 1 := by
  unfold path; simp [path,Law.add,Law.mul,hv]

theorem path_cross (ha : p.E A = 1) (v : X → ℝ) (u : ℝ) :
    cross p A (path v u) = 1 + u*cross p A v := by
  have h (x : X) : A x*path v u x = A x + u*(A x*v x) := by unfold path; ring
  simp only [cross,h,Law.add,Law.mul,ha]

theorem cross_shift (ha : p.E A = 1) (B : X → ℝ) : cross p A (shift B) = d p A B := by
  simp [cross,shift,d,mul_sub,Law.sub,ha]

theorem path_pos (v : X → ℝ) : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x, 0 < path v u x := by
  rw [Filter.eventually_all]
  intro x
  exact (show ContinuousAt (fun u => path v u x) 0 by unfold path; fun_prop).eventually
    (lt_mem_nhds (show (0:ℝ) < path v 0 x by simp))

theorem Law.derivative (p : Law X) (g : ℝ → X → ℝ) (t : ℝ) (a : X → ℝ)
    (hg : ∀ x, HasDerivAt (fun u => g u x) (a x) t) :
    HasDerivAt (fun u => p.E (g u)) (p.E a) t :=
  HasDerivAt.fun_sum (fun i _ => (hg i).const_mul (p.w i))

theorem Law.cont (p : Law X) (g : ℝ → X → ℝ) (t : ℝ)
    (hg : ∀ x, ContinuousAt (fun u => g u x) t) :
    ContinuousAt (fun u => p.E (g u)) t :=
  tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (hg i).tendsto)

theorem path_deriv (v : X → ℝ) (x : X) :
    HasDerivAt (fun u => path v u x) (v x) 0 := by
  simpa [path] using ((hasDerivAt_id' (0:ℝ)).mul_const (v x)).const_add 1

open Lean in
run_cmd do
  for n in #[``Smooth, ``path, ``shift, ``path_zero, ``path_shift, ``shift_path, ``shift_mean, ``path_mean, ``path_cross, ``cross_shift, ``path_pos, ``Law.derivative, ``Law.cont, ``path_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
