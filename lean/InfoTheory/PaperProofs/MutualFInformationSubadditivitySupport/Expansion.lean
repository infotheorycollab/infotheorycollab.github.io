import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.First
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Continuous

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def correction (f : ℝ → ℝ) (p : Law X) (A v : X → ℝ) (u : ℝ) :=
  p.E (fun x => (A x-1)*deriv f (path v u x))

def tailCoeff (f : ℝ → ℝ) (p : Law X) (A v : X → ℝ) (u : ℝ) :=
  p.E (fun x => v x*(A x-1)*deriv f (path v u x)) +
  cross p A v * p.E (fun x => f (path v u x)-path v u x*deriv f (path v u x))

theorem K_exact (f : ℝ → ℝ) (ha : p.E A = 1) (v : X → ℝ) (u : ℝ) :
    K f p A (path v u) + correction f p A v u =
    F f p A (path v u) - u*tailCoeff f p A v u := by
  have h : d p (path v u) A = u*cross p A v := by
    rw [d, show cross p (path v u) A = cross p A (path v u) by simp [cross,mul_comm],
      path_cross ha]; ring
  have e : p.E (fun x => path v u x*(A x-1)*deriv f (path v u x)) =
      correction f p A v u + u*p.E (fun x => v x*(A x-1)*deriv f (path v u x)) := by
    rw [correction,← p.mul,← p.add]
    apply p.congr
    intro x _
    unfold path
    ring
  rw [K,T,h,e,tailCoeff]
  ring

theorem tail_zero (hf : f 1 = 0) (p : Law X) (A : X → ℝ) (hv : p.E v = 0) :
    tailCoeff f p A v 0 = 0 := by
  have he (x : X) : v x*(A x-1) = A x*v x - v x := by ring
  simp only [tailCoeff,path_zero,hf,he,p.mul',p.sub,p.const,hv,cross]
  ring

theorem tail_cont (hf : Smooth f) (hc : ContinuousAt (deriv f) 1) (p : Law X) (A v : X → ℝ) :
    ContinuousAt (tailCoeff f p A v) 0 := by
  have e (x : X) : ContinuousAt (fun u => path v u x) 0 := (path_deriv v x).continuousAt
  have h (x : X) : ContinuousAt (fun u => deriv f (path v u x)) 0 :=
    ContinuousAt.comp (g := deriv f) (f := fun u => path v u x) (by simpa using hc) (e x)
  exact (p.cont _ _ (fun x => continuousAt_const.mul (h x))).add
    (continuousAt_const.mul (p.cont _ _ fun x =>
      (ContinuousAt.comp (g := f) (f := fun u => path v u x)
        (by simpa using (hf 1 one_pos).continuousAt) (e x)).sub ((e x).mul (h x))))

theorem scale_deriv {C : ℝ → ℝ} (hc : ContinuousAt C 0) :
    HasDerivAt (fun u => u*C u) (C 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h : u ≠ 0 := hu
  simp [smul_eq_mul,h]

theorem K_expansion (hf : Smooth f) (hc : ContinuousAt (deriv f) 1) (h1 : f 1 = 0)
    (ha : Column p A) (hv : p.E v = 0) :
    HasDerivAt (fun u => K f p A (path v u) + correction f p A v u)
      (T f p A (path v 1)) 0 := by
  simp_rw [K_exact f ha.2]
  simpa only [tail_zero h1 p A hv,sub_zero] using
    (F_deriv hf ha hv).fun_sub (scale_deriv (tail_cont hf hc p A v))

open Lean in
run_cmd do
  for n in #[``correction, ``tailCoeff, ``K_exact, ``tail_zero, ``tail_cont, ``scale_deriv, ``K_expansion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
