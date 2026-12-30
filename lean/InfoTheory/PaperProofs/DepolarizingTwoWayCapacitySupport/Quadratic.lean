import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Elevation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

/-- Exact second-order expansion with a continuous coefficient at the base point. -/
def Expansion (f : ℝ → ℝ) (q a b d : ℝ) : Prop :=
  ∃ h : ℝ → ℝ, ContinuousAt h q ∧ h q = d ∧
    ∀ x, f x = a + b*(x-q) + (x-q)^2*h x

namespace Expansion

variable {f g : ℝ → ℝ} {q a b d u v w : ℝ}

theorem constant (q a : ℝ) : Expansion (fun _ => a) q a 0 0 :=
  ⟨fun _ => 0,continuousAt_const,rfl,fun _ => by ring⟩

theorem affine (q a b : ℝ) :
    Expansion (fun x => a + b*(x-q)) q a b 0 :=
  ⟨fun _ => 0,continuousAt_const,rfl,fun _ => by ring⟩

theorem at_base (hf : Expansion f q a b d) : f q = a := by
  obtain ⟨h,_,_,he⟩ := hf
  simpa using he q

theorem plus (hf : Expansion f q a b d) (hg : Expansion g q u v w) :
    Expansion (fun x => f x+g x) q (a+u) (b+v) (d+w) := by
  obtain ⟨h,hc,hd,he⟩ := hf
  obtain ⟨k,kc,kd,ke⟩ := hg
  exact ⟨fun x => h x+k x,hc.add kc,by simp only [hd,kd],fun x => by simp only [he,ke];ring⟩

theorem times (hf : Expansion f q a b d) (hg : Expansion g q u v w) :
    Expansion (fun x => f x*g x) q (a*u) (a*v+b*u) (a*w+b*v+d*u) := by
  obtain ⟨h,hc,hd,he⟩ := hf
  obtain ⟨k,kc,kd,ke⟩ := hg
  refine ⟨fun x => a*k x+b*v+h x*u+(x-q)*(b*k x+h x*v)+(x-q)^2*(h x*k x),
    by fun_prop,by simp [hd,kd],fun x => ?_⟩
  simp only [he,ke]
  ring

theorem scale (hf : Expansion f q a b d) (z : ℝ) :
    Expansion (fun x => z*f x) q (z*a) (z*b) (z*d) := by
  simpa only [zero_mul,add_zero] using (constant q z).times hf

theorem power (hf : Expansion f q a b d) (ha : a ≠ 0) (n : ℕ) :
    Expansion (fun x => f x^n) q (a^n) (a^n*n*b/a)
      (a^n*(n*d/a+n*(n-1)*b^2/(2*a^2))) := by
  induction n with
  | zero => simpa using constant q 1
  | succ n ih =>
    simp only [pow_succ]
    convert ih.times hf using 1 <;> push_cast <;> field_simp <;> ring

theorem unique (hf : Expansion f q a b d) (hg : Expansion f q a v w) : b=v ∧ d=w := by
  obtain ⟨h,hc,hd,he⟩ := hf
  obtain ⟨k,kc,kd,ke⟩ := hg
  have heq : (fun x => b+(x-q)*h x) =ᶠ[𝓝[>] q] (fun x => v+(x-q)*k x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show q < x from hx).ne')
    linarith only [he x, ke x]
  have h₁ : ContinuousAt (fun x => b+(x-q)*h x) q := by fun_prop
  have h₂ : ContinuousAt (fun x => v+(x-q)*k x) q := by fun_prop
  have h₃ := tendsto_nhds_unique ((h₁.continuousWithinAt (s := Set.Ioi q)).tendsto.congr' heq)
    (h₂.continuousWithinAt (s := Set.Ioi q))
  have hb : b=v := by simpa using h₃
  have heq' : h =ᶠ[𝓝[>] q] k := by
    filter_upwards [heq,self_mem_nhdsWithin] with x hx hh
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show q < x from hh).ne')
    rw [hb] at hx
    exact add_left_cancel hx
  have h₄ := tendsto_nhds_unique ((hc.continuousWithinAt (s := Set.Ioi q)).tendsto.congr' heq')
    (kc.continuousWithinAt (s := Set.Ioi q))
  exact ⟨hb,hd.symm.trans (h₄.trans kd)⟩

end Expansion
end PPT

open Lean in
run_cmd do
  for n in #[``PPT.Expansion.constant, ``PPT.Expansion.affine, ``PPT.Expansion.at_base, ``PPT.Expansion.plus, ``PPT.Expansion.times, ``PPT.Expansion.scale, ``PPT.Expansion.power, ``PPT.Expansion.unique] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
