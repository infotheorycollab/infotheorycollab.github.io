import InfoTheory.Known.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Midpoint

lemma log_ratio {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : log x ≤ 2 * (x-1) / (1+x) := by
  let f : ℝ → ℝ := fun t => log t - 2*(t-1)/(1+t)
  have hf (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (t⁻¹ - (2*(1+t)-2*(t-1))/(1+t)^2) t := by
    have hd := ((hasDerivAt_id' t).sub_const 1).const_mul 2
    have hg := (hasDerivAt_id' t).const_add 1
    simpa only [f,Pi.sub_def,Pi.div_def,mul_one] using (hasDerivAt_log ht.ne').sub
      (hd.div hg (show 1+t ≠ 0 by positivity))
  have hm : MonotoneOn f (Ioi (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hp : 0 < t := interior_subset ht
    rw [(hf t hp).deriv]
    field_simp
    nlinarith [sq_nonneg (1-t)]
  have h := hm hx.1 (show (1:ℝ) ∈ Ioi 0 by simp) hx.2
  simp only [f,log_one,sub_self,mul_zero,zero_div] at h
  exact sub_nonpos.mp h

def den (x t : ℝ) := 1-t+t*x
def node (a b : ℝ) := (a+b)/2

lemma pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < den x t := by
  unfold den
  rcases ht.2.eq_or_lt with e|e
  · simpa [e] using hx
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (mul_nonneg ht.1 hx.le)

lemma segment {x a b : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    log (den x b) - log (den x a) ≤
      (b-a)/node a b * (1 - (den x (node a b))⁻¹) := by
  have hu := pos hx.1 ⟨ha,hab.le.trans hb⟩
  have hv := pos hx.1 ⟨ha.trans hab.le,hb⟩
  have hm : 0 < node a b := by unfold node; linarith
  have hn := pos hx.1 ⟨hm.le,by unfold node;linarith⟩
  have hle : den x b ≤ den x a := by
    unfold den
    linarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hx.2)]
  rw [← log_div hv.ne' hu.ne']
  refine (log_ratio ⟨div_pos hv hu,(div_le_one hu).mpr hle⟩).trans_eq ?_
  have hh : 0 < 1 + den x b / den x a := by positivity
  field_simp
  unfold den node
  ring

/-- A partition represented by its endpoints a(0),...,a(m). -/
structure Grid where
  m : ℕ
  a : ℕ → ℝ
  first : a 0 = 0
  last : a m = 1
  step : ∀ j < m, 0 ≤ a j ∧ a j < a (j+1) ∧ a (j+1) ≤ 1

def Grid.t (g : Grid) (j : ℕ) := node (g.a j) (g.a (j+1))
def Grid.weight (g : Grid) (j : ℕ) := (g.a (j+1) - g.a j) / g.t j

lemma Grid.valid (g : Grid) {j : ℕ} (hj : j < g.m) : g.t j ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := g.step j hj
  unfold t node
  constructor <;> linarith

lemma Grid.positive (g : Grid) {j : ℕ} (hj : j < g.m) : 0 < g.weight j :=
  div_pos (sub_pos.mpr (g.step j hj).2.1) (g.valid hj).1

theorem scalar (g : Grid) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    log x ≤ ∑ j ∈ Finset.range g.m, g.weight j * (1 - (den x (g.t j))⁻¹) := by
  have hu := Finset.sum_le_sum (s := Finset.range g.m) (fun j hj =>
    let h := g.step j (Finset.mem_range.mp hj)
    segment hx h.1 h.2.1 h.2.2)
  rw [Finset.sum_range_sub (fun j => log (den x (g.a j)))] at hu
  simpa only [g.first,g.last,Grid.weight,Grid.t,den,sub_zero,zero_mul,add_zero,sub_self,one_mul,
    zero_add,log_one] using hu

end Midpoint

open Lean in
run_cmd do
  for n in #[``Midpoint.scalar] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
