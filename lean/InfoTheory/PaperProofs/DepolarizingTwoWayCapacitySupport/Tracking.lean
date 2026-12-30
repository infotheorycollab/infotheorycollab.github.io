import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Yield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def U (x : Bell) := x.a - 1/2
def Y (x : Bell) :=
  √((5/3 * (x.b-fixed.b))^2 + ((x.c-fixed.c) - 5/12*(x.b-fixed.b))^2)
def factor (x : Bell) := (1 - 2*x.b)/x.success

def α : ℝ := 2 * (log (2/Pstar) / log 2)
def δ : ℝ := 1/100000

def Near (x : Bell) : Prop :=
  x.simplex ∧ 0 < x.U ∧ x.U ≤ 2*δ ∧ x.Y ≤ 0.008

/-- Quantitative estimates on a fixed compact neighborhood. -/
structure LocalData : Prop where
  bound : ∀ x : Bell, x.Near → x.U < δ →
    1.2 ≤ x.factor ∧ x.factor ≤ 2 ∧
    x.step.Y ≤ 0.95*x.Y + 10*x.U ∧ 1 ≤ x.H ∧
    |log (x.success/2) + α * log x.factor| ≤ 100*(x.U + x.Y)

def potential (x : Bell) := 110000*x.U - 2100*x.Y
def error (x : Bell) := log x.yieldRate - α * log x.U

variable {x : Bell}

theorem Y_nonneg (x : Bell) : 0 ≤ x.Y := Real.sqrt_nonneg _

theorem U_step (hx : x.simplex) : x.step.U = x.factor * x.U := transverse hx

theorem potential_bounds (hx : x.Near) : -17 ≤ x.potential ∧ x.potential ≤ 3 := by
  obtain ⟨_,hp,hq,hr⟩ := hx
  unfold potential
  unfold δ at hq
  constructor <;> linarith [Y_nonneg x]

theorem advance (h : LocalData) (hx : x.Near) (hu : x.U < δ) :
    x.step.Near ∧ 1.2*x.U ≤ x.step.U ∧
    100*(x.U+x.Y) ≤ x.step.potential-x.potential := by
  obtain ⟨hl,hh,hy,_⟩ := h.bound x hx hu
  obtain ⟨hs,hp,_,hr⟩ := hx
  have ht : 1.2*x.U ≤ x.step.U := by
    rw [U_step hs]
    exact mul_le_mul_of_nonneg_right hl hp.le
  refine ⟨⟨step_simplex hs,by linarith,?_,?_⟩,ht,?_⟩
  · rw [U_step hs]
    exact mul_le_mul hh hu.le hp.le (by norm_num)
  · unfold δ at hu
    linarith
  · unfold potential
    linarith [Y_nonneg x]

theorem backward (h : LocalData) (hx : x.Near) (hu : x.U < δ)
    (hp : 0 < x.step.yieldRate) :
    0 < x.yieldRate ∧ |x.error| ≤ |x.step.error| + (x.step.potential-x.potential) := by
  obtain ⟨hl,_,_,hh,he⟩ := h.bound x hx hu
  have hc : 0 < x.success / 2 := by linarith [lower hx.1]
  have hd : 0 < x.factor := by linarith
  have hf := continue_eq hx.1 hh
  refine ⟨hf.symm ▸ mul_pos hc hp,?_⟩
  have eq : x.error = x.step.error + (log (x.success/2) + α * log x.factor) := by
    unfold error
    rw [hf,Real.log_mul hc.ne' hp.ne',U_step hx.1,Real.log_mul hd.ne' hx.2.1.ne']
    ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (he.trans (advance h hx hu).2.2))

/-- The gain in the bounded potential telescopes, eliminating any
dependence of the log-yield error bound on the exit time. -/
theorem tracking (h : LocalData) (C : ℝ)
    (exit : ∀ z : Bell, z.Near → δ ≤ z.U → 0 < z.yieldRate ∧ |z.error| ≤ C)
    (hx : x.Near) : 0 < x.yieldRate ∧ |x.error| ≤ C + 20 := by
  have aux (n : ℕ) (z : Bell) (hz : z.Near) (hn : δ ≤ (1.2:ℝ)^n*z.U) :
      0 < z.yieldRate ∧ |z.error| ≤ C+3-z.potential := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero,one_mul] at hn
      obtain ⟨hp,he⟩ := exit z hz hn
      exact ⟨hp, by linarith [(potential_bounds hz).2]⟩
    | succ n ih =>
      rcases le_or_gt δ z.U with ht|ht
      · obtain ⟨hp,he⟩ := exit z hz ht
        exact ⟨hp, by linarith [(potential_bounds hz).2]⟩
      obtain ⟨hz',hstep,_⟩ := advance h hz ht
      rw [pow_succ,mul_assoc] at hn
      obtain ⟨hp,he⟩ := ih z.step hz' (hn.trans (mul_le_mul_of_nonneg_left hstep (by positivity)))
      obtain ⟨hpos,ha⟩ := backward h hz ht hp
      exact ⟨hpos, by linarith⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (δ/x.U) (by norm_num : (1:ℝ) < 1.2)
  obtain ⟨hp,he⟩ := aux n x hx ((div_lt_iff₀ hx.2.1).mp hn).le
  exact ⟨hp,by linarith [(potential_bounds hx).1]⟩

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.Y_nonneg, ``Bell.U_step, ``Bell.potential_bounds, ``Bell.advance, ``Bell.backward, ``Bell.tracking] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
