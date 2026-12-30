import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Character

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {f : ℝ → ℝ}

namespace Duo
variable {t : ℝ}

def small (t : ℝ) := 0 < t ∧ t < 1
def b (t : ℝ) := (1-t)/(1-t^3)
def big (t : ℝ) := 1/t^2
def A (t : ℝ) := pair (big t) (b t)
def c (t : ℝ) := t*((1-t^3)*(b t*b t))+1
def low (t : ℝ) := t*(b t*b t)/c t
def high (t : ℝ) := 1/(t^3*c t)

theorem eventually_small : ∀ᶠ t in 𝓝[>] (0:ℝ), small t := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with t ht hu
  exact ⟨ht,hu⟩

theorem bulk_pos (h : small t) : 0 < 1-t^3 := by
  have e := pow_lt_one₀ h.1.le h.2 (by decide : (3:ℕ) ≠ 0)
  linarith

theorem b_pos (h : small t) : 0 < b t := div_pos (sub_pos.mpr h.2) (bulk_pos h)
theorem c_pos (h : small t) : 0 < c t :=
  add_pos (mul_pos h.1 (mul_pos (bulk_pos h) (mul_pos (b_pos h) (b_pos h)))) one_pos

def law (h : small t) := two (pow_pos h.1 3) (bulk_pos h)

theorem expect (h : small t) (g : Bool → ℝ) :
    (law h).E g = (1-t^3)*g false + t^3*g true := by
  rw [law,two_E,show t^3+(1-t^3)=1 by ring,div_one,add_comm]

theorem col (h : small t) : Column (law h) (Duo.A t) := by
  constructor
  · intro i
    cases i
    · exact b_pos h
    · exact div_pos one_pos (pow_pos h.1 _)
  · rw [expect]
    change (1-t^3)*b t + t^3*big t = 1
    rw [b,mul_div_cancel₀ _ (bulk_pos h).ne',big]
    have ht := h.1
    field_simp
    ring

theorem cross_eq (h : small t) : cross (law h) (Duo.A t) (Duo.A t) = c t/t := by
  rw [cross,expect]
  change (1-t^3)*(b t*b t)+t^3*(big t*big t) = _
  unfold big c
  have ht := h.1
  field_simp

theorem low_eq (h : small t) : b t*b t/(c t/t) = low t := by
  unfold low
  rw [div_div_eq_mul_div]
  ring

theorem high_eq (h : small t) : big t*big t/(c t/t) = high t := by
  unfold big high
  have ht := h.1
  have hc := c_pos h
  field_simp

end Duo

open Lean in
run_cmd do
  for n in #[``Duo.small, ``Duo.b, ``Duo.big, ``Duo.A, ``Duo.c, ``Duo.low, ``Duo.high, ``Duo.eventually_small, ``Duo.bulk_pos, ``Duo.b_pos, ``Duo.c_pos, ``Duo.law, ``Duo.expect, ``Duo.col, ``Duo.cross_eq, ``Duo.low_eq, ``Duo.high_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
