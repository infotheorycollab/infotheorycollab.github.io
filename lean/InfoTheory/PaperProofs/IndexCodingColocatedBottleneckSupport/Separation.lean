import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.CoefficientMass
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RootGap

def Nonzero (P : Poly) := ∃ x, evalAt P x ≠ 0

theorem gap (P : Poly) (hp : Nonzero P) {u : ℝ} (hu : u ≠ 0)
    (hr : evalAt P u = 0) : 1/(1+((sums P).2:ℝ)) ≤ |u| := by
  induction P with
  | nil => obtain ⟨x,hx⟩ := hp; exact (hx rfl).elim
  | cons c P ih =>
    rw [eval_cons] at hr
    change 1 / (1 + (↑(if c.1 = c.2 then (sums P).2 else (sums P).1):ℝ)) ≤ _
    by_cases hz : c.1 = c.2
    · rw [ite_eq_left hz]
      have hc : c.value = 0 := by simp [SignedCode.value,hz]
      rw [hc,Int.cast_zero,zero_add] at hr
      apply ih _ (Or.resolve_left (mul_eq_zero.mp hr) hu)
      obtain ⟨x,hx⟩ := hp
      refine ⟨x,fun he => hx ?_⟩
      simp [hc,he]
    rw [ite_eq_right hz,div_le_iff₀ (by positivity)]
    rcases le_total 1 |u| with h|h
    · exact h.trans (le_mul_of_one_le_right (abs_nonneg _) (by simp))
    have hm : 1 ≤ magnitude c := by unfold magnitude; omega
    have he : (c.value:ℝ) = -(u * evalAt P u) := by linarith
    have hl : (1:ℝ) ≤ magnitude c := by exact_mod_cast hm
    rw [magnitude_eq,he,abs_neg,abs_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left
      ((mass_bound P u h).trans (by simp)) (abs_nonneg _))

theorem separation (k : Coeff) (P : Poly) (hp : Nonzero P)
    {r : ℝ} (hne : r ≠ k.value) (hr : evalAt P r = 0) :
    0 < (1:ℝ)/denominator k P ∧ 1/(denominator k P:ℝ) ≤ |r-k.value| := by
  have hd := denominator_pos k P
  refine ⟨by positivity,?_⟩
  rw [denominator,Nat.cast_add,Nat.cast_one]
  apply gap _ _ (sub_ne_zero.mpr hne)
  · rw [eval_shift,show (k.value:ℝ)+(r-k.value) = r by ring,hr]
  obtain ⟨x,hx⟩ := hp
  exact ⟨x-k.value,by rw [eval_shift,show (k.value:ℝ)+(x-k.value) = x by ring]; exact hx⟩

end RootGap

open Lean in
run_cmd do
  for n in #[``RootGap.Nonzero, ``RootGap.gap, ``RootGap.separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
