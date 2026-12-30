import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Dynamics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Distortion control by coupling pairs of contexts along the same word. -/
noncomputable section
open Matrix Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {step : ι → Bool → ι} {p : ι → Bool → ℝ}
variable {r : ι → ℝ} {t D : ℝ}

theorem coupled_ratio (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition step p *ᵥ r = t • r)
    (hp : ∀ i a, 0 < p i a) (hd : ∀ i j a, p i a ≤ exp D * p j a)
    (m : ℕ) (i j : ι)
    (h : ∀ w : List Bool, w.length = m → w.foldl step i = w.foldl step j) :
    r i ≤ exp (m * D) * r j := by
  have row (x : ι) :
      p x false * r (step x false) + p x true * r (step x true) = t * r x := by
    rw [← transition_apply, he]
    rfl
  induction m generalizing i j with
  | zero =>
    have hij : i = j := h [] rfl
    simp [hij]
  | succ m ih =>
    have ha (a : Bool) :
        p i a * r (step i a) ≤ exp ((↑(m+1:ℕ):ℝ) * D) * (p j a * r (step j a)) := by
      have hh := ih (step i a) (step j a) (fun w hw => h (a::w) (by simp [hw]))
      refine (mul_le_mul (hd i j a) hh (hr _).le (mul_pos (exp_pos _) (hp _ _)).le).trans_eq ?_
      rw [Nat.cast_add_one, add_mul, one_mul, exp_add]
      ring
    apply le_of_mul_le_mul_left _ ht
    rw [mul_left_comm t, ← row, ← row, mul_add]
    exact add_le_add (ha false) (ha true)

theorem eigen_bounds [Nonempty ι] (_ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition step p *ᵥ r = t • r)
    (hb : ∀ i a, exp (-D)/2 ≤ p i a ∧ p i a ≤ exp D/2) :
    exp (-D) ≤ t ∧ t ≤ exp D := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image r Finset.univ_nonempty
  have row (x : ι) := congrFun he x
  simp only [transition_apply, Pi.smul_apply, smul_eq_mul] at row
  have hl (a : Bool) := mul_le_mul (hb i a).1 (hi (step i a) (Finset.mem_univ _))
    (hr _).le ((div_pos (exp_pos _) (by norm_num)).le.trans (hb i a).1)
  have hu (a : Bool) := mul_le_mul (hb j a).2 (hj (step j a) (Finset.mem_univ _))
    (hr _).le (div_pos (exp_pos _) (by norm_num)).le
  exact ⟨le_of_mul_le_mul_right (by linarith [hl false,hl true,row i]) (hr i),
    le_of_mul_le_mul_right (by linarith [hu false,hu true,row j]) (hr j)⟩

open Lean in
run_cmd do
  for nm in #[``coupled_ratio, ``eigen_bounds] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
end
