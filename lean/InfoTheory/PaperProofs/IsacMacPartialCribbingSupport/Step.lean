import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Process
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset

def tangentSlope (p q : ℝ) := deriv (fun x => F x q) p

def jump (p q r s : ℝ) := max (max r s - max p q) 0 ^ 3

theorem single {p q r : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (he : p = 0 ∨ p = 1 → r = p) :
    F r q + coeff * jump p q r q ≤ F p q + tangentSlope p q * (r-p) := by
  by_cases h : p = 0 ∨ p = 1
  · simp [he h,jump]
  push Not at h
  have hi : p ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hp.1 h.1.symm,lt_of_le_of_ne hp.2 h.2⟩
  have hk : max (max r q - max p q) 0 = max (r-max p q) 0 := by
    rcases le_total r q with hu|hu
    · rw [max_eq_right hu,max_eq_right (sub_nonpos.mpr (le_max_right p q)),
        max_eq_right (sub_nonpos.mpr (hu.trans (le_max_right p q)))]
    rw [max_eq_left hu]
  unfold jump tangentSlope
  rw [hk]
  linarith only [tangent hq hi hr]

theorem joint {p q r s : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (he : p = 0 ∨ p = 1 → r = p) (hf : q = 0 ∨ q = 1 → s = q)
    (ht : r = p ∨ s = q) :
    F r s + coeff * jump p q r s ≤
      F p q + tangentSlope p q * (r-p) + tangentSlope q p * (s-q) := by
  rcases ht with rfl|rfl
  · rw [symm r s,symm r q,sub_self,mul_zero,add_zero]
    simpa only [jump,max_comm q r,max_comm s r] using single hq hp hs hf
  simpa using single hp hq hr he

namespace Process
variable {L : Type} [Fintype L] {t : ℕ} (P : Process L t)

def value (i : ℕ) (l : L) := F (P.p i l) (P.q i l)
def inc (i : ℕ) (l : L) := jump (P.p i l) (P.q i l) (P.p (i+1) l) (P.q (i+1) l)

theorem step (i : ℕ) (hi : i < t) :
    P.E (P.value (i+1)) + coeff * P.E (P.inc i) ≤ P.E (P.value i) := by
  have a : P.E (fun l => tangentSlope (P.p i l) (P.q i l)*(P.p (i+1) l-P.p i l)) = 0 :=
    P.balanceP i hi tangentSlope
  have b : P.E (fun l => tangentSlope (P.q i l) (P.p i l)*(P.q (i+1) l-P.q i l)) = 0 :=
    P.balanceQ i hi (fun x y => tangentSlope y x)
  suffices h : P.E (P.value (i+1)) + coeff * P.E (P.inc i) ≤ P.E (P.value i) +
      P.E (fun l => tangentSlope (P.p i l) (P.q i l)*(P.p (i+1) l-P.p i l)) +
      P.E (fun l => tangentSlope (P.q i l) (P.p i l)*(P.q (i+1) l-P.q i l)) by
    simpa only [a,b,add_zero] using h
  rw [← scale,← add,← add,← add]
  apply mono
  intro l hw
  exact joint (P.rangeP i l) (P.rangeQ i l) (P.rangeP _ l) (P.rangeQ _ l)
    (freeze P.nn (P.rangeP _) (fun f => P.balanceP i hi (fun x _ => f x)) hw)
    (freeze P.nn (P.rangeQ _) (fun f => P.balanceQ i hi (fun _ y => f y)) hw) (P.turn i hi l)

end Process
open Lean in
run_cmd do
  for n in #[``single, ``joint, ``Process.step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
