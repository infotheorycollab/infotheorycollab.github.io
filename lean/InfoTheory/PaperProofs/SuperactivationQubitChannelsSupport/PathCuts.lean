import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Evolve
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

abbrev Cut (n : ℕ) := Fin n → Bool
variable {m n : ℕ}

def revCut (s : Cut n) : Cut n := fun i => !(s i)

lemma rev_rev (s : Cut n) : revCut (revCut s) = s := by ext; simp [revCut]

def crossKey (s : Cut (m+1)) : Cut m := fun i => s i.castSucc || s i.succ

def oddCut (n : ℕ) : Cut n := fun i => decide (i.val % 2 = 0)

lemma crossKey_or (s : Cut (m+1)) (i : Fin m) :
    crossKey s i = true ∨ crossKey (revCut s) i = true := by
  simp only [crossKey,revCut]; cases s i.castSucc <;> simp

lemma crossKey_and (s : Cut (m+1)) (i : Fin m) :
    crossKey s i = true ∧ crossKey (revCut s) i = true ↔ s i.castSucc ≠ s i.succ := by
  simp only [crossKey,revCut]; cases s i.castSucc <;> cases s i.succ <;> decide

lemma odd_flip (i : Fin m) : oddCut (m+1) i.castSucc ≠ oddCut (m+1) i.succ := by
  simp [oddCut]
  omega

lemma cross_uniq (s t : Cut (m+1)) (hs : ∀ i : Fin m, s i.castSucc ≠ s i.succ)
    (ht : ∀ i : Fin m, t i.castSucc ≠ t i.succ) (he : s 0 = t 0) : s = t := by
  funext i
  induction i using Fin.induction with
  | zero => exact he
  | succ i ih => specialize hs i; specialize ht i; cases h : s i.castSucc <;> simp_all

lemma crossing (s : Cut (m+1)) :
    (∀ k, crossKey s k = true ∧ crossKey (revCut s) k = true) ↔
      s = oddCut (m+1) ∨ s = revCut (oddCut (m+1)) := by
  simp only [crossKey_and]
  have ho : ∀ i : Fin m, revCut (oddCut (m+1)) i.castSucc ≠ revCut (oddCut (m+1)) i.succ := by
    simpa [revCut] using (odd_flip (m:=m))
  constructor
  · intro h
    cases hz : s 0
    · exact Or.inr (cross_uniq _ _ h ho hz)
    · exact Or.inl (cross_uniq _ _ h odd_flip hz)
  rintro (rfl|rfl)
  · exact odd_flip
  · exact ho

lemma cuts_sum (v : Cut (m+1) → ℝ) (Δ : ℝ)
    (h : ∀ s, v s + v (revCut s) =
      if ∀ k, crossKey s k = true ∧ crossKey (revCut s) k = true then Δ else 0) :
    ∑ s, v s = Δ := by
  have he : ∑ s, v (revCut s) = ∑ s, v s :=
    Equiv.sum_comp (Equiv.mk revCut revCut rev_rev rev_rev) v
  have hc (s : Cut (m+1)) : v s + v (revCut s) =
      (if s = oddCut _ then Δ else 0) + if s = revCut (oddCut _) then Δ else 0 := by
    rw [h]
    simp only [crossing]
    have ne : oddCut (m+1) ≠ revCut (oddCut (m+1)) :=
      fun hz => (by decide : true ≠ false) (congrFun hz 0)
    split_ifs <;> simp_all <;> grind
  have hz := Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _ => hc s)
  simp only [Finset.sum_add_distrib,he,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hz
  linarith


open Lean in
run_cmd do
  for n in #[``Cut, ``revCut, ``rev_rev, ``crossKey, ``oddCut, ``crossKey_or, ``crossKey_and, ``odd_flip, ``cross_uniq, ``crossing, ``cuts_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
