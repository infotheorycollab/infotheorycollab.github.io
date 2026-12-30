import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Unsafe
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ChainCost

/-! Clean stretches have an exact decomposition into one- and two-block
terms. Force an anchor in the penultimate block, then remove the last. -/
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

variable {x y : Blocks} {L a q : ℕ}

theorem Valid.last_anchor (h : Valid x y L a (q+2)) (hl : 1000 ≤ L)
    (hs : ∀ i < q+2, ¬ Unsafe x y L (a+i)) :
    F x y a (q+2) + F x y (a+q) 1 = F x y a (q+1) + F x y (a+q) 2 := by
  obtain ⟨b,hb⟩ := h.regular hl hs
  obtain ⟨i,hi,hj,⟨hp,hu⟩,he⟩ := fixed_survivor hb (by omega : q < q+2)
  let j := b i - q*L
  let k := i - ranks y a q
  have hlen := (h.prefix (by omega : q ≤ q+2)).length
  have hmid : j < (x (a+q)).length := by
    rw [h.len _ (by omega)]
    rw [Nat.add_mul,one_mul] at hu
    unfold j
    omega
  have htr : k < (y (a+q)).length := by rw [ranks_succ] at hj; unfold k; omega
  have hf : Forced (segment x a (q+2)) (segment y a (q+2))
      ((segment x a q).length+j) ((segment y a q).length+k) := by
    rw [hlen,show q*L+j = b i by unfold j; omega,
      show (segment y a q).length + k = i by exact Nat.add_sub_of_le hi]
    refine ⟨hj.trans_le (ranks_mono y a (by omega : q+1 ≤ q+2)),fun p hp' => he p ?_⟩
    unfold Embeds at hp'
    rwa [h.length] at hp'
  have h₁ := (h.prefix (by omega : q ≤ q+2)).count
  have h₂ := h.pos (q+1) (by omega)
  have hx := middle_factor (segment x a q) (x (a+q)) (x (a+q+1))
    (segment y a q) (y (a+q)) (y (a+q+1)) j k
    (by simpa only [segment,Nat.add_assoc] using hf) hmid htr h₁
    (by simpa only [Nat.add_assoc] using h₂)
  have ha := h.count
  have hc := (h.slice (le_refl (q+2))).count
  have hd := (h.prefix (by omega : q+1 ≤ q+2)).count
  have hm := ((h.slice (le_refl (q+2))).prefix (by omega : 1 ≤ 2)).count
  unfold F
  rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity),
    ← Nat.cast_mul,← Nat.cast_mul]
  simpa only [segment,Nat.add_assoc,Nat.add_zero,List.nil_append] using
    congrArg (fun u : ℕ => log (u:ℝ)) hx

theorem Valid.exact_chain (h : Valid x y L a q) (hl : 1000 ≤ L)
    (hs : ∀ i < q, ¬ Unsafe x y L (a+i)) : F x y a q = chain x y a q := by
  induction q with
  | zero => simp [chain,F_zero]
  | succ q ih =>
    cases q with
    | zero => simp [chain]
    | succ q =>
      have ht := h.last_anchor hl hs
      have hh := ih (h.prefix (by omega)) (fun i hi => hs i (by omega))
      rw [chain_split x y a q 0]
      rw [show chain x y (a+(q+1)) (0+1) = F x y (a+(q+1)) 1 by simp [chain]]
      unfold gain
      rw [← Nat.add_assoc a q 1]
      linarith

open Lean in
run_cmd do
  for nm in #[``Valid.last_anchor,``Valid.exact_chain] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
end
