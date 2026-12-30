import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FreshMix

/-! Average a common family of block positions. Disjointness
is obtained by restricting a test function to one observed age. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable {n L : ℕ} (f : (renewalBlocks n L).State → ℝ)

def restrictAge (a : ℕ) (z : (renewalBlocks n L).State) : ℝ :=
  if z.2.val = a then f z else 0

lemma restrictAge_fresh (a : Fin (L/2+1)) :
    freshAt (restrictAge f a.val) a.val = freshAt f a.val := by
  unfold freshAt
  congr 1
  funext x
  have he : (0:Fin ((renewalBlocks n L).last x+1)).val+a.val ≤ (renewalBlocks n L).last x := by
    simp only [renewalBlocks,Fin.val_zero,zero_add,Nat.succ_mul]
    omega
  rw [Blocks.start,Blocks.inside_act _ _ _ _ _ he,Blocks.inside_act _ _ _ _ _ he]
  simp [restrictAge]

lemma restrictAge_le (hf : ∀ z, 0 ≤ f z) (z : (renewalBlocks n L).State) :
    ∑ a : Fin (L/2+1), restrictAge f a.val z ≤ f z := by
  by_cases h : z.2.val < L/2+1
  · let i : Fin (L/2+1) := ⟨z.2.val,h⟩
    rw [sum_eq_single i]
    · simp [restrictAge,i]
    · intro j _ hj
      exact ite_eq_right (fun he => hj (Fin.ext he.symm))
    simp
  simp only [restrictAge,show ∀ a : Fin (L/2+1), z.2.val ≠ a.val from fun _ => by omega,
    ↓reduceIte,sum_const_zero]
  exact hf z

def freshMixLaw (n L : ℕ) : ProbDist (renewalBlocks n L).State :=
  mixLaw (ProbDist.uniform (α := Fin (L/2+1))) fun a =>
    mixLaw (renewalBlocks n L).fresh (fun x =>
      (renewalBlocks n L).chain.evolve a.val ((renewalBlocks n L).start x))

lemma freshMixLaw_av :
    av (freshMixLaw n L) f = av (ProbDist.uniform (α := Fin (L/2+1)))
      (fun a => freshAt f a.val) := by
  simp only [freshMixLaw,av_mixLaw,freshAt,HiddenBinary.act]

lemma restrictAge_lower (hf : ∀ z, 0 ≤ f z) (hL : 8*mixCount n ≤ L)
    (a : Fin (L/2+1)) (z : (renewalBlocks n L).State) :
    (1/(8*(mixCount n:ℝ)))^(mixCount n-1)*(freshAt f a.val/((L:ℝ)+1)) ≤
      (renewalBlocks n L).chain.act (mixTime n L) (restrictAge f a.val) z := by
  obtain ⟨x,i⟩ := z
  let r := (renewalBlocks n L).last x+1-i.val
  have hr : r ≤ (n+2)*L+8 := by
    unfold r
    simp only [renewalBlocks]
    rw [Nat.succ_mul (n+1)]
    omega
  have hq : 1 ≤ mixCount n := by unfold mixCount; omega
  obtain ⟨v,he,hv,hu⟩ := mixTime_target (n := n)
    (show 20 ≤ L by unfold mixCount at *; omega) hr (show a.val ≤ L/2 by omega)
  have hh : ∀ y, 0 ≤ restrictAge f a.val y := fun y => by
    unfold restrictAge; split; exact hf _; exact le_rfl
  have ht := fresh_minorize (restrictAge f a.val) hh hq hL hv hu a.val
  rw [restrictAge_fresh] at ht
  have hd : (renewalBlocks n L).last x+1 = i.val+r := by unfold r; omega
  rw [Blocks.beyond_act _ _ _ _ _ (by omega),show
    i.val+mixTime n L-((renewalBlocks n L).last x+1) =
      mixCount n*blockBase n L+v+a.val by omega]
  exact ht

end
run_cmd do
  for result in #[``restrictAge_fresh, ``restrictAge_le, ``freshMixLaw_av, ``restrictAge_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
