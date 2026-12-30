import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HullSplit

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Frontier
variable {G Ω B : Type} [Fintype G] [AddCommGroup G] [Fintype Ω] [Fintype B] {n : ℕ}

def output (t : Ω → Fin n → G) (z : (Fin n → G) × Ω) := t z.2 + z.1

def noisyEntropy (ν : ProbDist G) (P : ProbDist Ω) (t : Ω → Fin n → G) (b : Ω → B) :=
  given ((iidDist ν n).prod P) (output t) (b ∘ Prod.snd)

/-- Conditioning on both tail words lowers the head entropy. Independent
tail noise can then be removed from that conditioning. -/
theorem noisy_split (ν : ProbDist G) (P : ProbDist Ω)
    (t : Ω → Fin (n+1) → G) (b : Ω → B) :
    given (ν.prod P) (fun z => head t z.2 + z.1) (pair (tail t) b ∘ Prod.snd) +
      noisyEntropy ν P (tail t) b ≤ noisyEntropy ν P t b := by
  let A := (Fin n → G) × Ω
  let N := iidDist ν n
  let Q := ν.prod (N.prod P)
  let e := (@Coupling.split G Ω n)
  have hm : (((iidDist ν (n+1)).prod P).map e) = Q := Coupling.split_ref _ _
  let x := output t ∘ e.symm
  let y := b ∘ Prod.snd ∘ (Prod.snd : G × A → A)
  have he : noisyEntropy ν P t b = given Q x y := by
    rw [← hm,given_map]
    have hx : x ∘ e = output t := by funext w; simp [x]
    rw [hx]
    rfl
  rw [he,split_given]
  apply add_le_add
  · rw [← head_drop ν N P (fun z => head t z.2 + z.1) (pair (tail t) b)]
    have hx : head x = fun z => head t z.2.2 + z.1 := by
      funext z
      simp [head,x,output,e,Coupling.split,Coupling.first]
    rw [hx]
    apply given_le
    intro i j h
    have ht : tail x = output (tail t) ∘ Prod.snd := by
      funext z l
      simp [tail,x,output,e,Coupling.split,Coupling.first]
    rw [ht]
    simp only [pair,Prod.mk.injEq,output,Function.comp_apply,y] at h ⊢
    exact ⟨by rw [h.1,h.2.1], h.2.2⟩
  have ht : tail x = output (tail t) ∘ Prod.snd := by
    funext z l
    simp [tail,x,output,e,Coupling.split,Coupling.first]
  rw [ht]
  exact (given_drop ν (N.prod P) (output (tail t)) (b ∘ Prod.snd)).symm.le

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.noisy_split] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
