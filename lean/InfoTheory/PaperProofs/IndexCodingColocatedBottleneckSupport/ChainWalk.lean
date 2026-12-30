import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainNetwork
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}

open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {G : IndexCodingInstance n} {S : Block n} {k : ℕ}

/-- Concatenate a finite family of local stages. Each original observation
is retained, and the auxiliary block is exactly the union of fresh sources. -/
theorem walk (P U : Fin (k+1) → Block n) (W R : Fin k → Block n)
    (h0 : P 0 = U 0)
    (hs : ∀ j, P j.succ = W j ∪ R j)
    (hc : ∀ j, (W j).card = (R j).card)
    (he : ∀ j : Fin k, Derive G (P j.castSucc ∪ R j) (W j))
    (hd : ∀ j : Fin k, Derive G (W j ∪ U j.succ) (R j))
    (hl : Derive G (P (Fin.last k)) S) :
    ∃ us, Network G S (U 0) us (univ.biUnion R) (∑ j, (R j).card) ∧
      ∀ Y, Y ∈ us ↔ ∃ j : Fin k, U j.succ = Y := by
  induction k with
  | zero =>
    refine ⟨[],?_,?_⟩
    · simp only [univ_eq_empty,biUnion_empty,sum_empty,← h0]
      exact .last hl
    simp
  | succ k ih =>
    let V : Fin (k+1) → Block n := Fin.cases (P (Fin.succ 0)) (fun j : Fin k => U j.succ.succ)
    obtain ⟨us,hnet,hm⟩ := ih (fun j => P j.succ) V (fun j => W j.succ)
      (fun j => R j.succ) rfl (fun j => hs j.succ) (fun j => hc j.succ)
      (fun j => he j.succ) (fun j => hd j.succ) hl
    have hv : V 0 = W 0 ∪ R 0 := hs 0
    rw [hv] at hnet
    have hu : univ.biUnion R = R 0 ∪ univ.biUnion (fun j : Fin k => R j.succ) := by
      ext x
      simp only [mem_biUnion,mem_univ,true_and,mem_union]
      constructor
      · rintro ⟨j,hj⟩
        cases j using Fin.cases with
        | zero => exact .inl hj
        | succ i => exact .inr ⟨i,hj⟩
      rintro (h|⟨i,h⟩)
      · exact ⟨0,h⟩
      exact ⟨i.succ,h⟩
    rw [hu,Fin.sum_univ_succ]
    refine ⟨U (Fin.succ 0)::us,Network.next (hc 0) ?_ (hd 0) hnet,?_⟩
    · rw [← h0]
      exact he 0
    intro Y
    rw [List.mem_cons,hm]
    constructor
    · rintro (h|⟨i,h⟩)
      · exact ⟨0,h.symm⟩
      exact ⟨i.succ,h⟩
    rintro ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => exact .inl hj.symm
    | succ i => exact .inr ⟨i,hj⟩

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.walk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
