import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerRound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
open InfoTheory.Bridge

def TableLaw (P : ProbDist X) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (f : Y → X), P = ProbDist.uniform.map f

lemma uniform_tensor [DecidableEq X] [Nonempty Y] :
    tensor (fun _ : X => (ProbDist.uniform : ProbDist Y)) = ProbDist.uniform := by
  apply prob_ext
  intro x
  simp [tensor,ProbDist.uniform,Fintype.card_fun,div_pow]

lemma TableLaw.map {P : ProbDist X} (h : TableLaw P) (f : X → Y) : TableLaw (P.map f) := by
  obtain ⟨T,hT,hT',g,rfl⟩ := h
  exact ⟨T,hT,hT',f ∘ g,map_comp_eq _ _ _⟩

lemma TableLaw.tensor [DecidableEq Y] {P : ProbDist X} (h : TableLaw P) (F : Y → X → Z) :
    TableLaw (Samples.tensor fun i => P.map (F i)) := by
  rw [← tensor_map (fun _ => P) F]
  apply TableLaw.map
  obtain ⟨T,hT,hT',g,rfl⟩ := h
  refine ⟨Y → T,inferInstance,inferInstance,fun u i => g (u i),?_⟩
  rw [← uniform_tensor, tensor_map (fun _ => ProbDist.uniform) (fun _ => g)]

def marg (S : Finset (Fin n)) (P : ProbDist (Fin n → Fin k)) (i : S) :=
  P.map (fun x => x i.val)

def rebuild (S : Finset (Fin n)) (r : (S → Fin k) → Fin n → Fin k)
    (P : ProbDist (Fin n → Fin k)) := (tensor (marg S P)).map r

lemma reconstruct (P : ProbDist (Fin n → Fin k)) (ha : subsetEntropyVec P ∈ D.admissible)
    (r : (D.src → Fin k) → Fin n → Fin k)
    (hr : ∀ x, 0 < P.pmf x → r (take D.src x) = x) :
    rebuild D.src r P = P := by
  have ep : P.map (take D.src) = tensor (marg D.src P) := (product_src P).mp ha.1
  rw [rebuild,← ep,map_comp_eq,map_congr P (r ∘ take D.src) id hr,map_id]

lemma good (P Q : ProbDist (Fin n → Fin k)) (ha : subsetEntropyVec P ∈ D.admissible)
    (r : (D.src → Fin k) → Fin n → Fin k)
    (hr : ∀ x, 0 < P.pmf x → r (take D.src x) = x) (hs : Smaller Q P) :
    subsetEntropyVec (rebuild D.src r Q) ∈ D.admissible := by
  have h : Smaller (tensor (marg D.src Q)) (tensor (marg D.src P)) :=
    Smaller.tensor (fun i => hs.map (fun x => x i.val))
  have e : (rebuild D.src r Q).map (take D.src) = tensor (marg D.src Q) := by
    rw [rebuild,map_comp_eq]
    apply (map_congr _ _ id _).trans (map_id _)
    intro s hx
    have he : P.map (take D.src) = tensor (marg D.src P) := (product_src P).mp ha.1
    obtain ⟨x,hx',rfl⟩ := witness P _ s (he.symm ▸ h _ hx)
    exact congrArg (take D.src) (hr x hx')
  constructor
  · rw [product_src,e]
    congr 1
    funext i
    have hi := marginal (marg D.src Q) i
    rw [← e,map_comp_eq] at hi
    exact hi.symm
  apply Smaller.deterministic _ ha.2
  exact (show Smaller (rebuild D.src r Q) P by
    simpa only [reconstruct P ha r hr] using
      (show Smaller (rebuild D.src r Q) (rebuild D.src r P) from h.map r))

lemma table_dense (P : ProbDist (Fin n → Fin k)) (ha : subsetEntropyVec P ∈ D.admissible) :
    ∃ Q : ℕ → ProbDist (Fin n → Fin k), (∀ j, TableLaw (Q j)) ∧
      (∀ j, subsetEntropyVec (Q j) ∈ D.admissible) ∧
      Tendsto (fun j => subsetEntropyVec (Q j)) atTop (𝓝 (subsetEntropyVec P)) := by
  obtain ⟨r,hr⟩ := recovery P ha.2
  refine ⟨fun j => rebuild D.src r (rounded P j),?_,fun j =>
    good P _ ha r hr (rounded_smaller P j),?_⟩
  · intro j
    have ht : TableLaw (rounded P j) :=
      ⟨Copies P j,inferInstance,copies_nonempty P j,Sigma.fst,rfl⟩
    exact (ht.tensor (fun i : D.src => fun x => x i.val)).map r
  have h : Approaches (fun j => tensor (marg D.src (rounded P j))) (tensor (marg D.src P)) :=
    tensor_limit (fun i => (rounded_limit P).map (fun x => x i.val))
  have hl : Approaches (fun j => rebuild D.src r (rounded P j)) (rebuild D.src r P) := h.map r
  rw [reconstruct P ha r hr] at hl
  exact hl.vec
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.TableLaw, ``Samples.uniform_tensor, ``Samples.TableLaw.map, ``Samples.TableLaw.tensor, ``Samples.marg, ``Samples.rebuild, ``Samples.reconstruct, ``Samples.good, ``Samples.table_dense] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
