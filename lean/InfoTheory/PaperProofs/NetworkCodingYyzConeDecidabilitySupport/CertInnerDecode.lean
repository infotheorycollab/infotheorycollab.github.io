import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerProduct
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
open InfoTheory.Bridge
lemma witness (P : ProbDist X) (f : X → Y) (y : Y) (h : 0 < (P.map f).pmf y) :
    ∃ x, 0 < P.pmf x ∧ f x = y := by
  by_contra! he
  apply h.not_ge
  apply sum_nonpos
  intro x _
  split_ifs with hx
  · exact le_of_not_gt fun hp => he x hp hx
  exact le_rfl

lemma map_congr (P : ProbDist X) (f g : X → Y)
    (h : ∀ x, 0 < P.pmf x → f x = g x) : P.map f = P.map g := by
  apply prob_ext
  intro y
  apply sum_congr rfl
  intro x _
  rcases (P.nonneg x).eq_or_lt with e|e
  · simp [← e]
  rw [h x e]

lemma map_id (P : ProbDist X) : P.map id = P := by
  apply prob_ext
  intro x
  simp [ProbDist.map]

def Smaller (Q P : ProbDist X) := ∀ x, 0 < Q.pmf x → 0 < P.pmf x

lemma Smaller.map {P Q : ProbDist X} (h : Smaller Q P) (f : X → Y) :
    Smaller (Q.map f) (P.map f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := witness Q f y hy
  exact (h x hx).trans_le (le_mass P f x)

lemma Smaller.tensor [DecidableEq X] {p q : X → ProbDist Y} (h : ∀ i, Smaller (q i) (p i)) :
    Smaller (Samples.tensor q) (Samples.tensor p) := by
  intro x hx
  apply prod_pos
  intro i hi
  apply h i
  exact lt_of_le_of_ne ((q i).nonneg _) (fun e => hx.ne' (prod_eq_zero hi e.symm))

lemma Smaller.deterministic {P Q : ProbDist (Fin n → Fin k)} (h : Smaller Q P)
    (hd : D.deterministic (subsetEntropyVec P)) : D.deterministic (subsetEntropyVec Q) := by
  intro i hi
  apply transfer P Q (take (insert i (D.prev i))) (take (D.prev i)) _ (hd i hi) h
  intro x y e
  funext j
  exact congrFun e ⟨j.val,mem_insert_of_mem j.property⟩

lemma recovery (P : ProbDist (Fin n → Fin k)) (hd : D.deterministic (subsetEntropyVec P)) :
    ∃ r : (D.src → Fin k) → Fin n → Fin k, ∀ x, 0 < P.pmf x → r (take D.src x) = x := by
  have hp := Known.entropic_isPolymatroid (show IsEntropicVector _ (subsetEntropyVec P)
    from ⟨_,P,fun _ => rfl⟩)
  have htop := total_eq_sources hp hd
  have hi (x y : Fin n → Fin k) (e : take univ x = take univ y) : x = y :=
    funext fun i => congrFun e ⟨i,mem_univ _⟩
  have he (x y : Fin n → Fin k) (hx : 0 < P.pmf x) (hy : 0 < P.pmf y)
      (e : take D.src x = take D.src y) : x = y :=
    hi _ _ (factors P (take univ) (take D.src) (fun x y h => congrArg _ (hi _ _ h))
      htop hx hy e)
  have ho : Nonempty (Fin n → Fin k) := by
    by_contra! h
    have h₀ := P.sum_one
    simp at h₀
  let r (s : D.src → Fin k) := if hs : ∃ x, 0 < P.pmf x ∧ take D.src x = s
    then hs.choose else Classical.choice ho
  refine ⟨r,fun x hx => ?_⟩
  have hs : ∃ y, 0 < P.pmf y ∧ take D.src y = take D.src x := ⟨x,hx,rfl⟩
  rw [show r (take D.src x) = hs.choose by simp [r,hs]]
  exact he _ _ hs.choose_spec.1 hx hs.choose_spec.2
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.witness, ``Samples.map_congr, ``Samples.map_id, ``Samples.Smaller, ``Samples.Smaller.map, ``Samples.Smaller.tensor, ``Samples.Smaller.deterministic, ``Samples.recovery] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
