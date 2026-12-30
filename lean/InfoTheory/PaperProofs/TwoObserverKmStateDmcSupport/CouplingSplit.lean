import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CouplingKernel

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Coupling
open ShearerGibbsStability InfoTheory.Known.Operational
variable {G B : Type} [Fintype G] [Fintype B] {n : ℕ}

abbrev Input (G B : Type) (n : ℕ) := (Fin n → G) × B

def first : (Fin (n+1) → G) ≃ G × (Fin n → G) where
  toFun x := (x 0, fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv y := by ext <;> simp

def split : Input G B (n+1) ≃ G × Input G B n :=
  (Equiv.prodCongr first (Equiv.refl B)).trans (Equiv.prodAssoc _ _ _)

lemma split_iid (ν : ProbDist G) :
    (iidDist ν (n+1)).map first = ν.prod (iidDist ν n) := by
  refine probDist_eq_of_pmf fun z => ?_
  rw [map_equiv_pmf]
  change (∏ i, ν.pmf ((Fin.cons z.1 z.2 : Fin (n+1) → G) i)) = ν.pmf z.1 * ∏ i, ν.pmf (z.2 i)
  rw [Fin.prod_univ_succ]
  simp

lemma split_ref (ν : ProbDist G) (p : ProbDist B) :
    ((iidDist ν (n+1)).prod p).map split = ν.prod ((iidDist ν n).prod p) := by
  refine probDist_eq_of_pmf fun z => ?_
  rw [map_equiv_pmf]
  change (∏ i, ν.pmf ((Fin.cons z.1 z.2.1 : Fin (n+1) → G) i)) * p.pmf z.2.2 =
    ν.pmf z.1 * ((∏ i, ν.pmf (z.2.1 i)) * p.pmf z.2.2)
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

lemma split_facts (ν : ProbDist G) (P : ProbDist (Input G B (n+1)))
    (hp : P.fst = iidDist ν (n+1)) :
    let Q := P.map split
    Q.fst = ν ∧ Q.snd.fst = iidDist ν n ∧ Q.snd.snd = P.snd ∧
    mutualInfo P = mutualInfo Q + mutualInfo Q.snd := by
  let Q := P.map split
  have h := congrArg (fun D : ProbDist (Fin (n+1) → G) => D.map first) hp
  change P.fst.map first = _ at h
  rw [split_iid] at h
  have hh : Q.fst = ν := by
    have he : Q.fst = (P.fst.map first).fst := by
      simp only [Q, ← map_fst_eq_fst, map_comp_eq]
      rfl
    rw [he, h]
    refine probDist_eq_of_pmf fun x => ?_
    change (∑ y, ν.pmf x * (iidDist ν n).pmf y) = _
    rw [← Finset.mul_sum, ProbDist.sum_one, mul_one]
  have ht : Q.snd.fst = iidDist ν n := by
    have he : Q.snd.fst = (P.fst.map first).snd := by
      simp only [Q, ← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq]
      rfl
    rw [he, h]
    refine probDist_eq_of_pmf fun x => ?_
    change (∑ y, ν.pmf y * (iidDist ν n).pmf x) = _
    rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]
  have hu : Q.snd.snd = P.snd := by
    simp only [Q, ← map_snd_eq_snd, map_comp_eq]
    rfl
  refine ⟨hh,ht,hu,?_⟩
  change mutualInfo P = mutualInfo Q + mutualInfo Q.snd
  have he : shannonEntropy P.fst = shannonEntropy ν + shannonEntropy (iidDist ν n) := by
    rw [← shannonEntropy_map_equiv first P.fst, h, shannonEntropy_prod]
  have hs : shannonEntropy Q = shannonEntropy P := shannonEntropy_map_equiv _ _
  unfold mutualInfo
  rw [he, hh, ht, hu, hs]
  ring

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.split_iid, ``Coupling.split_ref, ``Coupling.split_facts] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
