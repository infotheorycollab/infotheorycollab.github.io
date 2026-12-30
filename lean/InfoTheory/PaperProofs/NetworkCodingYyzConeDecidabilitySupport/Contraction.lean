import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Fiber
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.NetworkCone
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

open Known

def contract (j : Fin n) : Space n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g A => g (insert j A) - g {j}
      map_add' := by intros;funext A;simp only [Pi.add_apply];ring
      map_smul' := by intros;funext A;simp [mul_sub] }

lemma contract_apply (j : Fin n) (g : Space n) (A : Finset (Fin n)) :
    contract j g A = g (insert j A)-g {j} := rfl

def realize {k : ℕ} (P : ProbDist (Fin n → Fin k)) : Space n := subsetEntropyVec P

lemma realize_entropic {k : ℕ} (P : ProbDist (Fin n → Fin k)) :
    IsEntropicVector n (realize P) := ⟨k,P,fun _ => rfl⟩

lemma contract_mixture {k : ℕ} (P : ProbDist (Fin n → Fin k)) (j : Fin n) :
    contract j (realize P) =
      ∑ i, (P.map (fun x => x j)).pmf i • realize (fiber P (fun x => x j) i) := by
  funext A
  let g := fun x : Fin n → Fin k => fun a : A => x a.val
  let f := fun x : Fin n → Fin k => x j
  have hf : realize P {j} = shannonEntropy (P.map f) := by
    apply MapEntropy.entropy_map_eq_of_ker P (f:=f)
    intro x y
    simp [funext_iff,f]
  have he : realize P (insert j A) = shannonEntropy (P.map (fun x => (f x,g x))) := by
    apply MapEntropy.entropy_map_eq_of_ker P (f:=fun x => (f x,g x))
    intro x y
    simp [funext_iff,f,g]
  rw [contract_apply,hf,he,fiber_entropy,Finset.sum_apply]
  rfl

lemma contract_mono (hp : IsPolymatroid n h) (j : Fin n) (A : Finset (Fin n)) :
    contract j h A ≤ h A := by
  have e := hp.2.2 {j} A
  rw [show ({j} : Finset (Fin n)) ∪ A = insert j A by ext; simp] at e
  have hf : 0 ≤ h ({j} ∩ A) := by rw [← hp.1];exact hp.2.1 _ _ (empty_subset _)
  rw [contract_apply]
  linarith only [e,hf]

lemma contract_preserves (hp : IsPolymatroid n h) (j : Fin n) {i : Fin n}
    {A : Finset (Fin n)} (he : h (insert i A) = h A) :
    contract j h (insert i A) = contract j h A := by
  rw [contract_apply,contract_apply,insert_comm j i,enlarge hp (subset_insert j A) he]

lemma contract_src (hp : IsPolymatroid n h) (hi : D.independent h) {j : Fin n}
    (hj : j ∈ D.src) {i : Fin n} (hs : i ∈ D.src) (hne : i ≠ j) :
    contract j h {i} = h {i} := by
  rw [contract_apply,source_sum hp hi (insert_subset hj (singleton_subset_iff.mpr hs)),
    sum_insert (by simpa using Ne.symm hne),sum_singleton]
  ring

lemma contract_admissible (hp : IsPolymatroid n h) (hh : h ∈ D.admissible)
    {j : Fin n} (hj : j ∈ D.src) : contract j h ∈ D.admissible := by
  constructor
  · have he := hh.1
    unfold System.independent at he ⊢
    rw [contract_apply,insert_eq_of_mem hj,he,← sum_erase_add _ _ hj,← sum_erase_add _ _ hj]
    have hzero : contract j h {j} = 0 := by simp [contract_apply]
    rw [hzero,add_zero,add_sub_cancel_right]
    exact sum_congr rfl fun i hi => (contract_src hp hh.1 hj (mem_of_mem_erase hi)
      (ne_of_mem_erase hi)).symm
  · exact fun i hi => contract_preserves hp j (hh.2 i hi)

open Lean in
run_cmd do
  for n in #[``contract, ``contract_apply, ``realize, ``realize_entropic, ``contract_mixture, ``contract_mono, ``contract_preserves, ``contract_src, ``contract_admissible] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
