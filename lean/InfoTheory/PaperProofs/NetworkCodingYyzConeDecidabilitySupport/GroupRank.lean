import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelContraction
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupTable

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace IC.Code
open Known Known.MapEntropy
variable {n : ℕ} {I : IC n} (C : I.Code)

abbrev Tuple := ∀ i, C.X i
abbrev Common := (Σ i, C.X i) ⊕ C.B

def pack (x : C.Tuple) (j : Fin (n+1)) : Fin (Fintype.card C.Common) :=
  Fintype.equivFin C.Common (Fin.lastCases (Sum.inr (C.enc x))
    (fun i => Sum.inl ⟨i,x i⟩) j)

def rank := subsetEntropyVec ((ProbDist.uniform : ProbDist C.Tuple).map C.pack)
lemma entropic : IsEntropicVector (n+1) C.rank :=
  ⟨_,(ProbDist.uniform : ProbDist C.Tuple).map C.pack,fun _ => rfl⟩
lemma almost : InAlmostEntropicCone (n+1) C.rank :=
  fun _ hε => ⟨_, C.entropic, fun _ => by simpa using hε⟩

def select (S : Finset (Fin (n+1))) (x : C.Tuple) := fun i : S => C.pack x i.val
lemma select_eq (S : Finset (Fin (n+1))) (x y : C.Tuple) :
    C.select S x = C.select S y ↔ ∀ i ∈ S, C.pack x i = C.pack y i := by
  simp [select,funext_iff]

lemma rank_eq (S : Finset (Fin (n+1))) :
    C.rank S = shannonEntropy ((ProbDist.uniform : ProbDist C.Tuple).map (C.select S)) := by
  unfold rank subsetEntropyVec
  rw [Bridge.map_comp_eq]
  rfl

lemma first (S : Finset (Fin n)) (x y : C.Tuple) :
    C.select (lift S) x = C.select (lift S) y ↔ ∀ i ∈ S, x i = y i := by
  rw [C.select_eq]
  simp [lift,pack]

lemma last (S : Finset (Fin n)) (x y : C.Tuple) :
    C.select (insert (Fin.last n) (lift S)) x = C.select (insert (Fin.last n) (lift S)) y ↔
    C.enc x = C.enc y ∧ ∀ i ∈ S, x i = y i := by
  rw [C.select_eq]
  simp [lift,pack]

lemma receiver (p : Fin n × Finset (Fin n)) (hp : p ∈ I.demands) :
    after C.rank (insert p.1 p.2) = after C.rank p.2 := by
  simp only [after,contract_apply,C.rank_eq]
  congr 1
  apply entropy_map_eq_of_ker
  intro x y
  rw [C.last,C.last]
  constructor
  · exact fun ⟨hc,hs⟩ => ⟨hc,(forall_mem_insert _ _ _).mpr ⟨C.valid p hp x y hc hs,hs⟩⟩
  exact fun ⟨hc,hs⟩ => ⟨hc,((forall_mem_insert _ _ _).mp hs).2⟩

lemma broadcast : C.rank {Fin.last n} ≤ bits C.B := by
  rw [C.rank_eq]
  refine le_trans (entropy_map_eq_of_ker ProbDist.uniform (f:=C.enc) ?_).le
    (Bridge.shannonEntropy_le_log2_card _)
  intro x y
  rw [C.select_eq]
  simp [pack]

lemma single_le (i : Fin n) : before C.rank {i} ≤ bits (C.X i) := by
  rw [before,C.rank_eq]
  refine le_trans (entropy_map_eq_of_ker ProbDist.uniform (f:=fun x : C.Tuple => x i) ?_).le
    (Bridge.shannonEntropy_le_log2_card _)
  intro x y
  rw [C.first]
  simp

lemma total : before C.rank univ = ∑ i, bits (C.X i) := by
  rw [before,C.rank_eq,← bits_pi]
  rw [entropy_map_eq_of_ker ProbDist.uniform (f:=id) (g:=C.select (lift univ))
    (by intro x y; rw [C.first]; simp [funext_iff])]
  have e : shannonEntropy ((ProbDist.uniform : ProbDist C.Tuple).map id) =
      shannonEntropy (ProbDist.uniform : ProbDist C.Tuple) :=
    Bridge.shannonEntropy_map_equiv (Equiv.refl _) _
  rw [e,shannonEntropy_uniform]
  rfl

lemma independent : before C.rank univ = ∑ i, before C.rank {i} :=
  le_antisymm (sum_bound (almostEntropic_isPolymatroid (before_ae C.almost)) _)
    ((sum_le_sum fun i _ => C.single_le i).trans_eq C.total.symm)

lemma single (i : Fin n) : before C.rank {i} = bits (C.X i) := by
  have e : (∑ j, (bits (C.X j) - before C.rank {j})) = 0 := by
    rw [sum_sub_distrib,← C.total,← C.independent,sub_self]
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (C.single_le j))).mp e i (mem_univ _))).symm

end IC.Code

open Lean in
run_cmd do
  for n in #[``IC.Code.receiver, ``IC.Code.broadcast, ``IC.Code.independent, ``IC.Code.single] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
