import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactPack
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}

/-- Vertex order is source, broadcast hub, two side relays, two terminals. -/
def naive : MultiSourceDAG 6 2 where
  adj u v := decide ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5))
  src _ := 0
  dem v i := decide ((v = 4 ∧ i = 0) ∨ (v = 5 ∧ i = 1))

theorem naive_nonlocal : ∃ v i, naive.dem v i = true ∧ naive.src i ≠ v :=
  ⟨4,0,by decide,by decide⟩

def chunk (x : Fin 2 → Fin 8) (u : Fin 6) : Fin 4 :=
  if u = 1 then ⟨(x 0).val / 4 * 2 + (x 1).val / 4,by omega⟩
  else if u = 2 then ⟨(x 0).val % 4,by omega⟩
  else ⟨(x 1).val % 4,by omega⟩

def sendNaive (x : Fin 2 → Fin 8) (u v : Fin 6) : Fin 4 :=
  if u.val < v.val ∧ naive.adj u v = true then chunk x (if u = 0 then v else u) else 0

def readNaive (i : Fin 2) (a : Fin 6 → Fin 4) : Fin 8 :=
  if i = 0 then ⟨(a 1).val / 2 * 4 + (a 2).val,by omega⟩
  else ⟨(a 1).val % 2 * 4 + (a 3).val,by omega⟩

theorem naive_exact : Exact naive 2 8 := by
  refine ⟨sendNaive,fun _ i a _ => readNaive i a,?_,?_,?_,?_⟩
  · intro x u v h
    rw [sendNaive,if_neg h]
    rfl
  · intro x y u hi hs v
    by_cases hu : u = 0
    · rw [show x = y from funext fun i => hs i hu.symm]
    by_cases hv : u.val < v.val ∧ naive.adj u v = true
    · have hin : (0:Fin 6).val < u.val ∧ naive.adj 0 u = true := by
        simp only [naive,decide_eq_true_eq]
        unfold naive at hv
        simp only [decide_eq_true_eq] at hv
        rcases hv.2 with h | h | h | h
        · exact (hu h.1).elim
        · rw [h.1]; decide
        · rw [h.1]; decide
        · rw [h.1]; decide
      simpa only [sendNaive,if_pos hin,if_pos hv,if_neg hu,if_true] using hi 0
    simp only [sendNaive,if_neg hv]
  · intros; rfl
  intro x v i hd
  simp only [naive,decide_eq_true_eq] at hd
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    apply Fin.ext <;> simp [readNaive,sendNaive,naive,chunk] <;> omega

open Lean in
run_cmd do
  for n in #[``naive, ``naive_nonlocal, ``chunk, ``sendNaive, ``readNaive, ``naive_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
