import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PathBound

/-! Represent a set of sites by the remaining lengths at its ordered positions. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

def fromEnd (i : Fin n) := n - 1 - i.val

theorem fromEnd_lt (i : Fin n) : fromEnd i < n := by unfold fromEnd; omega

theorem fromEnd_anti : StrictAnti (@fromEnd n) := by
  intro i j h
  unfold fromEnd
  omega

def code (s : Finset (Fin n)) := s.sort.map fromEnd

theorem code_decreasing (s : Finset (Fin n)) : (code s).Pairwise (· > ·) := by
  rw [code,List.pairwise_map]
  exact s.sortedLT_sort.pairwise.imp (fun h => fromEnd_anti h)

def tailSites (n m : ℕ) := univ.filter fun i : Fin n => fromEnd i < m

theorem add_site {m : ℕ} (h : m < n) :
    ∃ i : Fin n, i ∉ tailSites n m ∧ tailSites n (m+1) = insert i (tailSites n m) ∧
      ∀ s ∈ (tailSites n m).powerset, code (insert i s) = m :: code s := by
  let i : Fin n := ⟨n-1-m,by omega⟩
  have hi : fromEnd i = m := by simp [i,fromEnd]; omega
  have hn : i ∉ tailSites n m := by simp [tailSites,hi]
  refine ⟨i,hn,?_,?_⟩
  · ext j
    simp only [tailSites,mem_filter,mem_univ,true_and,mem_insert]
    rw [Nat.lt_succ_iff,Nat.le_iff_lt_or_eq,or_comm]
    simp only [← hi,fromEnd_anti.injective.eq_iff]
  intro s hs
  have hh : ∀ j ∈ s, i ≤ j := by
    intro j hj
    have hj' := (mem_filter.mp (mem_powerset.mp hs hj)).2
    exact le_of_not_gt (fun hij => (fromEnd_anti hij).not_ge (hj'.trans_eq hi.symm).le)
  rw [code,sort_insert _ hh (notMem_mono (mem_powerset.mp hs) hn),List.map_cons,hi,code]

def cost : List ℕ → List ℕ → ℝ
  | [], [] => 1
  | a::l, b::k => factor a b * cost l k
  | _, _ => 0

open Lean in
run_cmd do
  for nm in #[``fromEnd_lt,``fromEnd_anti,``code_decreasing,``add_site] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
