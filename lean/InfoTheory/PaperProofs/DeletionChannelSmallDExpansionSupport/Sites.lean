import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MaskCount
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MaskMean

/-! Read the sorted surviving sites of a prefix as a trace of the restricted mask. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

def deleted (D : Word n) := univ.filter fun i => D i = true

def places (n m : ℕ) := univ.filter fun i : Fin n => i.val < m

theorem ordered_sites {m : ℕ} (h : m ≤ n) :
    (places n m).sort = (List.finRange m).map (Fin.castLE h) := by
  let e : Fin m ↪ Fin n := ⟨Fin.castLE h, fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)⟩
  have hs : places n m = univ.map e := by
    ext i
    simp only [places,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · exact fun hi => ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [hs,← Fin.sort_univ]
  exact (Finset.map_sort e univ (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)).symm

theorem retained_sites (x D : Word n) (s : Finset (Fin n)) :
    retain x s (deleted D) =
    (s.sort.map (fun i => if D i then none else some (x i))).filterMap id := by
  have hh : (s \ deleted D).sort = s.sort.filter (fun i => !(D i)) := by
    let l := s.sort.filter (fun i => !(D i))
    have ht : l.toFinset = s \ deleted D := by
      ext i
      simp [l,deleted]
    rw [← ht]
    exact (List.toFinset_sort _ ((s.sort_nodup _).filter _)).mpr
      ((s.pairwise_sort _).filter _)
  unfold retain
  rw [hh]
  generalize s.sort = l
  induction l with
  | nil => rfl
  | cons i l ih => cases h : D i <;> simp [h,ih]

theorem log_prefix {m : ℕ} (h : m ≤ n) (x D : Word n) :
    logCount x (places n m) (deleted D) =
      log (subseqCount (List.ofFn (slice (padded x) 0 m))
        (read (slice (padded x) 0 m) (slice (padded D) 0 m)) : ℝ) := by
  have hs (z : Word n) : slice (padded z) 0 m = fun i => z (Fin.castLE h i) := by
    funext i
    simp [slice,padded,lt_of_lt_of_le i.isLt h,Fin.castLE]
  rw [logCount,enum_card,retained_sites,ordered_sites h,hs,hs]
  simp only [read,List.ofFn_eq_map,List.map_map,Function.comp_def]

open Lean in
run_cmd do
  for nm in #[``ordered_sites,``retained_sites,``log_prefix] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
