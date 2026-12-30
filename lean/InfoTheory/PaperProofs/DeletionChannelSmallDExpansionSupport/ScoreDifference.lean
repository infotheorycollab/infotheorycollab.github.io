import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ComplexMask
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SecondDifference
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BadFin
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.DeletionCount

/-! Cancellation of the mixed endpoint difference on good words with few deletions. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

open Align

def restricted (x D : Word n) (a m : ℕ) :=
  score (slice (padded x) a m) (slice (padded D) a m)

def scoreDiff (x D : Word n) :=
  score x D + restricted x D 1 (n-2) - restricted x D 0 (n-1) - restricted x D 1 (n-1)

theorem good_ofFn (x : Word n) (hx : x ∉ badWords n) :
    ¬ IsBad (block (bits (List.ofFn x)) (List.ofFn x).length 0) := by
  rw [List.length_ofFn]
  have hh : block (bits (List.ofFn x)) n 0 = x := by
    funext i
    simp [block,bits]
  rwa [hh,← mem_badWords]

theorem cancel_score (x D : Word n) (hn : 1000 ≤ n) (hx : x ∉ badWords n)
    (hd : deletions D ≤ n / 1000) : scoreDiff x D = 0 := by
  let m := n-2
  let a := slice (padded x) 0 1
  let b := slice (padded x) 1 m
  let c := slice (padded x) (1+m) 1
  let u := slice (padded D) 0 1
  let v := slice (padded D) 1 m
  let w := slice (padded D) (1+m) 1
  have whole (y E : Word n) :
      List.ofFn y = List.ofFn (slice (padded y) 0 1) ++
        List.ofFn (slice (padded y) 1 m) ++ List.ofFn (slice (padded y) (1+m) 1) ∧
      read y E = read (slice (padded y) 0 1) (slice (padded E) 0 1) ++
        read (slice (padded y) 1 m) (slice (padded E) 1 m) ++
        read (slice (padded y) (1+m) 1) (slice (padded E) (1+m) 1) := by
    have hh (r : Word n) : slice (padded r) 0 (1+m+1) = Fin.append
        (Fin.append (slice (padded r) 0 1) (slice (padded r) 1 m))
        (slice (padded r) (1+m) 1) := by simp only [slice_append,zero_add]
    rw [← List.ofFn_fin_append,← List.ofFn_fin_append,← read_append,← read_append,← hh,← hh,
      show 1+m+1 = n by omega,slice_all,slice_all]
    exact ⟨rfl,rfl⟩
  obtain ⟨he,hr⟩ := whole x D
  have hg := good_ofFn x hx
  rw [he] at hg
  have hl := length_read x D
  rw [hr,List.length_append,List.length_append] at hl
  have hh := good_middle_factor (List.ofFn a) (List.ofFn b) (List.ofFn c)
    (read a u) (read b v) (read c w) hg (by
    simp only [List.length_append,List.length_ofFn]
    have ht := length_read a u
    have hu := length_read c w
    change (read a u).length + (read b v).length + (read c w).length + deletions D = n at hl
    omega) (count_pos a u) (count_pos b v) (count_pos c w)
  have tool (y z : Word 1) (r s : Word m) :
      0 < subseqCount (List.ofFn y ++ List.ofFn r) (read y z ++ read r s) ∧
      0 < subseqCount (List.ofFn r ++ List.ofFn y) (read r s ++ read y z) := by
    rw [← List.ofFn_fin_append,← List.ofFn_fin_append,← read_append,← read_append]
    exact ⟨count_pos _ _,count_pos _ _⟩
  have hs (i j l : ℕ) : restricted x D i (j+l) = (log (subseqCount
      (List.ofFn (slice (padded x) i j) ++ List.ofFn (slice (padded x) (i+j) l))
      (read (slice (padded x) i j) (slice (padded D) i j) ++
       read (slice (padded x) (i+j) l) (slice (padded D) (i+j) l)) : ℝ) : ℂ) := by
    rw [restricted,score,slice_append,slice_append,List.ofFn_fin_append,read_append]
  rw [scoreDiff,show n-1 = 1+m by omega,hs 0 1 m,show 1+m = m+1 by omega,hs 1 m 1,
    restricted,score,score]
  rw [← Complex.ofReal_add,← log_mul (Nat.cast_ne_zero.mpr (count_pos x D).ne')
    (Nat.cast_ne_zero.mpr (count_pos b v).ne'),← Nat.cast_mul,he,hr,hh,Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr (tool a u b v).1.ne') (Nat.cast_ne_zero.mpr (tool c w b v).2.ne'),
    Complex.ofReal_add]
  rw [show 0+1 = 1 by decide]
  abel

open Lean in
run_cmd do
  for nm in #[``good_ofFn,``cancel_score] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
