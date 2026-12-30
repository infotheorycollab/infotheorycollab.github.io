import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockInfo

/-! Independent Bernoulli deletion masks, computed as products and
identified with the recursive trace expectation. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {m n : ℕ}

def weight (d : ℝ) (D : Word n) := ∏ i, if D i then d else 1-d

def read (x D : Word n) :=
  (List.ofFn (fun i => if D i then none else some (x i))).filterMap id

theorem weight_nonneg {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) (D : Word n) :
    0 ≤ weight d D := prod_nonneg fun i _ => by split <;> linarith

theorem weight_append (D : Word m) (E : Word n) (d : ℝ) :
    weight d (Fin.append D E) = weight d D * weight d E := by
  rw [weight,Fin.prod_univ_add]
  simp [weight,Fin.append_left,Fin.append_right]

theorem read_append (x D : Word m) (z E : Word n) :
    read (Fin.append x z) (Fin.append D E) = read x D ++ read z E := by
  have he : (fun i => if Fin.append D E i then none else some (Fin.append x z i)) =
      Fin.append (fun i => if D i then none else some (x i))
        (fun j => if E j then none else some (z j)) := by
    funext i
    cases i using Fin.addCases <;> simp [Fin.append_left,Fin.append_right]
  simp only [read,he,List.ofFn_fin_append,List.filterMap_append]

theorem expectation (x : Word n) (d : ℝ) (f : List Bool → ℝ) :
    (∑ D : Word n, weight d D * f (read x D)) = traces d (List.ofFn x) f := by
  induction n generalizing f with
  | zero => simp [read,weight,Word,traces]
  | succ n ih =>
    let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool,List.ofFn_succ,traces,
      ← ih (fun i => x i.succ) f,← ih (fun i => x i.succ) (fun z => f (x 0 :: z)),mul_sum,mul_sum]
    simp [e,weight,Fin.prod_univ_succ,read,mul_assoc]

theorem total (n : ℕ) (d : ℝ) : ∑ D : Word n, weight d D = 1 := by
  simpa [traces_const] using expectation (n := n) (fun _ => false) d (fun _ => 1)

theorem count_pos (x D : Word n) : 0 < subseqCount (List.ofFn x) (read x D) := by
  induction n with
  | zero => simp [read,subseqCount]
  | succ n ih =>
    have hx := ih (fun i => x i.succ) (fun i => D i.succ)
    rw [List.ofFn_succ]
    cases h : D 0
    · rw [show read x D = x 0 :: read (fun i => x i.succ) (fun i => D i.succ) by simp [read,h]]
      rw [subseqCount,ite_eq_left rfl]
      omega
    · rw [show read x D = read (fun i => x i.succ) (fun i => D i.succ) by simp [read,h]]
      exact hx.trans_le (count_prefix [x 0] _ _)

open Lean in
run_cmd do
  for nm in #[``weight_nonneg,``weight_append,``read_append,``expectation,``total,``count_pos] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
