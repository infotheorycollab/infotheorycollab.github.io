import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SideEntropy
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FrameRates
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record Known.Operational Bridge
open scoped Classical
namespace Xor
variable {M N L K : Type} [Fintype M] [Fintype N] [Fintype K] {n : ℕ}

def keep (f : M → K) (p : ProbDist (Record M Bool n)) :=
  p.map (Prod.map id f)

theorem keep_prior (f : M → K) (p : ProbDist M) (n : ℕ) :
    shannonEntropy (keep f (source fair n p)) = n + shannonEntropy (p.map f) := by
  have hid (q : ProbDist (Fin n → Bool)) : q.map id = q := by
    apply probDist_eq_of_pmf
    intro i
    simp only [ProbDist.map,id_eq]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [keep,source,Decode.independent_map,hid,prior,fair_entropy,mul_one]

theorem keep_split (f : M → K) (p : ProbDist (Record M Bool n)) :
    shannonEntropy (keep f p) + privateEntropy p =
      shannonEntropy p + privateEntropy (keep f p) := by
  have he : (keep f p).fst = p.fst := by
    rw [← map_fst_eq_fst,keep,map_comp_eq,← map_fst_eq_fst]
    rfl
  simp only [privateEntropy,condEntropy,shannonEntropy_swap,snd_map_swap,he]
  ring

namespace Frame
variable (F : Frame n)

def spent₁ (f : F.M → K) :=
  shannonEntropy (keep f F.left) -
    expect (fun x _ _ => shannonEntropy (keep f x)) F.c F.left F.right

def spent₂ (g : F.N → K) :=
  shannonEntropy (keep g F.right) -
    expect (fun _ y _ => shannonEntropy (keep g y)) F.c F.left F.right

def revealed₁ (f : F.M → K) :=
  shannonEntropy (F.m.map f) -
    expect (fun x _ _ => privateEntropy (keep f x)) F.c F.left F.right

def revealed₂ (g : F.N → K) :=
  shannonEntropy (F.q.map g) -
    expect (fun _ y _ => privateEntropy (keep g y)) F.c F.left F.right

theorem cancel₁ (f : F.M → K) :
    ((n:ℝ) - F.spent₁ f + F.revealed₁ f)/n = F.available₁ := by
  have he := expect_add F.c F.left F.right
    (fun x _ _ => shannonEntropy (keep f x)) (fun x _ _ => privateEntropy x)
  simp only [keep_split] at he
  rw [expect_add] at he
  have h := Dialogue.budget false F.c F.left F.right
  simp only [Bool.false_eq_true,↓reduceIte] at h
  have hl : shannonEntropy F.left = n + shannonEntropy F.m := by
    rw [left,source,prior,fair_entropy,mul_one]
  have hk : shannonEntropy (keep f F.left) = n + shannonEntropy (F.m.map f) := keep_prior _ _ _
  unfold spent₁ revealed₁ available₁ debit₁ residual₁
  congr 1
  linarith only [he,h,hl,hk]

theorem cancel₂ (f : F.N → K) :
    ((n:ℝ) - F.spent₂ f + F.revealed₂ f)/n = F.available₂ := by
  have he := expect_add F.c F.left F.right
    (fun _ y _ => shannonEntropy (keep f y)) (fun _ y _ => privateEntropy y)
  simp only [keep_split] at he
  rw [expect_add] at he
  have h := Dialogue.budget true F.c F.left F.right
  simp only [Bool.false_eq_true,↓reduceIte] at h
  have hl : shannonEntropy F.right = n + shannonEntropy F.q := by
    rw [right,source,prior,fair_entropy,mul_one]
  have hk : shannonEntropy (keep f F.right) = n + shannonEntropy (F.q.map f) := keep_prior _ _ _
  unfold spent₂ revealed₂ available₂ debit₂ residual₂
  congr 1
  linarith only [he,h,hl,hk]
end Frame
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.keep, ``Xor.keep_prior, ``Xor.keep_split, ``Xor.Frame.spent₁, ``Xor.Frame.spent₂, ``Xor.Frame.revealed₁, ``Xor.Frame.revealed₂, ``Xor.Frame.cancel₁, ``Xor.Frame.cancel₂] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
