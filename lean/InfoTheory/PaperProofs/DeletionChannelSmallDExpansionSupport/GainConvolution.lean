import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainShortened
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainRatio

/-! Normalize the triangular output recurrence and sum the effects of splits over all shorter positive lengths. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

def partialSum (f : ℕ → ℂ) (n : ℕ) := ∑ i : Fin n, f i.val
def B (f : ℕ → ℂ) (n : ℕ) := forward f n + n/2*f 0 + partialSum f n

def splitSum (a : Direction) (n : ℕ) (z : ℂ) :=
  ∑ i : Fin n, shortened a i.rev.val z * ratio a i.val z

theorem rev_index (i : Fin n) : i.rev.val+i.val+1 = n := by
  simp only [Fin.rev]
  omega

theorem ratio_eq (a : Direction) (n : ℕ) (z : ℂ) :
    ratio a n z = (shortened a n z + rawC a z z 0 * splitSum a n z) /
      (1-rawC a z z 0 ^ 2) := by
  have hs : splitSum a n z =
      (∑ i : Fin n, rawC a z z (n-i.val) * outputC a z z i.val) * 2^(n+1) := by
    rw [splitSum,sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    have he := rev_index i
    rw [shortened,ratio,show n-i.val=i.rev.val+1 by omega,
      show (2:ℂ)^(n+1)=2^(i.rev.val+1)*2^(i.val+1) by rw [← pow_add]; congr 1; omega]
    ring
  rw [hs,ratio,outputC,shortened]
  ring

theorem reverse_sum (f : ℕ → ℂ) (n : ℕ) :
    (∑ i : Fin n, f i.rev.val) = partialSum f n :=
  Equiv.sum_comp Fin.revPerm (fun i : Fin n => f i.val)

theorem reverse_linear (n : ℕ) :
    (∑ i : Fin n, (i.rev.val:ℂ)) = (n:ℂ)*(n-1)/2 := by
  have hh : (∑ i : Fin n, ((i.rev.val:ℂ)+i.val+1)) = ∑ _ : Fin n, (n:ℂ) :=
    sum_congr rfl (fun i _ => by exact_mod_cast rev_index i)
  have he : (∑ i : Fin n, (i.rev.val:ℂ)) = ∑ i : Fin n, (i.val:ℂ) :=
    reverse_sum (fun k => (k:ℂ)) n
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linear_combination hh/2 + he/2

def OutputTrack (a b : Direction) (n : ℕ) :=
  Tracks (ratio a n) (ratio b n) 1 (Z n) (H a n+B Z n) (Δ a b n) (B (Δ a b) n)

theorem split_track (a b : Direction) (n : ℕ) (ih : ∀ i < n, OutputTrack a b i) :
    ∃ r t, Tracks (splitSum a n) (splitSum b n) n
      (2*partialSum Z n-n*(n-1:ℂ)/4) r (2*partialSum (Δ a b) n) t := by
  have hx := Tracks.sum univ (fun i : Fin n =>
    (shortened_track a b i.rev.val).mul (show Tracks _ _ _ _ _ _ _ from ih i.val i.isLt))
  refine ⟨_,_,hx.change_values ?_ ?_ rfl ?_ rfl⟩
  · simp
  · simp only [one_mul,mul_one,sum_add_distrib,sum_sub_distrib,← sum_div,
      reverse_sum Z,reverse_linear]
    unfold partialSum
    ring
  · simp only [one_mul,mul_one,sum_add_distrib,reverse_sum (Δ a b)]
    unfold partialSum
    ring

open Lean in
run_cmd do
  for nm in #[``rev_index,``ratio_eq,``reverse_sum,``reverse_linear,``split_track] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
