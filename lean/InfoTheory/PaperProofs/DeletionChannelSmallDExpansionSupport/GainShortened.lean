import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainTrack
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainShiftJets

/-! Explicit sensitivities of shortened runs, including the mass of a completely deleted run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey

def Z (n : ℕ) := (centered center n:ℂ)
def H (a : Direction) (n : ℕ) := (a.val n:ℂ)
def Δ (a b : Direction) (n : ℕ) := H a n-H b n

theorem shift_track (a b : Direction) (n k : ℕ) :
    Tracks (shifted a n k) (shifted b n k) 1 (Z n+(k+1)/2)
      (H a n+(k+1)/2*Z (n+1)+(k+2)*(k+1)/8)
      (Δ a b n) ((k+1)/2*Δ a b (n+1)) := by
  have hh : ((k+2).choose k:ℂ) = (k+2:ℂ)*(k+1)/2 := by
    rw [Nat.choose_symm_add,Nat.cast_choose_two]
    push_cast
    ring
  refine ⟨(shifted_series a n k).1,(shifted_series b n k).1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [shifted_coeff,sum_range_succ,sum_range_zero] <;>
    norm_num [shiftedCoeff,Nat.choose_succ_self_right,hh,Z,H,Δ,show 1+n=n+1 by omega] <;> ring

theorem survival_track (k : ℕ) :
    Tracks (fun z => (1-z)^k) (fun z => (1-z)^k) 1 (-k:ℂ)
      ((k:ℂ)*(k-1)/2) 0 0 := by
  have h : Tracks (fun z => 1-z) (fun z => 1-z) 1 (-1) 0 0 0 := by
    have ha : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
    have hc (m : ℕ) : coefficient (fun z => 1-z) m =
        (if m=0 then 1 else 0) + (if m=1 then -1 else 0) := by
      have hf : AnalyticAt ℂ (fun z : ℂ => 1*z^0) 0 := by fun_prop
      have hg : AnalyticAt ℂ (fun z : ℂ => -1*z^1) 0 := by fun_prop
      rw [show (fun z : ℂ => 1-z) = (fun z => 1*z^0)+(fun z => -1*z^1) by
        ext z : 1; rw [Pi.add_apply]; ring,Singular.coeff_add hf hg,
        monomial_coeff,monomial_coeff]
    refine ⟨ha,ha,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [hc]
  induction k with
  | zero =>
    refine ⟨by fun_prop,by fun_prop,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [coefficient,iteratedDeriv_const]
  | succ k ih =>
    simp only [pow_succ]
    apply (ih.mul h).change_values <;> push_cast <;> ring

theorem atom_track (a b : Direction) :
    Tracks (fun z => rawC a z z 0) (fun z => rawC b z z 0) 0 (1/2)
      (Z 0/2+1/4) 0 (Δ a b 0/2) := by
  have h : Tracks (fun z => z/2) (fun z => z/2) 0 (1/2) 0 0 0 := by
    refine ⟨by fun_prop,by fun_prop,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [coefficient,iteratedDeriv_div_const,iteratedDeriv_fun_id]
  simp only [raw_atom]
  apply (h.mul (shift_track a b 0 0)).change_values <;> ring

def shortened (a : Direction) (n : ℕ) (z : ℂ) := rawC a z z (n+1)*2^(n+1)

def forward (f : ℕ → ℂ) (n : ℕ) := (n+2:ℂ)/2*f (n+1)-(n+1:ℂ)*f n

theorem shortened_track (a b : Direction) (n : ℕ) :
    Tracks (shortened a n) (shortened b n) 1 (Z n-n/2)
      (H a n+forward Z n+((n:ℂ)^2-3*n-2)/8) (Δ a b n) (forward (Δ a b) n) := by
  unfold shortened
  simp only [raw_shifted]
  apply ((survival_track (n+1)).mul (shift_track a b n (n+1))).change_values <;>
    (try unfold forward) <;> push_cast <;> ring

open Lean in
run_cmd do
  for nm in #[``shift_track,``survival_track,``atom_track,``shortened_track] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
