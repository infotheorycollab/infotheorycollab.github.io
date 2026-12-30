import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Bounds
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.EqualMarginal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


def modulus (m : ℕ) (δ : ℝ) := if 2 ≤ m then phi m δ else 0

lemma modulus_nonneg {δ : ℝ} (h : 0 ≤ δ) (m : ℕ) : 0 ≤ modulus m δ := by
  unfold modulus
  split
  · exact phi_nonneg ‹_› h
  · exact le_rfl

def row (W : DMC X Y) (x : X) : ProbDist Y := ⟨W.trans x,W.nonneg x,W.sum_one x⟩

def Close (W W' : DMC X Y) (δ : ℝ) := ∀ x, tvDistance (row W x) (row W' x) ≤ δ

variable {W W' : DMC X Y} {δ : ℝ}

theorem joint_close (h : Close W W' δ) (P : ProbDist X) :
    tvDistance (W.joint P) (W'.joint P) ≤ δ := by
  rw [tvDistance,Fintype.sum_prod_type,Finset.mul_sum]
  calc
    _ ≤ ∑ x, P.pmf x * δ := by
      refine Finset.sum_le_sum fun x _ => ?_
      have H := mul_le_mul_of_nonneg_left (h x) (P.nonneg x)
      simp only [tvDistance,row] at H
      simp only [DMC.joint,← mul_sub,abs_mul,abs_of_nonneg (P.nonneg x),← Finset.mul_sum]
      rwa [mul_left_comm]
    _ = δ := by rw [← Finset.sum_mul,P.sum_one,one_mul]

theorem cmi_close [Nonempty Y] (P Q : ProbDist (A × Y × B)) (h : tvDistance P Q ≤ δ)
    (he : P.map (fun t => (t.1,t.2.2)) = Q.map (fun t => (t.1,t.2.2))) :
    |condMutualInfo P - condMutualInfo Q| ≤ modulus (Fintype.card Y) δ := by
  unfold modulus
  split
  next hy =>
    rw [← swapXY_cmi P,← swapXY_cmi Q]
    apply cmi_equal_marginal_fst hy _ _ ((swapXY_tv P Q).trans h)
    right
    rwa [swapXY_YZ,swapXY_YZ]
  next hy =>
    have h₁ : Fintype.card Y = 1 := by have := Fintype.card_pos (α := Y);omega
    have hp := info_bound P
    have hq := info_bound Q
    simp [h₁,log2] at hp hq
    exact abs_le.mpr ⟨by linarith [condMutualInfo_nonneg P],by linarith [condMutualInfo_nonneg Q]⟩

open Lean in
run_cmd do
  for n in #[``joint_close, ``cmi_close, ``modulus_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
