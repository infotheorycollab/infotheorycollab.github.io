import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Interpolation
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SandwichBound

/-! The insertion functional is linear and annihilates every observable whose sweep is an endpoint difference. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

theorem sweep_sub (v w : Word n → ℂ) (x : Word (n+n)) :
    sweep (v-w) x = sweep v x - sweep w x := by
  simp only [sweep,Pi.sub_apply,sum_sub_distrib]

theorem tested_sub (v f g : Word n → ℂ) : tested v (f-g) = tested v f - tested v g := by
  rw [tested,tested,tested,← sandwich_sub]
  congr 1
  funext i j
  simp only [insertion,sweep_sub,mul_sub]

theorem tested_scale (v g : Word n → ℂ) (c : ℂ) :
    tested v (fun i => c*g i) = c * tested v g := by
  have hh (x y : Word n) : insertion v (fun i => c*g i) x y = c * insertion v g x y := by
    simp only [insertion,sweep,← mul_sum]
    ring
  unfold tested sandwich
  rw [← scale_right]
  congr 1
  funext i
  unfold action
  simp only [hh,mul_assoc,uniform_scale]

theorem tested_endpoint {v g : Word n → ℂ} (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    (f : Word n → ℂ) (he : ∀ x y, sweep g (Fin.append x y) = f x - f y) :
    tested v g = 0 := by
  let K := defect v
  let R := limitVector K
  let B := fun i j => 1+K i j
  let H := fun i => f i * R i
  have ha : action (insertion v g) R =
      fun i => root K * H i - action B H i := by
    funext i
    have ht (j) : insertion v g i j * R j =
        f i * (B i j * R j) - B i j * H j := by
      unfold insertion B K defect H
      rw [he]
      ring
    rw [action]
    simp only [ht,uniform_diff,uniform_scale]
    change f i * action (fun a b => 1+K a b) R i - action B H i = _
    rw [show action (fun a b => 1+K a b) R i = root K * R i from congrFun (direct_action hv) i]
    dsimp only [H]
    ring
  change pairing (limitVector (flip K)) (action (insertion v g) R) = 0
  rw [ha]
  have hh (l a b : Word n → ℂ) : pairing l (fun i => a i-b i) = pairing l a - pairing l b :=
    by simp only [pairing,mul_sub,uniform_diff]
  rw [hh _ (fun i => root K * H i) (action B H),scale_right,left_identity hv,sub_self]

open Lean in
run_cmd do
  for nm in #[``sweep_sub,``tested_sub,``tested_scale,``tested_endpoint] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
