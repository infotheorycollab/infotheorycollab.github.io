import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ActionDerivative

/-! Differentiate the normalized eigenvalue using the left eigenvector to eliminate the derivative of the right eigenvector. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Filter
open scoped Topology
variable {α : Type*} [Fintype α] [Nonempty α]

def overlap (K : α → α → ℂ) := pairing (limitVector (flip K)) (limitVector K)
def sandwich (K D : α → α → ℂ) :=
  pairing (limitVector (flip K)) (action D (limitVector K))

theorem overlap_lower {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2) :
    2/3 ≤ ‖overlap K‖ :=
  pairing_lower (by rwa [flip_energy]) h

theorem root_variation {K : ℂ → α → α → ℂ} {D : α → α → ℂ} {z : ℂ}
    (hk : ∀ i j, HasDerivAt (fun w => K w i j) (D i j) z)
    (h : ∀ᶠ w in 𝓝 z, energy (K w) ≤ (1/32:ℝ)^2)
    (hv : ∀ i, DifferentiableAt ℂ (fun w => limitVector (K w) i) z)
    (hr : DifferentiableAt ℂ (fun w => root (K w)) z) :
    HasDerivAt (fun w => root (K w)) (sandwich (K z) D / overlap (K z)) z := by
  let u (i : α) := deriv (fun w => limitVector (K w) i) z
  let a := deriv (fun w => root (K w)) z
  have hu (i) : HasDerivAt (fun w => limitVector (K w) i) (u i) z := (hv i).hasDerivAt
  have ha : HasDerivAt (fun w => root (K w)) a z := hr.hasDerivAt
  have he : (fun i => action D (limitVector (K z)) i +
      action (fun a b => 1 + K z a b) u i) =
      (fun i => a * limitVector (K z) i + root (K z) * u i) := by
    funext i
    apply (deriv_action hk (f := fun w => limitVector (K w)) hu i).unique
    refine (ha.mul (hu i)).congr_of_eventuallyEq ?_
    filter_upwards [h] with w hw
    exact congrFun (direct_action hw) i
  have hh := congrArg (pairing (limitVector (flip (K z)))) he
  rw [pairing_add,pairing_add,left_identity h.self_of_nhds,scale_right,scale_right,
    add_left_inj] at hh
  apply ha.congr_deriv
  have hn : overlap (K z) ≠ 0 :=
    norm_pos_iff.mp (by linarith [overlap_lower h.self_of_nhds])
  exact (eq_div_iff hn).mpr hh.symm

open Lean in
run_cmd do
  for nm in #[``overlap_lower,``root_variation] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
