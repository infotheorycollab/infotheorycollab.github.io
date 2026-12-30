import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Transpose
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AnalyticRoot

/-! Product rule for a varying kernel and vector, with all sums taken against the uniform probability measure. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] {z : ℂ}

theorem uniform_add (f g : α → ℂ) :
    uniform (fun i => f i + g i) = uniform f + uniform g := by
  simp only [uniform,sum_add_distrib,add_div]

theorem pairing_add (l f g : α → ℂ) :
    pairing l (fun i => f i + g i) = pairing l f + pairing l g := by
  simp only [pairing,mul_add,uniform_add]

theorem deriv_average {f : ℂ → α → ℂ} {u : α → ℂ}
    (hf : ∀ i, HasDerivAt (fun w => f w i) (u i) z) :
    HasDerivAt (fun w => uniform (f w)) (uniform u) z := by
  unfold uniform
  exact (HasDerivAt.fun_sum (fun i _ => hf i)).div_const _

theorem deriv_action {K : ℂ → α → α → ℂ} {D : α → α → ℂ} {f : ℂ → α → ℂ} {u : α → ℂ}
    (hk : ∀ i j, HasDerivAt (fun w => K w i j) (D i j) z)
    (hf : ∀ i, HasDerivAt (fun w => f w i) (u i) z) (i : α) :
    HasDerivAt (fun w => action (fun a b => 1 + K w a b) (f w) i)
      (action D (f z) i + action (fun a b => 1 + K z a b) u i) z := by
  unfold action
  rw [← uniform_add]
  exact deriv_average (f := fun w j => (1 + K w i j) * f w j)
    (fun j => ((hk i j).const_add 1).mul (hf j))

theorem left_identity {K : α → α → ℂ} [Nonempty α] (h : energy K ≤ (1/32:ℝ)^2)
    (u : α → ℂ) :
    pairing (limitVector (flip K)) (action (fun a b => 1 + K a b) u) =
      root K * pairing (limitVector (flip K)) u := by
  have ht : energy (flip K) ≤ (1/32:ℝ)^2 := by rwa [flip_energy]
  rw [dual_pairing,show flip (fun i j => 1+K i j) = (fun i j => 1+flip K i j) by rfl,
    direct_action ht,scale_left,flip_root h]

open Lean in
run_cmd do
  for nm in #[``uniform_add,``pairing_add,``deriv_average,``deriv_action,``left_identity] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
