import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockComplete
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
namespace Block

variable {X B E C F R : Type}
  [Fintype X] [Fintype B] [Fintype E] [Fintype C] [Fintype F] [Fintype R]
  [DecidableEq X] [DecidableEq B] [DecidableEq E] [DecidableEq C] [DecidableEq F]
  [DecidableEq R] [Nonempty X] [Nonempty R]

/-- The integral is computed on occupied output spaces. The two isometries
identify those spaces by intertwining on every input. Existence of the
compressions separately follows from occupied. -/
theorem polynomial_channels {d : ℕ} {p : Polynomial ℝ}
    (hd : 0 < d) (hp : p.natDegree ≤ d) (h1 : p.eval 1 = 0)
    (N : Chan X B E) (M : Chan X C F)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (L : Chan (R × X) I E) (K : Chan (R × X) J F)
    {V : Matrix (R × B) I ℂ} {U : Matrix (R × C) J ℂ}
    (hv : Vᴴ*V = 1) (hl : (L.out 1).PosDef) (he : ∀ A, V*L.out A*Vᴴ = (carry R N).out A)
    (hu : Uᴴ*U = 1) (hk : (K.out 1).PosDef) (hf : ∀ A, U*K.out A*Uᴴ = (carry R M).out A)
    {W D : Op (R × X)} (hw : IsState W) (hw' : IsStrictlyPos W) (hD : D.IsHermitian)
    (hi : 0 < ∫ s in (0:ℝ)..1, p.eval s ^ 2 *
      (fisher (L.out W) (L.out D) s - fisher (K.out W) (K.out D) s)) :
    ∃ ρ : Bit → Op (Slot d × (R × X)), (∀ i, IsState (ρ i)) ∧ trL (ρ 0) = trL (ρ 1) ∧
      holevoNat (fun _ : Bit => 1/2) (fun i => M.refOut (assoc (ρ i))) <
      holevoNat (fun _ : Bit => 1/2) (fun i => N.refOut (assoc (ρ i))) := by
  obtain ⟨ρ,hρ,hm,hg⟩ := polynomial hd hp h1 (respects L hl d) (respects K hk d) hw hw' hD hi
  refine ⟨ρ,hρ,hm,?_⟩
  rw [carry_information M hρ,carry_information N hρ,
    carry_gap (carry R N) L hv he hρ,carry_gap (carry R M) K hu hf hρ]
  exact hg

def LessNoisy (N : Chan X B E) (M : Chan X C F) :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Op (A × X)),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, IsState (ρ i)) →
    holevoNat p (fun i => M.refOut (ρ i)) ≤ holevoNat p (fun i => N.refOut (ρ i))

theorem less_noisy_pearson (N : Chan X B E) (M : Chan X C F)
    (h : LessNoisy N M) {ρ ω : Op (R × X)} (hρ : IsState ρ) (hω : IsState ω) :
    Dominates (N.refOut ω) (N.refOut ρ - N.refOut ω)
      (M.refOut ω) (M.refOut ρ - M.refOut ω) := by
  have hu : binary_order (carry R M) (carry R N) := by
    intro d σ hσ
    rw [← carry_information M hσ,← carry_information N hσ]
    exact h (Slot d × R) 2 (fun _ => 1/2) (fun i => assoc (σ i))
      (fun _ => by norm_num) (by rw [Fin.sum_univ_two]; norm_num)
      (fun i => assoc_state (hσ i))
  simpa only [carry_out] using general_pearson _ _ hu hω hρ

end Block

open Lean in
run_cmd do
  for n in #[``Block.polynomial_channels, ``Block.LessNoisy, ``Block.less_noisy_pearson] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
