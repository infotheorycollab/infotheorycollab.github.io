import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedInputs
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorReplacement
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyConvexity

/-! Application of the named universal recovery theorem to the finite-block reference. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder

/-- Cited input from Junge, Renner, Sutter, Wilde and Winter, Theorem 2.1
and Remarks 2.2 and 2.4, with the fidelity consequences in
`JungeCptpRecoveryHyp`. The hypothesis applies to the displayed Kraus
channel when its receiver is obtained by a CPTP degrading map. Its recovery
is trace preserving on the full receiver because the reference receiver
state there is faithful. -/
def JungeCptpRecoveryInput {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] (K : E → Matrix B A ℂ) : Prop :=
  (∀ X, (krausLinear K X).trace = X.trace) →
  ∀ (D : Matrix E E ℂ →ₗ[ℂ] Matrix B B ℂ),
    HasKrausForm D → (∀ Y, (D Y).trace = Y.trace) →
    (∀ X, D (krausComplement K X) = krausLinear K X) →
    ∀ σ, IsDensityMatrix σ → IsStrictlyPos (krausLinear K σ) →
      Nonempty (JungeCptpRecoveryHyp (krausLinear K) (krausComplement K) σ)

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] {n : ℕ}

/-- The exact replacement floor supplies the faithful receiver required by
the cited recovery input on all reference states, including singular and
entangled n-copy states. -/
theorem finite_block_reference_recovery
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hNtp : ∀ Y, (N Y).trace = Y.trace)
    (K : E → Matrix (Fin n → B) (Fin n → A) ℂ)
    (hK : krausLinear K = tensorLinear (fun _ => N))
    {β : ℝ} (hβ : 0 < β)
    (hFloor : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus))
    (D : Matrix E E ℂ →ₗ[ℂ] Matrix (Fin n → B) (Fin n → B) ℂ)
    (hD : HasKrausForm D) (hDtp : ∀ Y, (D Y).trace = Y.trace)
    (hDegrade : ∀ X, D (krausComplement K X) = krausLinear K X)
    (hJunge : JungeCptpRecoveryInput K)
    (σ : Matrix (Fin n → A) (Fin n → A) ℂ) (hσ : IsDensityMatrix σ) :
    Nonempty (JungeCptpRecoveryHyp (krausLinear K) (krausComplement K) σ) := by
  apply hJunge (fun X => by rw [hK]; exact tensorLinear_trace_preserving _ (fun _ => hNtp) X)
    D hD hDtp hDegrade σ hσ
  rw [hK]
  have h := tensorLinear_replacement_state_floor (n := n) (fun _ => N)
    hβ.le (fun _ => hFloor) hσ.1 hσ.2
  have hd : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  simpa only [sub_add_cancel] using
    posSemidef_add_smul_one_strictlyPos h (by positivity : 0 < (β / Fintype.card B) ^ n)

run_cmd do
  let result := ``finite_block_reference_recovery
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
