import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockZeroQ
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockLessNoisy
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockSpectrum
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorComposition

/-! The two channel-generic conclusions of the finite-blocklength theorem. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {A B E J : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J]

/-- The coherent-information gap and both Choi-radius conclusions, for actual
products of the stated one-use receivers and complements. The sole cited
input is the universal recovery theorem applied after verifying antidegradability
and faithfulness of the reference receiver. -/
theorem thm_finite_block_choi_neighborhoods {n : ℕ} (hn : 1 ≤ n)
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : HasKrausForm N) (hM : HasKrausForm M)
    (hNtp : ∀ Y, (N Y).trace = Y.trace) (hMtp : ∀ Y, (M Y).trace = Y.trace)
    (K₁ : E → Matrix B A ℂ) (L₁ : J → Matrix B A ℂ)
    (hK₁ : krausLinear K₁ = N) (hL₁ : krausLinear L₁ = M)
    (D : Matrix E E ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hD : HasKrausForm D) (hDtp : ∀ Y, (D Y).trace = Y.trace)
    (hDegrade : ∀ X, D (krausComplement K₁ X) = N X)
    (hJunge : JungeCptpRecoveryInput (tensorKraus (n := n) (fun _ => K₁)))
    {β κ : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1) (hκ : 1 ≤ κ)
    (hFloor : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus))
    (hCeiling : HasKrausForm ((κ : ℂ) • krausLinear replacementKraus - N)) :
    let K := tensorKraus (n := n) (fun _ => K₁)
    let L := tensorKraus (n := n) (fun _ => L₁)
    let e := relativeChoiNorm N M
    (∀ (μ γ : ℝ), 0 < μ → 0 < γ →
      PairedEigenstateHyp (krausLinear K) (krausComplement K) μ γ →
      let g := μ * γ / (2 * (1 + μ))
      (∀ ρ, IsDensityMatrix ρ →
        coherentInfoNat (krausLinear K) (krausComplement K) ρ ≤ -g * (1 - ‖ρ‖)) ∧
      (e ≤ g / (4 * (n : ℝ) ^ 2 * Real.log (2 * (Fintype.card B : ℝ) / β)) →
        IsGreatest {c : ℝ | ∃ ρ, IsDensityMatrix ρ ∧
          coherentInfoNat (krausLinear L) (krausComplement L) ρ = c} 0)) ∧
    (e ≤ (β ^ n) ^ 2 * (β ^ n / κ ^ n) ^ 8 * (β / (2 * (Fintype.card B : ℝ))) ^ n /
        (32 * (n : ℝ)) →
      IsLessNoisyRaw (krausLinear L) (krausComplement L) ∧
        singleLetterPrivateInfo (krausLinear L) (krausComplement L) = 0) := by
  let K := tensorKraus (n := n) (fun _ => K₁)
  let L := tensorKraus (n := n) (fun _ => L₁)
  let Dn := tensorLinear (n := n) (fun _ => D)
  let Kc := krausLinear (fun b : B => Matrix.of fun i a => K₁ i b a)
  have hK : krausLinear K = tensorLinear (fun _ => N) := by
    dsimp [K]
    rw [← tensorLinear_eq_tensorKraus]
    simp only [hK₁]
  have hL : krausLinear L = tensorLinear (fun _ => M) := by
    dsimp [L]
    rw [← tensorLinear_eq_tensorKraus]
    simp only [hL₁]
  have hDn : HasKrausForm Dn := tensorLinear_hasKrausForm _ (fun _ => hD)
  have hDntp : ∀ Y, (Dn Y).trace = Y.trace := tensorLinear_trace_preserving _ (fun _ => hDtp)
  have hDcomp : D.comp Kc = N := by
    apply LinearMap.ext
    intro Y
    simpa only [LinearMap.comp_apply, Kc, krausComplement_eq_krausLinear] using hDegrade Y
  have hDnDegrade X : Dn (krausComplement K X) = krausLinear K X := by
    change tensorLinear (fun _ => D) (krausComplement (tensorKraus (fun _ => K₁)) X) = _
    rw [tensorKraus_complement_eq_tensorLinear, ← LinearMap.comp_apply, tensorLinear_comp]
    change tensorLinear (fun _ : Fin n => D.comp Kc) X = krausLinear K X
    rw [hDcomp, ← hK]
  have hRecovery σ (hσ : IsDensityMatrix σ) :
      Nonempty (JungeCptpRecoveryHyp (krausLinear K) (krausComplement K) σ) :=
    finite_block_reference_recovery N hNtp K hK hβ hFloor Dn hDn hDntp hDnDegrade hJunge σ hσ
  dsimp only
  constructor
  · intro μ γ hμ hγ hPair
    constructor
    · intro ρ hρ
      let V := krausStinespring K
      have hV : Vᴴ * V = 1 := by
        apply krausStinespring_isometry K
        rw [hK]
        exact tensorLinear_trace_preserving _ (fun _ => hNtp)
      have hOut : stinespringOut V = fun Y => krausLinear K Y :=
        funext fun Y => stinespringOut_krausStinespring K Y
      have hEnv : stinespringEnv V = krausComplement K :=
        funext fun Y => stinespringEnv_krausStinespring K Y
      have hMax := posSemidef_isGreatest_eigenvalue_norm hρ.1
      obtain ⟨recovery⟩ := hRecovery ρ hρ
      have hPairV : PairedEigenstateHyp (stinespringOut V) (stinespringEnv V) μ γ := by
        rwa [hOut, hEnv]
      have hRecoveryV : JungeUniversalRecoveryHyp (stinespringOut V) (stinespringEnv V) ρ := by
        rw [hOut, hEnv]
        exact recovery.toJungeUniversalRecoveryHyp
      have hGap := thm_finite_block_paired_gap_channel hV hμ hγ.le hρ
        (fun i => hMax.2 ⟨i, rfl⟩) hPairV hRecoveryV
      simpa only [hOut, hEnv] using hGap
    · intro he
      exact thm_finite_block_zero_Q1_chi_perturbation hn N M hN hM hNtp hMtp
        K L hK hL hβ hβ₁ hμ hγ hFloor hPair
        (fun ρ hρ => (hRecovery ρ hρ).some.toJungeUniversalRecoveryHyp) he
  · intro he
    exact thm_finite_block_lessNoisy_and_zero_P1_of_choi_perturbation hn N M hN hM hNtp hMtp
      K L hK hL Dn hDn hDntp hDnDegrade hJunge hβ hβ₁ hκ hFloor hCeiling he

run_cmd do
  let result := ``thm_finite_block_choi_neighborhoods
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
