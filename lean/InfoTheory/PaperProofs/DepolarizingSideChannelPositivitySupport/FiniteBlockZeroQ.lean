import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockChannels
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockReceiverMix
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockEnvironmentMix

/-! The complete channel mixture and attained coherent-information maximum in Theorem 5(1b). -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A B E J : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

/-- The finite-block perturbation preserves the zero coherent-information
maximum under the stated paired-eigenstate and cited recovery hypotheses. -/
theorem thm_finite_block_zero_Q1_chi_perturbation {n : ℕ} (hn : 1 ≤ n)
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : HasKrausForm N) (hM : HasKrausForm M)
    (hNtp : ∀ Y, (N Y).trace = Y.trace) (hMtp : ∀ Y, (M Y).trace = Y.trace)
    (K : E → Matrix (Fin n → B) (Fin n → A) ℂ)
    (L : J → Matrix (Fin n → B) (Fin n → A) ℂ)
    (hK : krausLinear K = tensorLinear (fun _ => N))
    (hL : krausLinear L = tensorLinear (fun _ => M))
    {β μ γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hμ : 0 < μ) (hγ : 0 < γ)
    (hFloor : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus))
    (hPair : PairedEigenstateHyp (krausLinear K) (krausComplement K) μ γ)
    (hRecovery : ∀ ρ, IsDensityMatrix ρ →
      JungeUniversalRecoveryHyp (krausLinear K) (krausComplement K) ρ)
    (he : relativeChoiNorm N M ≤ (μ * γ / (2 * (1 + μ))) /
      (4 * (n : ℝ) ^ 2 * Real.log (2 * (Fintype.card B : ℝ) / β))) :
    IsGreatest {c : ℝ | ∃ ρ, IsDensityMatrix ρ ∧
      coherentInfoNat (krausLinear L) (krausComplement L) ρ = c} 0 := by
  let VN := krausStinespring K
  let VM := krausStinespring L
  have hVNout : stinespringOut VN = fun Y => krausLinear K Y :=
    funext fun Y => stinespringOut_krausStinespring K Y
  have hVNenv : stinespringEnv VN = krausComplement K :=
    funext fun Y => stinespringEnv_krausStinespring K Y
  have hVMout : stinespringOut VM = fun Y => krausLinear L Y :=
    funext fun Y => stinespringOut_krausStinespring L Y
  have hVMenv : stinespringEnv VM = krausComplement L :=
    funext fun Y => stinespringEnv_krausStinespring L Y
  have hVN : VNᴴ * VN = 1 := by
    apply krausStinespring_isometry
    rw [hK]
    exact tensorLinear_trace_preserving _ (fun _ => hNtp)
  have hPairV : PairedEigenstateHyp (stinespringOut VN) (stinespringEnv VN) μ γ := by
    simpa only [hVNout, hVNenv] using hPair
  have hRecoveryV : ∀ ρ, IsDensityMatrix ρ →
      JungeUniversalRecoveryHyp (stinespringOut VN) (stinespringEnv VN) ρ := by
    intro ρ hρ
    rw [hVNout, hVNenv]
    exact hRecovery ρ hρ
  have hUpper : ∀ ρ, IsDensityMatrix ρ →
      coherentInfoNat (stinespringOut VM) (stinespringEnv VM) ρ ≤ 0 := by
    by_cases hDim : Nontrivial (Fin n → A)
    · letI := hDim
      let C := 2 * (Fintype.card B : ℝ) / β
      let e := relativeChoiNorm N M
      let g := μ * γ / (2 * (1 + μ))
      have hγ1 := pairedEigenstate_gamma_le_one hVN hPairV
      have hg0 : 0 < g := by unfold g; positivity
      have hg1 : g ≤ 1 / 2 := by
        unfold g
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hγ1)]
      have hdN : 1 ≤ Fintype.card B := Fintype.card_pos
      have hd : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast hdN
      have hC : 2 ≤ C := by unfold C; rw [le_div_iff₀ hβ]; linarith
      have he0 : 0 ≤ e := by unfold e relativeChoiNorm; exact norm_nonneg _
      obtain ⟨hne, hT, _, _⟩ := open_zero_Q1_neighborhood hn hg0 hg1 hC he0 he
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hne' : e ≤ (n : ℝ) * e := by simpa using mul_le_mul_of_nonneg_right hn' he0
      have he' : e < 1 / 2 := hne'.trans_lt hne
      have hAT : (1 - 2 * e) ^ n ≤ (1 - e) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith) n
      have hKtp (Y : Matrix (Fin n → A) (Fin n → A) ℂ) : (krausLinear K Y).trace = Y.trace := by
        rw [hK]
        exact tensorLinear_trace_preserving _ (fun _ => hNtp) _
      have hLtp (Y : Matrix (Fin n → A) (Fin n → A) ℂ) : (krausLinear L Y).trace = Y.trace := by
        rw [hL]
        exact tensorLinear_trace_preserving _ (fun _ => hMtp) _
      have hKfloor :
          HasKrausForm (krausLinear K - ((β ^ n : ℝ) : ℂ) • krausLinear replacementKraus) := by
        rw [hK, ← tensorLinear_replacement_eq_replacement]
        exact tensorLinear_cp_lower _ (krausLinear replacementKraus)
          ⟨replacementKraus, rfl⟩ hβ.le (fun _ => hFloor)
      have hCN := normalizedChoi_posDef_of_replacement_floor (krausLinear K) (pow_pos hβ n) hKfloor
      have hCP : HasKrausForm (krausLinear L - (((1 - e) ^ n : ℝ) : ℂ) • krausLinear K) := by
        rw [hL, hK]
        have hCN₁ := normalizedChoi_posDef_of_replacement_floor N hβ hFloor
        have hCM₁ := (normalizedChoi_posSemidef_iff _).2 hM
        exact tensorLinear_cp_lower _ N hN (by linarith)
          (fun _ => cp_lower_relativeChoiNorm N M hCN₁ hCM₁)
      apply thm_finite_block_zero_Q1_channel (n := n) hVN hn hμ hγ hg1 hC he0 he hPairV hRecoveryV
      intro ρ hρ lam _ hAtt _
      let p := hρ.1.isHermitian.eigenvalues
      let ψ : (Fin n → A) → (Fin n → A) → ℂ :=
        fun i j => (hρ.1.isHermitian.eigenvectorUnitary : Matrix (Fin n → A) (Fin n → A) ℂ) j i
      let φ := fun i => Matrix.vecMulVec (ψ i) (star (ψ i))
      obtain ⟨hp, hp1, hφ, hDecomp⟩ := density_spectral_pure_ensemble hρ
      change (∀ i, 0 ≤ p i) at hp
      change (∑ i, p i) = 1 at hp1
      change (∀ i, IsDensityMatrix (φ i)) at hφ
      change ρ = ∑ i, (p i : ℂ) • φ i at hDecomp
      obtain ⟨m, hm⟩ := hAtt
      change p m = lam at hm
      have hRec := finite_block_receiver_holevo_mix N M hN hM hNtp hMtp hβ hFloor he'.le
        p hp hp1 φ hφ m
      dsimp only at hRec
      rw [← hK, ← hL, hm] at hRec
      have hEnv := finite_block_environment_holevo_mix K L (show 0 < (1 - e) ^ n by linarith)
        hCN hCP hKtp hLtp p hp hp1 φ hφ
      have hNonneg : 0 ≤ holevoNat p (fun i => krausLinear K (φ i)) := by
        apply holevoNat_nonneg_density p _ hp hp1
        intro i
        exact ⟨krausLinear_posSemidef K (hφ i).1, (hKtp _).trans (hφ i).2⟩
      have hInfoN := stinespring_coherentInfo_holevo_of_pure VN p ψ hp
      have hInfoM := stinespring_coherentInfo_holevo_of_pure VM p ψ hp
      change coherentInfoNat (stinespringOut VN) (stinespringEnv VN) (∑ i, (p i : ℂ) • φ i) = _ at hInfoN
      change coherentInfoNat (stinespringOut VM) (stinespringEnv VM) (∑ i, (p i : ℂ) • φ i) = _ at hInfoM
      rw [← hDecomp] at hInfoN hInfoM
      rw [hVNout, hVNenv] at hInfoN
      rw [hVMout, hVMenv] at hInfoM
      rw [hVNout, hVNenv, hVMout, hVMenv]
      change coherentInfoNat (krausLinear L) (krausComplement L) ρ ≤
        (1 - e) ^ n * coherentInfoNat (krausLinear K) (krausComplement K) ρ +
          (1 - (1 - 2 * e) ^ n) * (1 - lam) * (n : ℝ) * Real.log C
      rw [hInfoN, hInfoM]
      have hDifference := mul_nonneg (sub_nonneg.mpr hAT) hNonneg
      dsimp [C, e] at hDifference hEnv ⊢
      nlinarith only [hRec, hEnv, hDifference]
    · letI : Subsingleton (Fin n → A) := not_nontrivial_iff_subsingleton.mp hDim
      intro ρ hρ
      rw [stinespring_coherentInfo_subsingleton_input VM hρ]
  simpa only [hVMout, hVMenv] using
    stinespring_coherentInfo_max_zero VM hUpper

run_cmd do
  let axioms ← Lean.collectAxioms ``thm_finite_block_zero_Q1_chi_perturbation
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "thm_finite_block_zero_Q1_chi_perturbation depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
