import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedFiniteBlockRecovery
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockEnvironmentMix
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockReceiverRelEnt
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.RecoveryDeficiency
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ReplacementPostselection

/-! End-to-end less-noisy order and zero private information near the reference channel. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Supported-pair relative entropy order implies finite-ensemble Holevo order,
also when the ensemble state and complementary outputs are singular. -/
theorem isLessNoisyRaw_of_supported_relEnt {I B E : Type*}
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (M : Matrix I I ℂ →ₗ[ℂ] Matrix B B ℂ) (Mc : Matrix I I ℂ →ₗ[ℂ] Matrix E E ℂ)
    (horder : ∀ ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ → suppIncluded ρ σ →
      relEntNat (M ρ) (M σ) ≤ relEntNat (Mc ρ) (Mc σ)) :
    IsLessNoisyRaw M Mc := by
  intro m p ρ hp hp1 hρ
  unfold holevoNat
  let σ : Matrix I I ℂ := ∑ x : Fin m, (p x : ℂ) • ρ x
  have hσ : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · exact posSemidef_sum Finset.univ _ fun x _ =>
        (hρ x).1.smul (Complex.zero_le_real.mpr (hp x))
    · simp only [σ, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        fun x => (hρ x).2, mul_one, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  have hM : (∑ x : Fin m, (p x : ℂ) • M (ρ x)) = M σ := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (M.map_smul _ _).symm
  have hMc : (∑ x : Fin m, (p x : ℂ) • Mc (ρ x)) = Mc σ := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (Mc.map_smul _ _).symm
  rw [hM, hMc]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_lt_of_le (hp x) with hx₀ | hx
  · simp [← hx₀]
  · exact mul_le_mul_of_nonneg_left (horder (ρ x) σ (hρ x) hσ
      (suppIncluded_positive_weight hp (fun y => (hρ y).1) hx)) hx.le

variable {A B E J : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J]

/-- The explicit Choi-radius neighborhood gives less-noisy dominance and zero
single-letter private information for the literal n-use channels. -/
theorem thm_finite_block_lessNoisy_and_zero_P1_of_choi_perturbation {n : ℕ} (hn : 1 ≤ n)
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : HasKrausForm N) (hM : HasKrausForm M)
    (hNtp : ∀ Y, (N Y).trace = Y.trace) (hMtp : ∀ Y, (M Y).trace = Y.trace)
    (K : E → Matrix (Fin n → B) (Fin n → A) ℂ)
    (L : J → Matrix (Fin n → B) (Fin n → A) ℂ)
    (hK : krausLinear K = tensorLinear (fun _ => N))
    (hL : krausLinear L = tensorLinear (fun _ => M))
    (D : Matrix E E ℂ →ₗ[ℂ] Matrix (Fin n → B) (Fin n → B) ℂ)
    (hD : HasKrausForm D) (hDtp : ∀ Y, (D Y).trace = Y.trace)
    (hDegrade : ∀ X, D (krausComplement K X) = krausLinear K X)
    (hJunge : JungeCptpRecoveryInput K)
    {β κ : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1) (hκ : 1 ≤ κ)
    (hFloor : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus))
    (hCeiling : HasKrausForm ((κ : ℂ) • krausLinear replacementKraus - N))
    (he : relativeChoiNorm N M ≤
      (β ^ n) ^ 2 * (β ^ n / κ ^ n) ^ 8 * (β / (2 * (Fintype.card B : ℝ))) ^ n /
        (32 * (n : ℝ))) :
    IsLessNoisyRaw (krausLinear L) (krausComplement L) ∧
      singleLetterPrivateInfo (krausLinear L) (krausComplement L) = 0 := by
  let e := relativeChoiNorm N M
  let b := β ^ n
  let k := κ ^ n
  let v := b / k
  let μ₀ := (β / (2 * (Fintype.card B : ℝ))) ^ n
  let t := (1 - e) ^ n
  let a := (1 - 2 * e) ^ n
  have he₀ : 0 ≤ e := by unfold e relativeChoiNorm; exact norm_nonneg _
  have hb : 0 < b := pow_pos hβ n
  have hb₁ : b ≤ 1 := pow_le_one₀ hβ.le hβ₁
  have hk : 0 < k := pow_pos (by linarith) n
  have hbk : b ≤ k := pow_le_pow_left₀ hβ.le (hβ₁.trans hκ) n
  have hv : 0 < v := div_pos hb hk
  have hv₁ : v ≤ 1 := (div_le_one hk).mpr hbk
  have hCard : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have hμ₀ : 0 < μ₀ := by unfold μ₀; positivity
  have hμ₁ : μ₀ ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨hne, ht, _, hPref, hPrefPos⟩ :=
    open_less_noisy_neighborhood_prefactor hn hb hb₁ hv hv₁ hμ₀ hμ₁ he₀ he
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hen : e ≤ (n : ℝ) * e := by simpa using mul_le_mul_of_nonneg_right hn₁ he₀
  have heHalf : e ≤ 1 / 2 := by linarith
  have ht₀ : 0 < t := by linarith
  have hat : a ≤ t := pow_le_pow_left₀ (by linarith) (by linarith) n
  have hKtp (Y : Matrix (Fin n → A) (Fin n → A) ℂ) : (krausLinear K Y).trace = Y.trace := by
    rw [hK]
    exact tensorLinear_trace_preserving _ (fun _ => hNtp) Y
  have hLtp (Y : Matrix (Fin n → A) (Fin n → A) ℂ) : (krausLinear L Y).trace = Y.trace := by
    rw [hL]
    exact tensorLinear_trace_preserving _ (fun _ => hMtp) Y
  have hKfloor : HasKrausForm (krausLinear K - (b : ℂ) • krausLinear replacementKraus) := by
    rw [hK, ← tensorLinear_replacement_eq_replacement]
    exact tensorLinear_cp_lower _ (krausLinear replacementKraus)
      ⟨replacementKraus, rfl⟩ hβ.le (fun _ => hFloor)
  have hKceiling : HasKrausForm ((k : ℂ) • krausLinear replacementKraus - krausLinear K) := by
    rw [hK, ← tensorLinear_replacement_eq_replacement]
    exact tensorLinear_cp_upper _ (fun _ => hN) (krausLinear replacementKraus) κ (fun _ => hCeiling)
  have hCN := normalizedChoi_posDef_of_replacement_floor (krausLinear K) hb hKfloor
  have hCP : HasKrausForm (krausLinear L - (t : ℂ) • krausLinear K) := by
    rw [hL, hK]
    have hCN₁ := normalizedChoi_posDef_of_replacement_floor N hβ hFloor
    have hCM₁ := (normalizedChoi_posSemidef_iff _).2 hM
    exact tensorLinear_cp_lower _ N hN (by linarith)
      (fun _ => cp_lower_relativeChoiNorm N M hCN₁ hCM₁)
  let τ := (Fintype.card (Fin n → B) : ℝ)⁻¹ • (1 : Matrix (Fin n → B) (Fin n → B) ℂ)
  have hScale (c : ℝ) {X : Matrix (Fin n → A) (Fin n → A) ℂ} (hX : X.PosSemidef) :
      (c : ℂ) • krausLinear replacementKraus X = (c * X.trace.re) • τ := by
    have hIm := (Complex.le_def.mp hX.trace_nonneg).2.symm
    have hTr : X.trace = (X.trace.re : ℂ) := Complex.ext rfl (by simpa using hIm)
    rw [replacementKraus_receiver, hTr, smul_smul]
    ext i j
    simp only [τ, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_re]
    ring
  have hLower {X : Matrix (Fin n → A) (Fin n → A) ℂ} (hX : X.PosSemidef) :
      (krausLinear K X - (b * X.trace.re) • τ).PosSemidef := by
    obtain ⟨P, hP⟩ := hKfloor
    have hPositive := krausLinear_posSemidef P hX
    rwa [← hP, LinearMap.sub_apply, LinearMap.smul_apply, hScale b hX] at hPositive
  have hUpper {X : Matrix (Fin n → A) (Fin n → A) ℂ} (hX : X.PosSemidef) :
      ((k * X.trace.re) • τ - krausLinear K X).PosSemidef := by
    obtain ⟨P, hP⟩ := hKceiling
    have hPositive := krausLinear_posSemidef P hX
    rwa [← hP, LinearMap.sub_apply, LinearMap.smul_apply, hScale k hX] at hPositive
  obtain ⟨S, hTrace, hPost⟩ := exists_replacement_environment_postselection K hb hKfloor
  let Lc := krausLinear (fun j : Fin n → B => Matrix.of fun i a => L i j a)
  have hLc (X : Matrix (Fin n → A) (Fin n → A) ℂ) : Lc X = krausComplement L X :=
    (krausComplement_eq_krausLinear L X).symm
  have hOrder ρ σ (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : suppIncluded ρ σ) :
      relEntNat (krausLinear L ρ) (krausLinear L σ) ≤ relEntNat (Lc ρ) (Lc σ) := by
    obtain ⟨recovery⟩ := finite_block_reference_recovery N hNtp K hK hβ hFloor
      D hD hDtp hDegrade hJunge σ hσ
    have hGap := finite_block_relative_entropy_gap_of_kraus_postselection K S hρ hσ hs
      recovery hb hbk τ hLower hUpper (fun hP => hTrace _ hP) hPost
    have hEnv := finite_block_environment_relative_entropy_mix K L ht₀ hCN hCP hKtp hLtp hρ hσ hs
    have hRec := finite_block_receiver_relEnt_mix N M hN hM hNtp hMtp hβ hFloor heHalf hρ hσ
    dsimp only at hRec
    rw [← hL, ← hK] at hRec
    have hNonneg : 0 ≤ relEntNat (krausLinear K ρ) (krausLinear K σ) := by
      unfold relEntNat
      exact mul_nonneg (Real.log_pos (by norm_num)).le
        (qRelEnt_nonneg (krausLinear_posSemidef K hρ.1) (krausLinear_posSemidef K hσ.1)
          (suppIncluded_krausLinear K hσ.1 hs) (by rw [hKtp, hKtp, hρ.2, hσ.2]))
    have hCoeff : (1 - a) / (2 * μ₀) ≤ t * (b ^ 2 * v ^ 8 / 16) := by
      change (15 / 512 : ℝ) * b ^ 2 * v ^ 8 ≤ t * b ^ 2 * v ^ 8 / 16 - (1 - a) / (2 * μ₀) at hPref
      nlinarith only [hPref, hPrefPos]
    rw [hLc, hLc]
    calc
      _ ≤ a * relEntNat (krausLinear K ρ) (krausLinear K σ) +
          ((1 - a) / (2 * μ₀)) * traceNorm (ρ - σ) ^ 2 := hRec
      _ ≤ t * relEntNat (krausLinear K ρ) (krausLinear K σ) +
          t * (b ^ 2 * v ^ 8 / 16) * traceNorm (ρ - σ) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hat hNonneg)
          (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))
      _ ≤ t * relEntNat (krausComplement K ρ) (krausComplement K σ) := by
        rw [mul_assoc, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ ht₀.le
        linarith only [hGap]
      _ ≤ _ := hEnv
  have hLess : IsLessNoisyRaw (krausLinear L) (krausComplement L) := by
    have hLcFun : (⇑Lc) = krausComplement L := funext hLc
    rw [← hLcFun]
    exact isLessNoisyRaw_of_supported_relEnt (krausLinear L) Lc hOrder
  refine ⟨hLess, singleLetterPrivateInfo_eq_zero_of_isLessNoisyRaw hLess ?_ ?_⟩
  · exact fun ρ hρ => ⟨krausLinear_posSemidef L hρ.1, (hLtp ρ).trans hρ.2⟩
  · intro ρ hρ
    rw [← hLc]
    refine ⟨krausLinear_posSemidef _ hρ.1, ?_⟩
    rw [hLc, krausComplement_trace, hLtp, hρ.2]

run_cmd do
  for result in #[``isLessNoisyRaw_of_supported_relEnt,
      ``thm_finite_block_lessNoisy_and_zero_P1_of_choi_perturbation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
