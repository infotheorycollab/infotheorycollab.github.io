import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxAsymptotic
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxCoefficients
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxEnvelope
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxKernel
import Lean.Util.CollectAxioms

/-! # The finite Christoffel–Darboux energy certificate -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

private def cdCombination (n t : ℕ) (a x : ℝ) : ℝ :=
  -krawtchouk n (t + 1) a * krawtchouk n t x +
    krawtchouk n t a * krawtchouk n (t + 1) x

private def cdValue (n t : ℕ) (a x : ℝ) : ℝ :=
  cdCertificate n t a (-krawtchouk n (t + 1) a) (krawtchouk n t a) x

private def cdCoeff (n t : ℕ) (a : ℝ) (j : Fin (n + 1)) : ℝ :=
  cdCertificateCoeffs n t a (-krawtchouk n (t + 1) a) (krawtchouk n t a) j

private lemma cdCombination_self (n t : ℕ) (a : ℝ) :
    cdCombination n t a a = 0 := by
  unfold cdCombination
  ring

private lemma cdValue_eq_square_div {n t : ℕ} (ht : t < n) {a x : ℝ} (hax : a ≠ x) :
    cdValue n t a x = cdCombination n t a x ^ 2 / (a - x) := by
  have hIdentity := krawtchouk_christoffel_darboux_div ht hax
  change cdCombination n t a x / (a - x) = _ at hIdentity
  change (2 * (n.choose t : ℝ) / ((t : ℝ) + 1)) *
    (∑ j ∈ Finset.range (t + 1),
      (krawtchouk n j a / (n.choose j : ℝ)) * krawtchouk n j x) *
    cdCombination n t a x = _
  have hKernel :
      (∑ j ∈ Finset.range (t + 1),
        (krawtchouk n j a / (n.choose j : ℝ)) * krawtchouk n j x) =
      ∑ j ∈ Finset.range (t + 1), krawtchouk n j a * krawtchouk n j x / (n.choose j : ℝ) := by
    exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div₀ _ _ _
  rw [hKernel, ← hIdentity]
  ring

private lemma cdValue_nonpos {n t : ℕ} (ht : t < n) {a x : ℝ} (hax : a ≤ x) :
    cdValue n t a x ≤ 0 := by
  rcases hax.lt_or_eq with h | rfl
  · rw [cdValue_eq_square_div ht h.ne]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h.le)
  · unfold cdValue cdCertificate
    change _ * _ * cdCombination n t a a ≤ 0
    simp [cdCombination_self]

private lemma cdChoose_step (n t : ℕ) :
    (n.choose (t + 1) : ℝ) * ((t : ℝ) + 1) =
      (n.choose t : ℝ) * ((n - t : ℕ) : ℝ) := by
  exact_mod_cast Nat.choose_succ_right_eq n t

private lemma cdKrawtchouk_at_zero (n j : ℕ) :
    krawtchouk n j 0 = (n.choose j : ℝ) := by
  simpa only [Nat.cast_zero] using
    (krawtchouk_eq_discrete (n := n) (i := 0) (Nat.zero_le n) j).trans
      CompoundBscZReliability.krawtchouk_zero

private lemma cdValue_zero_and_ratio {n t : ℕ} (ht : t < n) {a : ℝ} (ha : 0 < a)
    (hc₁ : 0 < -krawtchouk n (t + 1) a) (hc₂ : 0 < krawtchouk n t a)
    (hBalance : -krawtchouk n (t + 1) a * (n.choose t : ℝ) =
      krawtchouk n t a * (n.choose (t + 1) : ℝ)) :
    0 < cdCoeff n t a 0 ∧
      cdValue n t a 0 / cdCoeff n t a 0 =
        2 * ((n - t : ℕ) : ℝ) / a * (n.choose t : ℝ) := by
  let c₁ := -krawtchouk n (t + 1) a
  let c₂ := krawtchouk n t a
  have hC : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have ht₁ : 0 < (t : ℝ) + 1 := by positivity
  have hConstant : cdCoeff n t a 0 =
      (2 * (n.choose t : ℝ) / ((t : ℝ) + 1)) * (c₁ * c₂) :=
    cdCertificateCoeffs_zero ht.le a c₁ c₂
  have hDiagonal : cdValue n t a 0 =
      4 / a * (c₁ * c₂) * (n.choose t : ℝ) * (n.choose (t + 1) : ℝ) := by
    rw [cdValue_eq_square_div ht ha.ne', sub_zero]
    unfold cdCombination
    rw [cdKrawtchouk_at_zero, cdKrawtchouk_at_zero]
    change (c₁ * (n.choose t : ℝ) + c₂ * (n.choose (t + 1) : ℝ)) ^ 2 / a = _
    calc
      _ = 4 * (c₁ * (n.choose t : ℝ)) * (c₂ * (n.choose (t + 1) : ℝ)) / a := by
        rw [show c₁ * (n.choose t : ℝ) = c₂ * (n.choose (t + 1) : ℝ) from hBalance]
        ring
      _ = _ := by ring
  constructor
  · rw [hConstant]
    exact mul_pos (div_pos (mul_pos (by norm_num) hC) ht₁) (mul_pos hc₁ hc₂)
  · rw [hDiagonal, hConstant, (eq_div_iff ht₁.ne').mpr (cdChoose_step n t)]
    have hc₁' : c₁ ≠ 0 := hc₁.ne'
    have hc₂' : c₂ ≠ 0 := hc₂.ne'
    field_simp [ha.ne', hC.ne', ht₁.ne', hc₁', hc₂']; ring

private lemma cdBalance_ratio {n t : ℕ} (ht : t < n) {a : ℝ}
    (hBalance : -krawtchouk n (t + 1) a * (n.choose t : ℝ) =
      krawtchouk n t a * (n.choose (t + 1) : ℝ)) :
    -krawtchouk n (t + 1) a =
      krawtchouk n t a * (((n - t : ℕ) : ℝ) / ((t : ℝ) + 1)) := by
  let q : ℝ := ((n - t : ℕ) : ℝ) / ((t : ℝ) + 1)
  have ht₁ : 0 < (t : ℝ) + 1 := by positivity
  have hC : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have hChoose : (n.choose (t + 1) : ℝ) = (n.choose t : ℝ) * q := by
    dsimp only [q]
    exact ((eq_div_iff ht₁.ne').mpr (cdChoose_step n t)).trans (mul_div_assoc _ _ _)
  apply mul_right_cancel₀ hC.ne'
  calc
    _ = krawtchouk n t a * (n.choose (t + 1) : ℝ) := hBalance
    _ = _ := by rw [hChoose]; ring

private lemma cdCombination_eq_shell {n t : ℕ} (ht : t < n) {a : ℝ}
    (hBalance : -krawtchouk n (t + 1) a * (n.choose t : ℝ) =
      krawtchouk n t a * (n.choose (t + 1) : ℝ)) (x : ℝ) :
    cdCombination n t a x =
      krawtchouk n t a * Real.sqrt (((n - t : ℕ) : ℝ) / ((t : ℝ) + 1)) *
        christoffelDarbouxShellPolynomial n t x := by
  let q : ℝ := ((n - t : ℕ) : ℝ) / ((t : ℝ) + 1)
  have hN : 0 < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have ht₁ : 0 < (t : ℝ) + 1 := by positivity
  have hq : 0 < q := div_pos hN ht₁
  have hSqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hInverse : ((t : ℝ) + 1) / ((n - t : ℕ) : ℝ) = q⁻¹ := by
    dsimp only [q]
    rw [inv_div]
  unfold cdCombination christoffelDarbouxShellPolynomial
  rw [cdBalance_ratio ht hBalance, hInverse, Real.sqrt_inv]
  change _ = krawtchouk n t a * Real.sqrt q *
    (Real.sqrt q * krawtchouk n t x + (Real.sqrt q)⁻¹ * krawtchouk n (t + 1) x)
  have hSquare : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hUnit : Real.sqrt q * (Real.sqrt q)⁻¹ = 1 := mul_inv_cancel₀ hSqrt.ne'
  linear_combination
    -(krawtchouk n t a * krawtchouk n t x) * hSquare -
      (krawtchouk n t a * krawtchouk n (t + 1) x) * hUnit

private lemma cdValue_shell_ratio {n t i : ℕ} (ht : t < n) {a z : ℝ} (hia : (i : ℝ) < a)
    (hz : 0 < z) (hc₁ : 0 < -krawtchouk n (t + 1) a) (hc₂ : 0 < krawtchouk n t a)
    (hBalance : -krawtchouk n (t + 1) a * (n.choose t : ℝ) =
      krawtchouk n t a * (n.choose (t + 1) : ℝ)) :
    cdValue n t a i / cdCoeff n t a 0 / z ^ i =
      ((t : ℝ) + 1) * (christoffelDarbouxShellPolynomial n t i) ^ 2 /
        (2 * (a - (i : ℝ)) * (n.choose t : ℝ) * z ^ i) := by
  let q : ℝ := ((n - t : ℕ) : ℝ) / ((t : ℝ) + 1)
  let c₁ := -krawtchouk n (t + 1) a
  let c₂ := krawtchouk n t a
  let p := christoffelDarbouxShellPolynomial n t i
  have hC : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have ht₁ : 0 < (t : ℝ) + 1 := by positivity
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht)) ht₁
  have hGap : 0 < a - (i : ℝ) := sub_pos.mpr hia
  have hSquare : cdCombination n t a i ^ 2 = c₁ * c₂ * p ^ 2 := by
    rw [cdCombination_eq_shell ht hBalance]
    change (c₂ * Real.sqrt q * p) ^ 2 = _
    rw [mul_pow, mul_pow, Real.sq_sqrt hq.le,
      show c₁ = c₂ * q from cdBalance_ratio ht hBalance]
    ring
  rw [cdValue_eq_square_div ht hia.ne', hSquare,
    show cdCoeff n t a 0 = _ from cdCertificateCoeffs_zero ht.le a c₁ c₂]
  have hc₁' : c₁ ≠ 0 := hc₁.ne'
  have hc₂' : c₂ ≠ 0 := hc₂.ne'
  field_simp [hGap.ne', hC.ne', ht₁.ne', hz.ne', hc₁', hc₂']; ring

/-- The explicit polynomial bounds the energy of every Delsarte-feasible
spectrum by the diagonal ratio and the Cauchy envelope at the real cutoff. -/
theorem christoffelDarboux_energy_finite {n t : ℕ} (ht₀ : 1 ≤ t) (ht : 2 * t + 1 ≤ n)
    {r z : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hz : 0 < z)
    (hBase : 1 ≤ ((1 - r) ^ 2) / ((1 + r) ^ 2 * z))
    (hRoot₀ : 0 < krawtchoukSmallestRoot n t)
    (hRoot : krawtchoukSmallestRoot n (t - 1) ≤ (1 / 2 - r / (1 + r ^ 2)) * (n : ℝ)) :
    ∃ a : ℝ, krawtchoukSmallestRoot n t < a ∧ a < krawtchoukSmallestRoot n (t - 1) ∧
      ∀ {M : ℝ} {A : Fin (n + 1) → ℝ}, DelsarteFeasible n M A →
        M ≤ 2 * ((n - t : ℕ) : ℝ) / a * (n.choose t : ℝ) +
          2 * christoffelDarbouxCutoffEnvelope r z (1 / 2 - r / (1 + r ^ 2)) n t *
            delsarteEnergy z A := by
  have htn : t < n := by omega
  obtain ⟨a, hLower, hUpper, hc₁, hPositive, hBalance⟩ :=
    krawtchouk_christoffel_darboux_point ht₀ htn hRoot₀
  have ha : 0 < a := hRoot₀.trans hLower
  have hc₂ : 0 < krawtchouk n t a := hPositive t le_rfl
  have hnSub : 0 < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htn
  have hChoose : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htn.le
  obtain ⟨hf₀, hDiagonal⟩ := cdValue_zero_and_ratio htn ha hc₁ hc₂ hBalance
  have hScale := cdCombination_eq_shell htn hBalance a
  rw [cdCombination_self] at hScale
  have hShellZero : christoffelDarbouxShellPolynomial n t a = 0 :=
    (mul_eq_zero.mp hScale.symm).resolve_left
      (mul_pos hc₂ (Real.sqrt_pos.mpr (div_pos hnSub (by positivity)))).ne'
  let δ : ℝ := 1 / 2 - r / (1 + r ^ 2)
  let B := christoffelDarbouxCutoffEnvelope r z δ n t
  let u : ℝ := ((1 - r) ^ 2) / ((1 + r) ^ 2 * z)
  let P : ℝ := (n : ℝ) * max 1 (Real.log ((1 + r) / (1 - r)) + Real.pi) * (1 + r⁻¹) ^ 2 /
    (2 * (n.choose t : ℝ)) * ((1 + r) ^ (2 * n) / r ^ (2 * t))
  have hP : 0 ≤ P := by
    have hMax : 0 ≤ max 1 (Real.log ((1 + r) / (1 - r)) + Real.pi) :=
      (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
    unfold P
    positivity
  have hB : B = P * u ^ (δ * (n : ℝ)) := by
    change (n : ℝ) * (max 1 (Real.log ((1 + r) / (1 - r)) + Real.pi) * (1 + r⁻¹) ^ 2 / 2) /
      (n.choose t : ℝ) * ((1 + r) ^ (2 * n) / r ^ (2 * t)) * u ^ (δ * (n : ℝ)) = _
    unfold P
    field_simp [hChoose.ne', hr₀.ne'] <;> ring
  have hU : 0 ≤ u := (by norm_num : (0 : ℝ) ≤ 1).trans hBase
  have hB₀ : 0 ≤ B := hB.symm ▸ mul_nonneg hP (Real.rpow_nonneg hU _)
  have hGrid (i : Fin (n + 1)) :
      cdValue n t a i.1 = ∑ k : Fin (n + 1), cdCoeff n t a k * krawtchoukNorm n k.1 i.1 :=
    cdCertificate_eq_norm_sum (Nat.le_of_lt_succ i.2) t a _ _
  refine ⟨a, hLower, hUpper, ?_⟩
  intro M A hA
  have hBelow (i : Fin (n + 1)) (hia : (i.1 : ℝ) < a) :
      cdValue n t a i.1 / z ^ i.1 ≤ cdCoeff n t a 0 * B := by
    have hEnvelope := christoffel_darboux_shell_envelope ht hr₀ hr₁ hz hia
      (hUpper.le.trans hRoot) hShellZero
    rw [← cdValue_shell_ratio htn hia hz hc₁ hc₂ hBalance] at hEnvelope
    have hCutoff : (i.1 : ℝ) ≤ δ * (n : ℝ) := hia.le.trans (hUpper.le.trans hRoot)
    have hMonotone : P * u ^ i.1 ≤ B := by
      rw [hB, ← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBase hCutoff) hP
    have hNorm : cdValue n t a i.1 / cdCoeff n t a 0 / z ^ i.1 ≤ B := by
      exact hEnvelope.trans hMonotone
    rw [div_right_comm] at hNorm
    simpa only [mul_comm] using (div_le_iff₀ hf₀).mp hNorm
  have hFinite := cd_dual_energy_finite (f_coeff := cdCoeff n t a) hz (mul_nonneg hf₀.le hB₀) hA
    (cdCertificateCoeffs_nonneg (fun j hj => (hPositive j hj).le) hc₁.le hc₂.le)
    (fun i hi => hGrid i ▸ cdValue_nonpos htn hi)
    (fun i _ hi => hGrid i ▸ hBelow i hi)
  have hGridZero : cdValue n t a 0 =
      ∑ k : Fin (n + 1), cdCoeff n t a k * krawtchoukNorm n k.1 0 := by
    simpa only [Fin.val_zero, Nat.cast_zero] using hGrid (0 : Fin (n + 1))
  rw [← hGridZero] at hFinite
  have hNormalized := (le_div_iff₀ hf₀).mpr hFinite
  have hCancel : (2 * (cdCoeff n t a 0 * B) * delsarteEnergy z A) / cdCoeff n t a 0 =
      2 * B * delsarteEnergy z A := by
    field_simp [hf₀.ne']
  rw [add_div, hDiagonal, hCancel] at hNormalized
  exact hNormalized

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``christoffelDarboux_energy_finite).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "christoffelDarboux_energy_finite depends on disallowed axioms: {extra}"
