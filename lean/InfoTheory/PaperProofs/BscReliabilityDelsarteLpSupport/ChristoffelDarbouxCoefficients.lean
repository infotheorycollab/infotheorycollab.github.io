import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.KrawtchoukProducts
import Lean.Util.CollectAxioms

/-! # Krawtchouk coefficients of the Christoffel–Darboux certificate -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private def certificatePrefactor (n t : ℕ) : ℝ :=
  2 * (n.choose t : ℝ) / ((t : ℝ) + 1)

private def certificateWeight (n j : ℕ) (a : ℝ) : ℝ :=
  krawtchouk n j a / (n.choose j : ℝ)

/-- The product of the Christoffel–Darboux kernel and the signed two-term
Krawtchouk combination. This expression is defined at the cutoff itself. -/
def cdCertificate (n t : ℕ) (a c₁ c₂ x : ℝ) : ℝ :=
  certificatePrefactor n t *
    (∑ j ∈ range (t + 1), certificateWeight n j a * krawtchouk n j x) *
    (c₁ * krawtchouk n t x + c₂ * krawtchouk n (t + 1) x)

/-- Coefficients of the certificate in the normalized Krawtchouk basis. -/
def cdCertificateCoeffs (n t : ℕ) (a c₁ c₂ : ℝ) (k : Fin (n + 1)) : ℝ :=
  certificatePrefactor n t * ∑ j ∈ range (t + 1), certificateWeight n j a *
    (c₁ * krawtchoukProductCoeffs n j t k + c₂ * krawtchoukProductCoeffs n j (t + 1) k)

theorem cdCertificateCoeffs_nonneg {n t : ℕ} {a c₁ c₂ : ℝ}
    (ha : ∀ j ≤ t, 0 ≤ krawtchouk n j a) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (k : Fin (n + 1)) : 0 ≤ cdCertificateCoeffs n t a c₁ c₂ k := by
  apply mul_nonneg (by unfold certificatePrefactor; positivity)
  refine sum_nonneg fun j hj => mul_nonneg ?_ (add_nonneg ?_ ?_)
  · exact div_nonneg (ha j (Nat.le_of_lt_succ (mem_range.mp hj))) (Nat.cast_nonneg _)
  · exact mul_nonneg hc₁ (krawtchoukProductCoeffs_nonneg n j t k)
  · exact mul_nonneg hc₂ (krawtchoukProductCoeffs_nonneg n j (t + 1) k)

theorem cdCertificate_eq_norm_sum {n i : ℕ} (hi : i ≤ n) (t : ℕ) (a c₁ c₂ : ℝ) :
    cdCertificate n t a c₁ c₂ (i : ℝ) =
      ∑ k : Fin (n + 1), cdCertificateCoeffs n t a c₁ c₂ k * krawtchoukNorm n k.1 i := by
  let coeff (j : ℕ) (k : Fin (n + 1)) :=
    c₁ * krawtchoukProductCoeffs n j t k + c₂ * krawtchoukProductCoeffs n j (t + 1) k
  have hExpand (j : ℕ) :
      krawtchouk n j i * (c₁ * krawtchouk n t i + c₂ * krawtchouk n (t + 1) i) =
        ∑ k : Fin (n + 1), coeff j k * krawtchoukNorm n k.1 i := by
    calc
      _ = c₁ * (krawtchouk n j i * krawtchouk n t i) +
          c₂ * (krawtchouk n j i * krawtchouk n (t + 1) i) := by ring
      _ = _ := by
        rw [krawtchouk_mul_eq_norm_sum hi j t, krawtchouk_mul_eq_norm_sum hi j (t + 1)]
        simp_rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by dsimp [coeff]; ring
  have hInner (j : ℕ) :
      (certificateWeight n j a * krawtchouk n j i) *
          (c₁ * krawtchouk n t i + c₂ * krawtchouk n (t + 1) i) =
        ∑ k : Fin (n + 1), certificateWeight n j a * (coeff j k * krawtchoukNorm n k.1 i) := by
    rw [mul_assoc, hExpand, mul_sum]
  unfold cdCertificate
  rw [mul_assoc, sum_mul]
  simp_rw [hInner, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  change _ = (certificatePrefactor n t *
    ∑ j ∈ range (t + 1), certificateWeight n j a * coeff j k) * krawtchoukNorm n k.1 i
  rw [mul_assoc, sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Only the degree-`t` squared term contributes to the constant coefficient. -/
theorem cdCertificateCoeffs_zero {n t : ℕ} (ht : t ≤ n) (a c₁ c₂ : ℝ) :
    cdCertificateCoeffs n t a c₁ c₂ 0 =
      (2 * (n.choose t : ℝ) / ((t : ℝ) + 1)) * (c₁ * krawtchouk n t a) := by
  unfold cdCertificateCoeffs
  change certificatePrefactor n t * _ = certificatePrefactor n t * _
  congr 1
  rw [sum_eq_single t]
  · rw [krawtchoukProductCoeffs_zero, krawtchoukProductCoeffs_zero, if_pos rfl,
      if_neg (Nat.ne_of_lt (Nat.lt_succ_self t)), mul_zero, add_zero]
    have hChoose : (n.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero ht)
    unfold certificateWeight
    field_simp [hChoose]
  · intro j hj hne
    have hnext : j ≠ t + 1 := Nat.ne_of_lt (mem_range.mp hj)
    simp [krawtchoukProductCoeffs_zero, hne, hnext]
  · simp

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``cdCertificateCoeffs_nonneg, ``cdCertificate_eq_norm_sum,
      ``cdCertificateCoeffs_zero] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
