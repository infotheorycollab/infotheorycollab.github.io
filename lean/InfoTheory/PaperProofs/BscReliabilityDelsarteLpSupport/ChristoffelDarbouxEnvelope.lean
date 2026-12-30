import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.KrawtchoukCauchy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Lean.Util.CollectAxioms

/-! The direct and mean-value estimates inside the Christoffel–Darboux cutoff. -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

/-- The normalized linear combination used in the shell ratio in Theorem 4. -/
def christoffelDarbouxShellPolynomial (n t : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (((n - t : ℕ) : ℝ) / ((t : ℝ) + 1)) * krawtchouk n t x +
    Real.sqrt (((t : ℝ) + 1) / ((n - t : ℕ) : ℝ)) * krawtchouk n (t + 1) x

private def cdShellMagnitude (n : ℕ) (r x : ℝ) : ℝ :=
  (1 - r) ^ x * (1 + r) ^ ((n : ℝ) - x)

private def cdShellBound (n t : ℕ) (r x : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * (1 + r⁻¹) * cdShellMagnitude n r x / r ^ t

private def cdLogBound (r : ℝ) : ℝ := Real.log ((1 + r) / (1 - r)) + Real.pi

private lemma cdLogBound_nonneg {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) : 0 ≤ cdLogBound r := by
  have hlog : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
    Real.log_nonneg ((le_div_iff₀ (sub_pos.mpr hr₁)).mpr (by linarith))
  exact add_nonneg hlog Real.pi_pos.le

private lemma cdShellBound_nonneg (n t : ℕ) {r x : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 ≤ cdShellBound n t r x := by
  have hm : 0 < 1 - r := sub_pos.mpr hr₁
  have hp : 0 < 1 + r := by linarith
  unfold cdShellBound cdShellMagnitude
  positivity

private lemma cdShellBound_antitone (n t : ℕ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Antitone (cdShellBound n t r) := by
  intro x y hxy
  have hm : 0 < 1 - r := sub_pos.mpr hr₁
  have hp : 0 < 1 + r := by linarith
  have hM : cdShellMagnitude n r y ≤ cdShellMagnitude n r x := by
    unfold cdShellMagnitude
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hr₁) (by linarith) hxy
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (sub_le_sub_left hxy _)
    · positivity
    · positivity
  unfold cdShellBound
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)

private lemma cd_differentiable_krawtchouk (n k : ℕ) : Differentiable ℝ (krawtchouk n k) := by
  have hChoose (j : ℕ) : Differentiable ℝ (fun x => realChoose x j) := by
    induction j with
    | zero => simp [realChoose]
    | succ j ih =>
      change Differentiable ℝ (fun x : ℝ => realChoose x j * (x - (j : ℝ)) / ((j : ℝ) + 1))
      exact (ih.fun_mul (differentiable_id.sub_const (j : ℝ))).div_const ((j : ℝ) + 1)
  unfold krawtchouk
  apply Differentiable.fun_sum
  intro j _
  exact ((hChoose j).const_mul ((-1 : ℝ) ^ j)).mul
    ((hChoose (k - j)).comp (differentiable_id.const_sub (n : ℝ)))

private lemma cd_weighted_pair_bound {n t : ℕ} {r c₁ c₂ u v M : ℝ} (hr : 0 < r)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hcn₁ : c₁ ≤ Real.sqrt n) (hcn₂ : c₂ ≤ Real.sqrt n)
    (hu : |u| ≤ M / r ^ t) (hv : |v| ≤ M / r ^ (t + 1)) :
    |c₁ * u + c₂ * v| ≤ Real.sqrt n * (1 + r⁻¹) * M / r ^ t := by
  calc
    _ ≤ c₁ * |u| + c₂ * |v| := by
      simpa only [abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using abs_add_le (c₁ * u) (c₂ * v)
    _ ≤ Real.sqrt n * (M / r ^ t) + Real.sqrt n * (M / r ^ (t + 1)) :=
      add_le_add (mul_le_mul hcn₁ hu (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_le_mul hcn₂ hv (abs_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by rw [pow_succ]; field_simp [hr.ne']

private lemma cd_scaled_shell_bounds {n t : ℕ} (ht : 2 * t + 1 ≤ n) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    let q : ℝ → ℝ := fun x => Real.sqrt ((t : ℝ) + 1) * christoffelDarbouxShellPolynomial n t x
    Differentiable ℝ q ∧ ∀ {x : ℝ}, 0 ≤ x → x ≤ (1 / 2 - r / (1 + r ^ 2)) * (n : ℝ) →
      |q x| ≤ cdShellBound n t r x ∧ |deriv q x| ≤ cdLogBound r * cdShellBound n t r x := by
  intro q
  let s := (t : ℝ) + 1
  let m := ((n - t : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < n - t by omega)
  have hsm : s ≤ m := by dsimp [s, m]; exact_mod_cast (show t + 1 ≤ n - t by omega)
  have hsn : s ≤ (n : ℝ) := by dsimp [s]; exact_mod_cast (show t + 1 ≤ n by omega)
  have hmn : m ≤ (n : ℝ) := by dsimp [m]; exact_mod_cast Nat.sub_le n t
  let c₁ := Real.sqrt s * Real.sqrt (m / s)
  let c₂ := Real.sqrt s * Real.sqrt (s / m)
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hcn₁ : c₁ ≤ Real.sqrt (n : ℝ) := by
    dsimp [c₁]
    rw [← Real.sqrt_mul hs.le, show s * (m / s) = m by field_simp [hs.ne']]
    exact Real.sqrt_le_sqrt hmn
  have hcn₂ : c₂ ≤ Real.sqrt (n : ℝ) := by
    dsimp [c₂]
    rw [← Real.sqrt_mul hs.le]
    apply Real.sqrt_le_sqrt
    exact (mul_le_of_le_one_right hs.le ((div_le_one hm).mpr hsm)).trans hsn
  have hq : q = fun x : ℝ => c₁ * krawtchouk n t x + c₂ * krawtchouk n (t + 1) x := by
    funext x
    dsimp [q, christoffelDarbouxShellPolynomial, c₁, c₂, s, m]
    ring
  have hd₁ := cd_differentiable_krawtchouk n t
  have hd₂ := cd_differentiable_krawtchouk n (t + 1)
  rw [hq]
  refine ⟨(hd₁.const_mul c₁).fun_add (hd₂.const_mul c₂), ?_⟩
  intro x hx₀ hx
  have h₁ := krawtchouk_cauchy_circle_bounds_of_radius (n := n) (k := t) hr₀ hr₁ hx₀ hx
  have h₂ := krawtchouk_cauchy_circle_bounds_of_radius (n := n) (k := t + 1) hr₀ hr₁ hx₀ hx
  constructor
  · exact cd_weighted_pair_bound hr₀ hc₁ hc₂ hcn₁ hcn₂ h₁.1 h₂.1
  · rw [deriv_fun_add ((hd₁ x).const_mul c₁) ((hd₂ x).const_mul c₂),
      deriv_const_mul_field, deriv_const_mul_field]
    have hD₁ : |deriv (krawtchouk n t) x| ≤ cdLogBound r * cdShellMagnitude n r x / r ^ t := by
      simpa only [cdLogBound, cdShellMagnitude, mul_div_assoc] using h₁.2
    have hD₂ : |deriv (krawtchouk n (t + 1)) x| ≤ cdLogBound r * cdShellMagnitude n r x / r ^ (t + 1) := by
      simpa only [cdLogBound, cdShellMagnitude, mul_div_assoc] using h₂.2
    refine (cd_weighted_pair_bound hr₀ hc₁ hc₂ hcn₁ hcn₂ hD₁ hD₂).trans_eq ?_
    unfold cdShellBound
    ring

private lemma cdShellMagnitude_nat_sq {n i : ℕ} (hi : i ≤ n) {r z : ℝ} (hr₀ : 0 < r) (hz : 0 < z) :
    (cdShellMagnitude n r (i : ℝ)) ^ 2 / z ^ i =
      (1 + r) ^ (2 * n) * (((1 - r) ^ 2) / ((1 + r) ^ 2 * z)) ^ i := by
  have hp : 0 < 1 + r := by linarith
  have hpPow : (1 + r) ^ (n - i) = (1 + r) ^ n / (1 + r) ^ i := by
    apply (eq_div_iff (pow_ne_zero _ hp.ne')).mpr
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hnp : (1 + r) ^ (2 * n) = ((1 + r) ^ n) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : ((1 - r) ^ 2) ^ i = ((1 - r) ^ i) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]
  have hip : ((1 + r) ^ 2) ^ i = ((1 + r) ^ i) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]
  unfold cdShellMagnitude
  rw [← Nat.cast_sub hi, Real.rpow_natCast, Real.rpow_natCast, hpPow, hnp]
  simp only [div_pow, mul_pow, him, hip]
  field_simp [hp.ne', hz.ne']

/-- The uniform printed shell envelope, with one logarithmic factor in the close-shell case. -/
theorem christoffel_darboux_shell_envelope {n t i : ℕ} {r z a : ℝ}
    (ht : 2 * t + 1 ≤ n) (hr₀ : 0 < r) (hr₁ : r < 1) (hz : 0 < z)
    (hia : (i : ℝ) < a) (ha : a ≤ (1 / 2 - r / (1 + r ^ 2)) * (n : ℝ))
    (hzero : christoffelDarbouxShellPolynomial n t a = 0) :
    ((t : ℝ) + 1) * (christoffelDarbouxShellPolynomial n t (i : ℝ)) ^ 2 /
        (2 * (a - (i : ℝ)) * (n.choose t : ℝ) * z ^ i) ≤
      (n : ℝ) * max 1 (Real.log ((1 + r) / (1 - r)) + Real.pi) * (1 + r⁻¹) ^ 2 /
        (2 * (n.choose t : ℝ)) * ((1 + r) ^ (2 * n) / r ^ (2 * t)) *
          (((1 - r) ^ 2) / ((1 + r) ^ 2 * z)) ^ i := by
  let q (x : ℝ) := Real.sqrt ((t : ℝ) + 1) * christoffelDarbouxShellPolynomial n t x
  have hq : q a = 0 := by simp [q, hzero]
  obtain ⟨hd, hb⟩ := cd_scaled_shell_bounds ht hr₀ hr₁
  have hdir : |q (i : ℝ)| ≤ cdShellBound n t r i :=
    (hb (Nat.cast_nonneg i) (hia.le.trans ha)).1
  have hU : 0 ≤ cdShellBound n t r i := cdShellBound_nonneg n t hr₀ hr₁
  have hGap : 0 < a - (i : ℝ) := sub_pos.mpr hia
  have hC := cdLogBound_nonneg hr₀ hr₁
  have hsq : q (i : ℝ) ^ 2 / (a - (i : ℝ)) ≤ max 1 (cdLogBound r) * (cdShellBound n t r i) ^ 2 := by
    by_cases hwide : 1 ≤ a - (i : ℝ)
    · calc
        _ ≤ q (i : ℝ) ^ 2 := div_le_self (sq_nonneg _) hwide
        _ ≤ (cdShellBound n t r i) ^ 2 := by
          rw [← sq_abs (q (i : ℝ))]
          exact (sq_le_sq₀ (abs_nonneg _) hU).mpr hdir
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (cdLogBound r)) (sq_nonneg _)
    · obtain ⟨ξ, hξ, hξDeriv⟩ := exists_deriv_eq_slope q hia hd.continuous.continuousOn hd.differentiableOn
      have hξ₀ : 0 ≤ ξ := (Nat.cast_nonneg i).trans hξ.1.le
      have hder := (hb hξ₀ (hξ.2.le.trans ha)).2
      have hquotient : |q (i : ℝ)| / (a - (i : ℝ)) = |deriv q ξ| := by
        rw [hξDeriv, hq, zero_sub, abs_div, abs_neg, abs_of_pos hGap]
      have hquot := hquotient.trans_le (hder.trans
        (mul_le_mul_of_nonneg_left ((cdShellBound_antitone n t hr₀ hr₁) hξ.1.le) hC))
      calc
        _ = |q (i : ℝ)| * (|q (i : ℝ)| / (a - (i : ℝ))) := by rw [← sq_abs (q (i : ℝ)), sq, mul_div_assoc]
        _ ≤ cdShellBound n t r i * (cdLogBound r * cdShellBound n t r i) :=
          mul_le_mul hdir hquot (by positivity) hU
        _ = cdLogBound r * (cdShellBound n t r i) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right 1 (cdLogBound r)) (sq_nonneg _)
  have hi : i ≤ n := by
    have hcut : 1 / 2 - r / (1 + r ^ 2) ≤ (1 : ℝ) := by
      linarith [div_nonneg hr₀.le (by positivity : 0 ≤ 1 + r ^ 2)]
    have hin : (i : ℝ) ≤ (n : ℝ) :=
      (hia.le.trans ha).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg n))
    exact_mod_cast hin
  have hchoose : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ n)
  have hden : 0 < 2 * (n.choose t : ℝ) * z ^ i := by positivity
  have hpow : r ^ (2 * t) = (r ^ t) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  calc
    _ = (q (i : ℝ) ^ 2 / (a - (i : ℝ))) / (2 * (n.choose t : ℝ) * z ^ i) := by
      dsimp [q]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hGap.ne', hchoose.ne', hz.ne']
    _ ≤ max 1 (cdLogBound r) * (cdShellBound n t r i) ^ 2 / (2 * (n.choose t : ℝ) * z ^ i) :=
      div_le_div_of_nonneg_right hsq hden.le
    _ = ((n : ℝ) * max 1 (cdLogBound r) * (1 + r⁻¹) ^ 2 / (2 * (n.choose t : ℝ))) *
        (cdShellMagnitude n r (i : ℝ) ^ 2 / z ^ i) / (r ^ t) ^ 2 := by
      unfold cdShellBound
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hchoose.ne', hr₀.ne', hz.ne']
    _ = _ := by
      rw [cdShellMagnitude_nat_sq hi hr₀ hz, hpow]
      unfold cdLogBound
      ring

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let axs ← collectAxioms ``christoffel_darboux_shell_envelope
  let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "Christoffel–Darboux shell envelope depends on disallowed axioms: {extra}"
