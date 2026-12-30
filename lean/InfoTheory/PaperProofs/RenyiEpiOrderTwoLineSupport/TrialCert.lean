import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lemma 7: Trial Density Constants and Certified Numeric Interface

Defines the exact rational constants `Λ = 2.06`, `z = 1.914`, `ε = 1.15 × 10⁻⁴⁷`,
the cosine cap `ψ`, `B`, `Q`, `W`, the localization functions `X_e`, `Y_e`, `S_e`, `R_e`,
`H_e`, `M_e`, `ω_e`, and the degree-10 dilation test polynomial `D`, `D_s`, `m_q(s)`,
`λ_s`, `μ_s`.

Per `MANUSCRIPT_STANDARDS.md` §1.6, Lemma 7 (`lem:cert`, parts (a)–(g)) is certified
numerically in exact rational and interval arithmetic (`code/certify_trial.py`,
`code/certify_scale_localization.py`, and independently `code/referee2_trial.py`,
`code/referee2_scales.py`). The structure `TrialCertificate` bundles the exact
statements of Lemma 7(a)–(g) so that all downstream analytic results (Lemmas 9–12,
Propositions 1–2, Theorems 1–3) are formally proved in Lean 4 from `TrialCertificate`.
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

noncomputable section

/-- Period `Λ = 2.06`. -/
def Λ_cert : ℝ := 206 / 100

/-- Cap angle `z = 1.914`. -/
def z_cert : ℝ := 1914 / 1000

/-- Euler–Lagrange residual bound `ε = 1.15 × 10⁻⁴⁷`. -/
def eps_cert : ℝ := 115 / (10 : ℝ) ^ 49

/-- Truncated cosine cap `ψ(x) = (cos(2πx/Λ) - cos z)_+` on `[-Λ/2, Λ/2]`, `0` outside. -/
noncomputable def psi_cert (x : ℝ) : ℝ :=
  if |x| ≤ Λ_cert / 2 then max (Real.cos (2 * Real.pi * x / Λ_cert) - Real.cos z_cert) 0 else 0

/-- `B = (sin z - z cos z) / π`. -/
noncomputable def B_cert : ℝ :=
  (Real.sin z_cert - z_cert * Real.cos z_cert) / Real.pi

/-- `Q = (z/2 - (3/2) sin z cos z + z cos² z) / π`. -/
noncomputable def Q_cert : ℝ :=
  (z_cert / 2 - (3 / 2) * Real.sin z_cert * Real.cos z_cert + z_cert * (Real.cos z_cert) ^ 2) / Real.pi

/-- Normalized cap density `W = ψ / (Λ B)`. -/
noncomputable def W_cert (x : ℝ) : ℝ :=
  psi_cert x / (Λ_cert * B_cert)

/-- Localization cap bounds `X_e`, `Y_e`, `S_e`, `R_e`, `H_e`, `M_e`, `ω_e`. -/
def X_e (e : ℝ) : ℝ := 703358 / 1000000 + (519904 / 1000000) * e
def Y_e (e : ℝ) : ℝ := 703358 / 1000000 - (519903 / 1000000) * e
def S_e (e : ℝ) : ℝ := (Λ_cert * (1 + e) - 1) / 2
def R_e (e : ℝ) : ℝ := (Λ_cert * (1 - e) - 1) / 2
def H_e (e : ℝ) : ℝ := X_e e ^ 2 * Y_e e ^ 2 + (S_e e - X_e e ^ 2) * (R_e e - Y_e e ^ 2)
def M_e (e : ℝ) : ℝ := (72388 / 100000) * (1 - (3 / 2) * e ^ 2)
def omega_e (e : ℝ) : ℝ := (1 - e) ^ 2 / ((1 + e) ^ 2 + (1 - e) ^ 2)

/-- Even degree-10 dilation test polynomial `D(x)` on `[-1.55, 1.55]`, `0` outside. -/
def D_poly_raw (x : ℝ) : ℝ :=
  (1 / (10 : ℝ) ^ 6) *
    (975883 - 7732474 * x ^ 2 + 13615983 * x ^ 4 -
      10062217 * x ^ 6 + 3407775 * x ^ 8 - 437435 * x ^ 10)

def D_poly_deriv (x : ℝ) : ℝ :=
  (1 / (10 : ℝ) ^ 6) *
    (-2 * 7732474 * x + 4 * 13615983 * x ^ 3 -
      6 * 10062217 * x ^ 5 + 8 * 3407775 * x ^ 7 - 10 * 437435 * x ^ 9)

def D_poly (x : ℝ) : ℝ :=
  if |x| ≤ 155 / 100 then D_poly_raw x else 0

def D_s (s x : ℝ) : ℝ := D_poly (x / s)

/-- Dilation pairing `m_q(s) = ⟨D_s, q * q⟩`. -/
noncomputable def m_q (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  l2Inner (D_s s) (conv q q)

def lambda_s (s : ℝ) : ℝ := 984 / 1000 - (4 / 10) / s
def mu_s (s : ℝ) : ℝ := -(62 / 1000) - (16 / 100) / s

/-- **Lemma 7 (`lem:cert`, numerically proved)**:
Bundles the trial density `v`, its support radius `r`, and all finitely certified
properties (a)–(g) of Lemma 7. -/
structure TrialCertificate where
  v : ℝ → ℝ
  r : ℝ
  -- Part (a): v is a continuous, symmetric decreasing density with ‖v‖ = 1, supported in [-r, r],
  -- 0.629 < r < 0.630, and dilation sensitivity ‖S_s v - v‖ ≤ 1.11 |s - 1| / √0.975.
  v_density : IsDensity v
  v_l2 : HasFiniteL2 v
  v_l2Sq : l2Sq v = 1
  v_symmDecr : IsSymmDecr v
  v_cont : Continuous v
  v_supp : ∀ x, r < |x| → v x = 0
  r_gt : (629 / 1000 : ℝ) < r
  r_lt : r < (630 / 1000 : ℝ)
  v_dilate_lip : ∀ s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ),
    l2Norm (fun x => dilate s v x - v x) ≤ (111 / 100) * |s - 1| / Real.sqrt (975 / 1000)
  -- Part (b): 0.72388 < J(v) < 0.72389 (and Theorem 2: J(v) = 0.7238875480... > 0.7238875)
  Jv_gt : (72388 / 100000 : ℝ) < J v
  Jv_precise_gt : (7238875 / 10000000 : ℝ) < J v
  Jv_lt : J v < (72389 / 100000 : ℝ)
  -- Part (c): sup_{|x| ≤ r} |T_v(x) - (1/2) J(v) (1 + v(x))| ≤ ε = 1.15 × 10⁻⁴⁷
  Tv_resid : ∀ x, |x| ≤ r → |tripleConv v x - (1 / 2) * J v * (1 + v x)| ≤ eps_cert
  -- Part (d): trace remainder < 0.01
  trace_rem :
    let A := conv v v
    let Bv := ∫ x, max (L - |x|) 0 * A x
    let Cv := ∫ x in I, tripleConv v x
    L / 2 + 1 / 4 - Bv / L - (J v - 2 * Cv / L + Bv / L ^ 2) / (1 - 1 / L) < 1 / 100
  -- Part (e): Fourier cap constants, ‖W - v‖ < 0.004, and cos(2π * 0.73 / Λ) < -0.60
  B_pos : 0 < B_cert
  Q_pos : 0 < Q_cert
  cap_const : Real.cos z_cert + (1 / 2) * (Λ_cert * B_cert + Q_cert / B_cert) < 703358 / 1000000
  half_LB_gt : (519903 / 1000000 : ℝ) < Λ_cert * B_cert / 2
  half_LB_lt : Λ_cert * B_cert / 2 < (519904 / 1000000 : ℝ)
  W_v_dist : l2Norm (fun x => W_cert x - v x) < 4 / 1000
  cos_073_lt : Real.cos (2 * Real.pi * (73 / 100) / Λ_cert) < -(60 / 100)
  -- Part (f): polynomial sign conditions on e ∈ [0, 1/40]
  Se_gt_Xe_sq : ∀ e ∈ Icc (0 : ℝ) (1 / 40), X_e e ^ 2 < S_e e
  Re_gt_Ye_sq : ∀ e ∈ Icc (0 : ℝ) (1 / 40), Y_e e ^ 2 < R_e e
  He_lt : ∀ e ∈ Icc (0 : ℝ) (1 / 40), H_e e < (Λ_cert * M_e e - 1) / 2 + 86 / 100000
  supp_f_lt : ∀ e ∈ Icc (0 : ℝ) (1 / 40),
    (1 / M_e e - omega_e e / (1 + e)) / (1 - omega_e e) < Λ_cert
  supp_g_lt : ∀ e ∈ Icc (0 : ℝ) (1 / 40),
    (1 / M_e e - (1 - omega_e e) / (1 - e)) / omega_e e < Λ_cert
  -- Part (g): dilation test bounds
  D_l2Sq_lt : l2Sq D_poly < 591 / 1000
  mv_deriv_ge : ∀ s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ),
    (589 / 1000 : ℝ) + (3 / 10) * (1 / s - 1) ≤ deriv (m_q v) s
  D_conv_v_proj : ∀ s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ),
    Real.sqrt (∫ x in I, (conv (D_s s) v x - lambda_s s * v x - mu_s s) ^ 2) ≤ 26 / 1000
  D_deriv_bound : ∀ s ∈ Icc (975 / 1000 : ℝ) (1025 / 1000 : ℝ), ∀ y, |y| ≤ 3 / 2 →
    |y * D_poly_deriv (y / s)| / s ^ 2 < 2400

/-- Immediate consequence of Lemma 7(b) / Theorem 2: `1 / (2 J(v)²) < 0.954175`. -/
lemma trial_phi_lt (cert : TrialCertificate) :
    Phi cert.v cert.v < 954175 / 1000000 := by
  rw [Phi_self, cert.v_l2Sq, div_one]
  have hJ : (7238875 / 10000000 : ℝ) < J cert.v := cert.Jv_precise_gt
  have hJpos : 0 < J cert.v := by linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
