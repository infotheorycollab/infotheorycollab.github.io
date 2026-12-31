module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Certified C¹ Hankel Dual (Lemma 1) and 2D Hexagonal Cohn--Elkies Ceiling (Proposition 1)

Formalizes Lemma 1 (exact rational constants + certified 148-box interface) and Proposition 1
(continuous two-dimensional hexagonal Cohn--Elkies ceiling `4 H(0)/h(0) ≤ 2√3/π`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds

/-- Pell convergent support radius `ρ₀ = 70/99` (`2 ρ₀ = 140/99 < √2`). -/
def rho0 : ℝ := 70 / 99
def a2Param : ℝ := 25
def a3Param : ℝ := -18
def b2Param : ℝ := 46 / 5

/-- Headline rational constant `C_* = 793,830,625,000 / 727,459,005,537 > 1.0912376`. -/
def Cstar : ℝ := 793830625000 / 727459005537

/-- Compactly supported `C¹` radial profiles `α(r)` and `β(r)` (`eq:alpha_beta_def`). -/
def alphaProfile (r : ℝ) : ℝ :=
  let s := max 0 (1 - (r / rho0) ^ 2)
  s ^ 2 * (a2Param + a3Param * s)

def betaProfile (r : ℝ) : ℝ :=
  b2Param * (max 0 (1 - r ^ 2)) ^ 2

lemma two_rho0_sq_lt_two : (2 * rho0) ^ 2 < 2 := by
  unfold rho0; norm_num

lemma betaProfile_nonneg (r : ℝ) : 0 ≤ betaProfile r := by
  unfold betaProfile b2Param; positivity

/-- Closed-form zero-frequency values `G₀(0)`, `H(0)`, `h(0)` from Sonine's integral
and Hankel Parseval (`lem:cert_dual`, Item 1). -/
def G0_zero_val : ℝ := rho0 ^ 2 * (a2Param / 3 + a3Param / 4)
def H0_val : ℝ := G0_zero_val ^ 2
def h0_val : ℝ :=
  rho0 ^ 2 * (a2Param ^ 2 / 5 + a2Param * a3Param / 3 + a3Param ^ 2 / 7) + b2Param ^ 2 / 30

/-- **Lemma 1, Item 1 (Exact Rational Constants):**
`H(0) = (56350/29403)^2`, `h(0) = 16493986/1225125`, `4 H(0)/h(0) = C_* > 1.0912376`,
and `2 C_* = 1587661250000/727459005537 > 2.1824752`. -/
theorem lem_cert_dual_item1 :
    G0_zero_val = 56350 / 29403 ∧
    H0_val = (56350 / 29403 : ℝ) ^ 2 ∧
    h0_val = 16493986 / 1225125 ∧
    4 * H0_val / h0_val = Cstar ∧
    (1.0912376 : ℝ) < Cstar ∧
    2 * Cstar = 1587661250000 / 727459005537 ∧
    (2.1824752 : ℝ) < 2 * Cstar := by
  unfold H0_val h0_val Cstar
  unfold G0_zero_val rho0 a2Param a3Param b2Param
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Interface packaging Lemma 1 Items 1–4 for the continuous Hankel pair `(H, h)`.
Item 1 is proved analytically in `lem_cert_dual_item1`; Items 2–4 (Cert 1, Cert 2, Cert 3)
are explicitly certified by exact rational interval arithmetic in 148 boxes in
`code/verify_certificates.py`. -/
structure CertDualBoxes (H h : ℝ → ℝ) : Prop where
  H_zero : H 0 = H0_val
  h_zero : h 0 = h0_val
  H_nonneg : ∀ v, 0 ≤ H v
  cert1_neg : ∀ u, 1 ≤ u → u ≤ 1.45 → h u / h 0 ≤ -(3.8e-4 : ℝ)
  cert2_mono : ∀ v₁ v₂, 0 ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ 2.3 → H v₂ ≤ H v₁
  cert2_margin : (37 / 100 : ℝ) < H 2 / H 0
  cert3_inner : ∀ u, 0 ≤ u → u ≤ 1 → h u / h 0 ≤ H (2 * u) / H 0

/-! ### Proposition 1: Continuous Two-Dimensional Hexagonal Cohn--Elkies Ceiling -/

/-- Squared Euclidean norm of a lattice vector `(m, k)` in the unit-minimal-norm
hexagonal lattice `A₂ = {m (1, 0) + k (1/2, √3/2) : m, k ∈ ℤ}`. -/
def hexA2NormSq (m k : ℤ) : ℝ :=
  ((m : ℝ) + (k : ℝ) / 2) ^ 2 + ((k : ℝ) * Real.sqrt 3 / 2) ^ 2

lemma hexA2NormSq_eq (m k : ℤ) :
    hexA2NormSq m k = (m : ℝ) ^ 2 + (m : ℝ) * (k : ℝ) + (k : ℝ) ^ 2 := by
  unfold hexA2NormSq
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hsq]
  ring

/-- Every nonzero vector in the hexagonal lattice `A₂` has Euclidean norm at least `1`. -/
lemma hexA2_min_norm {m k : ℤ} (h : (m, k) ≠ (0, 0)) :
    1 ≤ Real.sqrt (hexA2NormSq m k) := by
  rw [hexA2NormSq_eq]
  have hint : (1 : ℤ) ≤ m ^ 2 + m * k + k ^ 2 := by
    have h2 : 0 ≤ (2 * m + k) ^ 2 + 3 * k ^ 2 := by positivity
    have hid : 4 * (m ^ 2 + m * k + k ^ 2) = (2 * m + k) ^ 2 + 3 * k ^ 2 := by ring
    by_contra hlt
    push Not at hlt
    have hle0 : m ^ 2 + m * k + k ^ 2 ≤ 0 := by omega
    have hsum0 : (2 * m + k) ^ 2 + 3 * k ^ 2 = 0 := by linarith
    have hk0 : k = 0 := by nlinarith
    have hm0 : m = 0 := by subst hk0; nlinarith
    exact h (Prod.ext hm0 hk0)
  have hreal : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (k : ℝ) + (k : ℝ) ^ 2 := by
    exact_mod_cast hint
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((m : ℝ) ^ 2 + (m : ℝ) * (k : ℝ) + (k : ℝ) ^ 2) := Real.sqrt_le_sqrt hreal

/-- **Proposition 1 (Continuous Two-Dimensional Cohn--Elkies Ceiling):**
Let `(H, h)` be a continuous radial Hankel pair with `H(v) ≥ 0`, `h(0) > 0`, and `h(u) ≤ 0`
for all `u ≥ 1`. Assuming `g(x) := h(|x|)` and `ĝ(ξ) = π H(π |ξ|)` satisfy Poisson
summation on the unit-minimal-norm hexagonal lattice `A₂ ⊂ ℝ²` (`vol(ℝ²/A₂) = √3/2`),
we have `4 H(0) / h(0) ≤ 2 √3 / π`. -/
theorem prop_ce_ceiling (H h : ℝ → ℝ)
    (hH_nonneg : ∀ v, 0 ≤ H v)
    (hh0_pos : 0 < h 0)
    (hh_nonpos : ∀ u, 1 ≤ u → h u ≤ 0)
    (dualNorm : ℤ × ℤ → ℝ)
    (hdual0 : dualNorm (0, 0) = 0)
    (hsummable_g : Summable fun p : ℤ × ℤ => h (Real.sqrt (hexA2NormSq p.1 p.2)))
    (hsummable_ghat : Summable fun q : ℤ × ℤ => Real.pi * H (Real.pi * dualNorm q))
    (hpoisson : (∑' p : ℤ × ℤ, h (Real.sqrt (hexA2NormSq p.1 p.2))) =
      (2 / Real.sqrt 3) * (∑' q : ℤ × ℤ, Real.pi * H (Real.pi * dualNorm q))) :
    4 * H 0 / h 0 ≤ 2 * Real.sqrt 3 / Real.pi := by
  -- Upper bound the primal lattice sum by `h(0)` since `h(|x|) ≤ 0` for all `x ≠ 0`.
  have hprimal : (∑' p : ℤ × ℤ, h (Real.sqrt (hexA2NormSq p.1 p.2))) ≤ h 0 := by
    have hpt : ∀ p : ℤ × ℤ,
        h (Real.sqrt (hexA2NormSq p.1 p.2)) ≤ if p = (0, 0) then h 0 else 0 := by
      intro p
      by_cases hp : p = (0, 0)
      · subst hp
        simp [hexA2NormSq]
      · rw [ite_eq_right hp]
        exact hh_nonpos _ (hexA2_min_norm hp)
    have hsum_ite : Summable fun p : ℤ × ℤ => if p = (0, 0) then h 0 else 0 :=
      summable_of_ne_finset_zero (s := {(0, 0)}) (fun p hp => by
        simp only [Finset.mem_singleton] at hp; simp [hp])
    have hle := hsummable_g.tsum_le_tsum hpt hsum_ite
    have hval : (∑' p : ℤ × ℤ, if p = (0, 0) then h 0 else 0) = h 0 :=
      tsum_ite_eq ((0, 0) : ℤ × ℤ) (fun _ => h 0)
    linarith
  -- Lower bound the dual lattice sum by `π H(0)` since `π H(π |ξ|) ≥ 0`.
  have hdual : Real.pi * H 0 ≤ ∑' q : ℤ × ℤ, Real.pi * H (Real.pi * dualNorm q) := by
    have hpt : ∀ q : ℤ × ℤ,
        (if q = (0, 0) then Real.pi * H 0 else 0) ≤ Real.pi * H (Real.pi * dualNorm q) := by
      intro q
      by_cases hq : q = (0, 0)
      · subst hq
        simp [hdual0]
      · rw [ite_eq_right hq]
        exact mul_nonneg Real.pi_pos.le (hH_nonneg _)
    have hsum_ite : Summable fun q : ℤ × ℤ => if q = (0, 0) then Real.pi * H 0 else 0 :=
      summable_of_ne_finset_zero (s := {(0, 0)}) (fun q hq => by
        simp only [Finset.mem_singleton] at hq; simp [hq])
    have hle := hsum_ite.tsum_le_tsum hpt hsummable_ghat
    have hval : (∑' q : ℤ × ℤ, if q = (0, 0) then Real.pi * H 0 else 0) = Real.pi * H 0 :=
      tsum_ite_eq ((0, 0) : ℤ × ℤ) (fun _ => Real.pi * H 0)
    linarith
  -- Combine via Poisson summation: `(2 π / √3) H(0) ≤ h(0)`.
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcomb : (2 / Real.sqrt 3) * (Real.pi * H 0) ≤ h 0 := by
    calc (2 / Real.sqrt 3) * (Real.pi * H 0)
        ≤ (2 / Real.sqrt 3) * (∑' q : ℤ × ℤ, Real.pi * H (Real.pi * dualNorm q)) :=
          mul_le_mul_of_nonneg_left hdual (by positivity)
      _ = ∑' p : ℤ × ℤ, h (Real.sqrt (hexA2NormSq p.1 p.2)) := hpoisson.symm
      _ ≤ h 0 := hprimal
  rw [div_le_div_iff₀ hh0_pos hpi_pos]
  have hmul := mul_le_mul_of_nonneg_left hcomb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsqrt3_pos.le)
  have hsimp : 2 * Real.sqrt 3 * (2 / Real.sqrt 3 * (Real.pi * H 0)) = 4 * H 0 * Real.pi := by
    field_simp
    ring
  linarith

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
