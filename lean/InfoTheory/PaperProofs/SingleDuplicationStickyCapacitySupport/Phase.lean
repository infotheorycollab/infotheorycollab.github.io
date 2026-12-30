import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Sign

/-!
# Consequences: duality identity, explicit exact and loose regimes, crossing function

* `duality_id`: `I(P) + D(PW ‖ Q) = U μ_P` for every input law.
* `cap_eq_U_iff`: `c(p) = U` iff the dual output `Q` is an output law.
* `root_ge_half`: the normalizing root satisfies `ρ ≥ 1/2`.
* `exact_regime`: `c(p) = U` with a full-support optimizer for `p ≤ 1/(5+4√2)`.
* `loose_regime`: `c(p) < U` for `p ≥ 3 - 2√2`.
* `crossing_iff`: for `0 ≤ x < 1`, `x ≤ ρ ↔ Z(x) ≤ 1`.
-/

open scoped BigOperators ENNReal
open Finset

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open InfoTheory.Problems.BinaryDuplicationChannel
open InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity (D)

variable {p : ℝ}

lemma Qd_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (s : ℕ) : 0 ≤ Qd p ρ s := by unfold Qd; positivity

/-- **Duality identity**: `I(P) + D(PW ‖ Q) = U μ_P`. -/
theorem duality_id (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hQ : HasSum (Qd p ρ) 1)
    (P : PosIntDist) :
    info p P + D (out p P) (Qd p ρ) = ENNReal.ofReal (Uf p ρ * meanRunLen P) := by
  rw [← golden h0 h1 P (Qd_nonneg hρ0), avgD_Qd h0 h1 hρ0 hQ]

/-- `c(p) = U` iff the dual output law is the output of some input law. -/
theorem cap_eq_U_iff (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : HasSum (Qd p ρ) 1) : cap 0 p = Uf p ρ ↔ ∃ P : PosIntDist, out p P = Qd p ρ := by
  obtain ⟨hiff, hopt⟩ := exact_iff h0 h1 hρ0 hρ1 hQ
  constructor
  · intro h
    obtain ⟨P, -, -, hP⟩ := hopt (hiff.1 h)
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    exact hiff.2 fun r => by rw [← pmf_eq_Binv h1 hP]; exact P.nonneg r

/-- The normalizing root is at least `1/2` (since `e^{-h_s} ≤ 1`). -/
theorem root_ge_half (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : HasSum (Qd p ρ) 1) : 1 / 2 ≤ ρ := by
  by_contra h
  push_neg at h
  have hg : HasSum (fun s : ℕ => ρ ^ (s + 1)) (ρ * (1 - ρ)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left ρ
    exact this.congr_fun fun s => by ring
  have hpt : ∀ s, Qd p ρ s ≤ ρ ^ (s + 1) := fun s => by
    unfold Qd
    have := ebL_le h0 h1 (s + 1)
    have := pow_nonneg hρ0.le (s + 1)
    nlinarith
  have hle := hasSum_le hpt hQ hg
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)] at hle
  linarith

/-- **Explicit exact regime.**  For `0 < p ≤ 1/(5+4√2)`, `c(p) = U` and the unique optimal input
law has full support with output `Q`. -/
theorem exact_regime (h0 : 0 < p) (hp : p ≤ 1 / (5 + 4 * Real.sqrt 2)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hQ : HasSum (Qd p ρ) 1) :
    cap 0 p = Uf p ρ ∧ ∃ P : PosIntDist, IsOpt 0 p P ∧ (∀ r, 0 < P.pmf r) ∧
      out p P = Qd p ρ ∧ ∀ P', IsOpt 0 p P' → P' = P := by
  have hs0 := Real.sqrt_nonneg 2
  have h1 : p < 1 := by
    have : 1 / (5 + 4 * Real.sqrt 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hcrit : 2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ := by
    refine le_trans ?_ (root_ge_half h0 h1 hρ0 hρ1 hQ)
    rw [div_le_iff₀ (by linarith)]
    rw [le_div_iff₀ (by positivity)] at hp
    linarith
  exact (phase_transition h0 h1 hρ0 hρ1 hQ).1 hcrit

/-- **Explicit loose regime.**  For `3 - 2√2 ≤ p < 1`, `c(p) < U`. -/
theorem loose_regime (h1 : p < 1) (hp : 3 - 2 * Real.sqrt 2 ≤ p) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hQ : HasSum (Qd p ρ) 1) : cap 0 p < Uf p ρ := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have h0 : 0 < p := by linarith
  refine (phase_transition h0 h1 hρ0 hρ1 hQ).2 (lt_of_lt_of_le hρ1 ?_)
  rw [le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_right hp (show 0 ≤ 3 + 2 * Real.sqrt 2 by positivity)
  nlinarith

/-- **Crossing criterion**: for `0 ≤ x < 1`, `x ≤ ρ` iff `Z(x) = Σ e^{-h_s} x^s ≤ 1`. -/
theorem crossing_iff (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : HasSum (Qd p ρ) 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : x ≤ ρ ↔ Zf p x ≤ 1 := by
  have hZ := (Qd_hasSum_iff h0 h1 hρ0.le hρ1).1 hQ
  constructor
  · intro h
    rcases h.eq_or_lt with rfl | h
    · exact hZ.le
    · exact (Zf_strictMono h0 h1 hx0 h hρ1).le.trans hZ.le
  · intro h
    by_contra hc
    push_neg at hc
    have := Zf_strictMono h0 h1 hρ0.le hc hx1
    linarith

/-- The branch-cut term `C_m(b) = (1-t) S_m(t) / 4^m`, `t = 2b/(1+2b)`. -/
noncomputable def Cn (b : ℝ) (m : ℕ) : ℝ := (1 - tc b) * Ssum (tc b) m / 4 ^ m

/-- Bounds on the branch-cut term: `0 ≤ C_m ≤ Cat_m/4^m` and
`C_{m+1} ≥ t(1-t) Cat_m / 4^{m+1}`. -/
theorem Cn_bounds {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    0 ≤ Cn b m ∧ Cn b m ≤ catalan m / 4 ^ m ∧
      (1 - tc b) * tc b * catalan m / 4 ^ (m + 1) ≤ Cn b (m + 1) := by
  have ht0 := tc_nonneg hb
  have ht1 := tc_le hb
  have hS0 : ∀ k, 0 ≤ Ssum (tc b) k := fun k => by
    unfold Ssum
    exact sum_nonneg fun d _ => mul_nonneg (pow_nonneg ht0 d) (coeff_uS_pow_nonneg d _)
  refine ⟨div_nonneg (mul_nonneg (by linarith) (hS0 m)) (by positivity), ?_, ?_⟩
  · unfold Cn
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := Ssum_le ht0 ht1 m
    nlinarith [hS0 m]
  · unfold Cn
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Ssum_ge ht0 m) (by linarith)

/-- **Exact inverse coefficient decomposition**: `A^n β_n(y) = J D^n + (-1)^{n+1} C_n(b)`. -/
theorem beta_Cn (h0 : 0 < p) (h1 : p < 1) (y : ℝ) (r : ℕ) :
    Ac p ^ (r + 1) * beta p y r =
      Jc (bb p y) * Dc (bb p y) ^ (r + 1) + (-1) ^ (r + 2) * Cn (bb p y) (r + 1) := by
  rw [beta_scaled h0 h1, Cn, div_pow, pow_succ (-1 : ℝ) (r + 1)]
  field_simp
  ring

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
