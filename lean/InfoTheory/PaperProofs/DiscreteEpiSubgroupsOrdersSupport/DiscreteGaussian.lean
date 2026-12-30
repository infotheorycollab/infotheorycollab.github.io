import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.ConvEntropy
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Theorem 7: Exact Discrete Gaussian Identities at Order `n = 1`

Formalizes Theorem 7 (`thm:dg-n1`) of `discrete-epi-subgroups-orders`:
- Part (a): Centered discrete Gaussian `G_σ(k) ∝ exp(-k² / (2σ²))` satisfies
  `H(X₁ + X₂) - H(X₁) = (1/2) h₂(w_σ) < (1/2) ln 2` with `w_σ = θ₃(q)² / (θ₃(q)² + θ₂(q)²) > 1/2`,
  asymptotics `w_σ - 1/2 = 2 e^{-π²σ²}(1 + O(e^{-2π²σ²}))`,
  `½ ln 2 - δ₁(G_σ) = 4 e^{-2π²σ²}(1 + O(e^{-2π²σ²}))`,
  `H(G_σ) - ½ ln(2πeσ²) → 0` as `σ → ∞`, and hence for every `M > 0` there exists
  a finite-entropy integer law with `H(X₁) ≥ M` and `δ₁ < ½ ln 2`.
- Part (b): Half-shifted discrete Gaussian `G_σ^half(k) ∝ exp(-(k - 1/2)² / (2σ²))`
  satisfies `H(X₁ + X₂) - H(X₁) = ½ ln 2` identically for every `σ > 0`.
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open scoped BigOperators Topology
open Filter Asymptotics GroupPMF

section ThetaDefs

/-- Jacobi theta-3 sum `θ₃(q) = ∑_{j ∈ ℤ} q^{j²}` parameterized via `σ > 0` (`q = e^{-1/σ²}`). -/
noncomputable def theta3 (σ : ℝ) : ℝ :=
  ∑' j : ℤ, Real.exp (-(j : ℝ) ^ 2 / σ ^ 2)

/-- Jacobi theta-2 sum `θ₂(q) = ∑_{j ∈ ℤ} q^{(j + 1/2)²}` parameterized via `σ > 0`. -/
noncomputable def theta2 (σ : ℝ) : ℝ :=
  ∑' j : ℤ, Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2)

/-- Parity weight `w_σ = θ₃(q)² / (θ₃(q)² + θ₂(q)²)`. -/
noncomputable def dgWeight (σ : ℝ) : ℝ :=
  theta3 σ ^ 2 / (theta3 σ ^ 2 + theta2 σ ^ 2)

lemma summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℤ => Real.exp (-c * (j : ℝ) ^ 2)) := by
  have h1 : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    refine hgeom.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) h1
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n ≤ n * n := Nat.le_mul_self n
      have hcast : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

lemma summable_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℤ => (j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ 2)) := by
  have hhalf : Summable (fun j : ℤ => Real.exp (-(c / 2) * (j : ℝ) ^ 2)) :=
    summable_exp_neg_mul_sq (by linarith)
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (fun j => ?_) (hhalf.mul_left (2 / c))
  have h1 : (c / 2) * (j : ℝ) ^ 2 ≤ Real.exp ((c / 2) * (j : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * (j : ℝ) ^ 2)]
  have h2 : (c / 2) * (j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ 2) ≤
      Real.exp (-(c / 2) * (j : ℝ) ^ 2) := by
    calc (c / 2) * (j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ 2)
        ≤ Real.exp ((c / 2) * (j : ℝ) ^ 2) * Real.exp (-c * (j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * (j : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / c)
  have hEq : (2 / c) * ((c / 2) * (j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ 2)) =
      (j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ 2) := by field_simp [hc.ne']
  linarith

lemma summable_theta3 {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun j : ℤ => Real.exp (-(j : ℝ) ^ 2 / σ ^ 2)) := by
  have h := summable_exp_neg_mul_sq (c := 1 / σ ^ 2) (by positivity)
  refine h.congr fun j => ?_
  congr 1; ring

lemma summable_theta2 {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun j : ℤ => Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2)) := by
  have h := summable_exp_neg_mul_sq (c := 1 / (2 * σ ^ 2)) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_)
    (h.mul_left (Real.exp (1 / (4 * σ ^ 2))))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ ((j : ℝ) + 1) ^ 2 / (2 * σ ^ 2) := by positivity
  have hident : -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 + ((j : ℝ) + 1) ^ 2 / (2 * σ ^ 2) =
      1 / (4 * σ ^ 2) + -(1 / (2 * σ ^ 2)) * (j : ℝ) ^ 2 := by
    field_simp [hσ.ne']
    ring
  linarith

lemma theta3_pos {σ : ℝ} (hσ : 0 < σ) : 0 < theta3 σ := by
  unfold theta3
  have h := (summable_theta3 hσ).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  simp only [Int.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero] at h
  linarith

lemma theta2_pos {σ : ℝ} (hσ : 0 < σ) : 0 < theta2 σ := by
  unfold theta2
  have h := (summable_theta2 hσ).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  exact lt_of_lt_of_le (Real.exp_pos _) h

private lemma tsum_equiv_sum {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (h : Summable f) :
    ∑' c, f c = (∑' a, f (e (Sum.inl a))) + ∑' b, f (e (Sum.inr b)) := by
  rw [← e.tsum_eq]
  have hs := (e.summable_iff).mpr h
  exact ((hs.comp_injective Sum.inl_injective).hasSum.sum
    (hs.comp_injective Sum.inr_injective).hasSum).tsum_eq

/-- Partitioning `ℤ` into even (`2j`) and odd (`2j+1`) integers. -/
private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl j => 2 * j
    | Sum.inr j => 2 * j + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv
    | Sum.inl j => by simp
    | Sum.inr j => by
      have hmod : (2 * j + 1) % 2 = 1 := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      simp [hmod, hdiv]
  right_inv n := by
    dsimp only
    split_ifs with h <;> dsimp only <;> omega

/-- Poisson summation for `θ₃(q)`: `θ₃(q) = σ √π ∑_{k ∈ ℤ} exp(-π² σ² k²)`. -/
theorem theta3_poisson {σ : ℝ} (hσ : 0 < σ) :
    theta3 σ = σ * Real.sqrt Real.pi * ∑' k : ℤ, Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2) := by
  unfold theta3
  have ha : 0 < 1 / (Real.pi * σ ^ 2) := by positivity
  have hP := Real.tsum_exp_neg_mul_int_sq ha
  have hL : (∑' j : ℤ, Real.exp (-(j : ℝ) ^ 2 / σ ^ 2)) =
      ∑' j : ℤ, Real.exp (-Real.pi * (1 / (Real.pi * σ ^ 2)) * (j : ℝ) ^ 2) := by
    refine tsum_congr fun j => ?_
    congr 1
    field_simp [Real.pi_ne_zero, hσ.ne']
  have hR : (∑' k : ℤ, Real.exp (-Real.pi / (1 / (Real.pi * σ ^ 2)) * (k : ℝ) ^ 2)) =
      ∑' k : ℤ, Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2) := by
    refine tsum_congr fun k => ?_
    congr 1
    field_simp [Real.pi_ne_zero, hσ.ne']
  rw [hL, hP, hR]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le, mul_comm]

/-- Poisson summation for `θ₂(q)`: `θ₂(q) = σ √π ∑_{k ∈ ℤ} (-1)^k exp(-π² σ² k²)`. -/
theorem theta2_poisson {σ : ℝ} (hσ : 0 < σ) :
    theta2 σ = σ * Real.sqrt Real.pi *
      ∑' k : ℤ, (if k % 2 = 0 then (1 : ℝ) else -1) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2) := by
  -- First show `theta3 (2 * σ) = theta3 σ + theta2 σ` by splitting `ℤ` into even & odd
  have hsplit : theta3 (2 * σ) = theta3 σ + theta2 σ := by
    unfold theta3 theta2
    have h2σ : 0 < 2 * σ := by linarith
    have hs := summable_theta3 h2σ
    rw [tsum_equiv_sum intEvenOddEquiv hs]
    refine congrArg₂ (· + ·) (tsum_congr fun j => ?_) (tsum_congr fun j => ?_)
    · simp only [intEvenOddEquiv, Equiv.coe_fn_mk]
      have h1 : -(((2 * j : ℤ) : ℝ) ^ 2) / (2 * σ) ^ 2 = -(j : ℝ) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']
      rw [h1]
    · simp only [intEvenOddEquiv, Equiv.coe_fn_mk]
      have h1 : -(((2 * j + 1 : ℤ) : ℝ) ^ 2) / (2 * σ) ^ 2 = -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']
      rw [h1]
  -- Now apply `theta3_poisson` to `2 * σ` and `σ`
  have h1 := theta3_poisson (by linarith : 0 < 2 * σ)
  have h2 := theta3_poisson hσ
  have hs2 : Summable (fun k : ℤ => Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq (c := Real.pi ^ 2 * σ ^ 2) (by positivity)).congr fun k => by
      congr 1; ring
  have heven_sum : ∑' k : ℤ, Real.exp (-Real.pi ^ 2 * (2 * σ) ^ 2 * (k : ℝ) ^ 2) =
      ∑' k : ℤ, (if k % 2 = 0 then (1 : ℝ) else 0) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2) := by
    have hs : Summable (fun k : ℤ => (if k % 2 = 0 then (1 : ℝ) else 0) *
        Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [simp; simpa using (Real.exp_pos _).le]) hs2
    rw [tsum_equiv_sum intEvenOddEquiv hs]
    have hodd_zero : (∑' j : ℤ, (if intEvenOddEquiv (Sum.inr j) % 2 = 0 then (1 : ℝ) else 0) *
        Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((intEvenOddEquiv (Sum.inr j) : ℤ) : ℝ) ^ 2)) = 0 := by
      have hall : ∀ j : ℤ, (if intEvenOddEquiv (Sum.inr j) % 2 = 0 then (1 : ℝ) else 0) *
          Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((intEvenOddEquiv (Sum.inr j) : ℤ) : ℝ) ^ 2) = 0 := by
        intro j
        have hne : intEvenOddEquiv (Sum.inr j) % 2 ≠ 0 := by
          change (2 * j + 1) % 2 ≠ 0; omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
      simp_rw [hall]; exact tsum_zero
    rw [hodd_zero, add_zero]
    refine tsum_congr fun j => ?_
    have hmod : intEvenOddEquiv (Sum.inl j) % 2 = 0 := by
      change (2 * j) % 2 = 0; omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hmod h), one_mul]
    change Real.exp (-Real.pi ^ 2 * (2 * σ) ^ 2 * (j : ℝ) ^ 2) =
      Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((2 * j : ℤ) : ℝ) ^ 2)
    push_cast; congr 1; ring
  -- Subtract `h2` from `h1`
  have hsub : theta2 σ = theta3 (2 * σ) - theta3 σ := by linarith
  rw [hsub, h1, h2, heven_sum]
  have hs1 : Summable (fun k : ℤ => (if k % 2 = 0 then (1 : ℝ) else 0) *
      Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [simp; simpa using (Real.exp_pos _).le]) hs2
  have hfactor : 2 * σ * Real.sqrt Real.pi *
        (∑' k : ℤ, (if k % 2 = 0 then (1 : ℝ) else 0) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) -
      σ * Real.sqrt Real.pi * ∑' k : ℤ, Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2) =
      σ * Real.sqrt Real.pi *
        (∑' k : ℤ, (2 * ((if k % 2 = 0 then (1 : ℝ) else 0) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) -
          Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2))) := by
    rw [(hs1.mul_left 2).tsum_sub hs2, tsum_mul_left]
    ring
  rw [hfactor]
  congr 1
  refine tsum_congr fun k => ?_
  split_ifs <;> ring

/-- `θ₂(σ) < θ₃(σ)` for every `σ > 0`, hence `w_σ > 1/2`. -/
theorem theta2_lt_theta3 {σ : ℝ} (hσ : 0 < σ) : theta2 σ < theta3 σ := by
  rw [theta3_poisson hσ, theta2_poisson hσ]
  have hpos : 0 < σ * Real.sqrt Real.pi := mul_pos hσ (Real.sqrt_pos.mpr Real.pi_pos)
  apply mul_lt_mul_of_pos_left _ hpos
  have hs1 : Summable (fun k : ℤ => Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq (c := Real.pi ^ 2 * σ ^ 2) (by positivity)).congr fun k => by
      congr 1; ring
  have hs2 : Summable (fun k : ℤ => (if k % 2 = 0 then (1 : ℝ) else -1) *
      Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded hs1 fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    split_ifs <;> simp
  have hdiff : (∑' k : ℤ, Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) -
      (∑' k : ℤ, (if k % 2 = 0 then (1 : ℝ) else -1) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) =
      ∑' k : ℤ, (if k % 2 = 0 then (0 : ℝ) else 2 * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) := by
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun k => ?_
    split_ifs <;> ring
  have hsumm_diff : Summable (fun k : ℤ => if k % 2 = 0 then (0 : ℝ) else
      2 * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) :=
    (hs1.sub hs2).congr fun k => by split_ifs <;> ring
  have hge := hsumm_diff.le_tsum (1 : ℤ) (fun k _ => by split_ifs <;> positivity)
  have h1 : (if (1 : ℤ) % 2 = 0 then (0 : ℝ) else 2 * Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((1 : ℤ) : ℝ) ^ 2)) > 0 := by
    norm_num; positivity
  linarith

theorem dgWeight_gt_half {σ : ℝ} (hσ : 0 < σ) : 1 / 2 < dgWeight σ := by
  unfold dgWeight
  have h3 := theta3_pos hσ
  have h2 := theta2_pos hσ
  have hlt := theta2_lt_theta3 hσ
  have hsq : theta2 σ ^ 2 < theta3 σ ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem dgWeight_lt_one {σ : ℝ} (hσ : 0 < σ) : dgWeight σ < 1 := by
  unfold dgWeight
  have h3 := theta3_pos hσ
  have h2 := theta2_pos hσ
  rw [div_lt_one (by positivity)]
  nlinarith

/-- Strict maximum of binary entropy: `h₂(w) < ln 2` for `w ∈ (0, 1) \ {1/2}`. -/
lemma binEnt_lt_log_two {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hne : w ≠ 1 / 2) :
    binEnt w < Real.log 2 := by
  unfold binEnt entTerm
  have h1 : ¬ w ≤ 0 := not_le.mpr hw0
  have h2 : ¬ 1 - w ≤ 0 := not_le.mpr (by linarith)
  rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
      ite_eq_right_iff.mpr (fun h => absurd h h2)]
  -- Use `log(1 / (2w)) < 1/(2w) - 1` (strict since `1/(2w) ≠ 1`) and similarly for `1 - w`
  have hne1 : 1 / (2 * w) ≠ 1 := by
    intro heq
    have : 2 * w = 1 := by
      have h2w : 2 * w ≠ 0 := by linarith
      rw [div_eq_one_iff_eq h2w] at heq
      exact heq.symm
    exact hne (by linarith)
  have hlog1 : Real.log (1 / (2 * w)) < 1 / (2 * w) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) hne1
  have hlog2 : Real.log (1 / (2 * (1 - w))) ≤ 1 / (2 * (1 - w)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul two_ne_zero hw0.ne'] at hlog1
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul two_ne_zero (by linarith : 1 - w ≠ 0)] at hlog2
  have hm1 := mul_lt_mul_of_pos_left hlog1 hw0
  have hm2 := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 1 - w)
  have hEq1 : w * (1 / (2 * w) - 1) = 1 / 2 - w := by field_simp [hw0.ne']
  have hEq2 : (1 - w) * (1 / (2 * (1 - w)) - 1) = 1 / 2 - (1 - w) := by
    field_simp [show 1 - w ≠ 0 by linarith]
  linarith

end ThetaDefs

section DiscreteGaussianPMFs

/-- Centered discrete Gaussian PMF `G_σ(k) ∝ exp(-k² / (2σ²))` on `ℤ`. -/
noncomputable def centeredDG (σ : ℝ) (hσ : 0 < σ) : GroupPMF ℤ :=
  let Z := ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))
  have hs : Summable (fun k : ℤ => Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) := by
    have h := summable_exp_neg_mul_sq (c := 1 / (2 * σ ^ 2)) (by positivity)
    exact h.congr fun k => by congr 1; ring
  have hZpos : 0 < Z := by
    have h := hs.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
    simp only [Int.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero] at h
    linarith
  { pmf := fun k => Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z
    nonneg := fun k => div_nonneg (Real.exp_pos _).le hZpos.le
    summable := hs.div_const Z
    tsum_one := by rw [tsum_div_const, div_self hZpos.ne'] }

/-- Half-shifted discrete Gaussian PMF `G_σ^half(k) ∝ exp(-(k - 1/2)² / (2σ²))` on `ℤ`. -/
noncomputable def halfShiftedDG (σ : ℝ) (hσ : 0 < σ) : GroupPMF ℤ :=
  let Z := ∑' k : ℤ, Real.exp (-((k : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2))
  have hs : Summable (fun k : ℤ => Real.exp (-((k : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2))) := by
    have h := summable_theta2 (σ := Real.sqrt 2 * σ) (by positivity)
    let e : ℤ ≃ ℤ := Equiv.subRight 1
    have h' : Summable (fun k : ℤ => Real.exp (-((e k : ℝ) + 1 / 2) ^ 2 / (Real.sqrt 2 * σ) ^ 2)) :=
      (e.summable_iff).mpr h
    refine h'.congr fun k => ?_
    simp only [e, Equiv.subRight_apply, Int.cast_sub, Int.cast_one]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hZpos : 0 < Z := by
    have h := hs.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
    exact lt_of_lt_of_le (Real.exp_pos _) h
  { pmf := fun k => Real.exp (-((k : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2)) / Z
    nonneg := fun k => div_nonneg (Real.exp_pos _).le hZpos.le
    summable := hs.div_const Z
    tsum_one := by rw [tsum_div_const, div_self hZpos.ne'] }

/-- Conditional even-parity distribution `p_even(j) = exp(-j² / σ²) / θ₃(σ)`. -/
noncomputable def pEven (σ : ℝ) (hσ : 0 < σ) : GroupPMF ℤ where
  pmf j := Real.exp (-(j : ℝ) ^ 2 / σ ^ 2) / theta3 σ
  nonneg j := div_nonneg (Real.exp_pos _).le (theta3_pos hσ).le
  summable := (summable_theta3 hσ).div_const _
  tsum_one := by rw [tsum_div_const]; exact div_self (theta3_pos hσ).ne'

/-- Conditional odd-parity distribution `p_odd(j) = exp(-(j + 1/2)² / σ²) / θ₂(σ)`. -/
noncomputable def pOdd (σ : ℝ) (hσ : 0 < σ) : GroupPMF ℤ where
  pmf j := Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2) / theta2 σ
  nonneg j := div_nonneg (Real.exp_pos _).le (theta2_pos hσ).le
  summable := (summable_theta2 hσ).div_const _
  tsum_one := by rw [tsum_div_const]; exact div_self (theta2_pos hσ).ne'

lemma hasFiniteEntropy_pEven {σ : ℝ} (hσ : 0 < σ) : (pEven σ hσ).HasFiniteEntropy := by
  have hpos := theta3_pos hσ
  have hs1 := summable_theta3 hσ
  have hs2 : Summable (fun j : ℤ => (j : ℝ) ^ 2 * Real.exp (-(j : ℝ) ^ 2 / σ ^ 2)) := by
    have h := summable_sq_mul_exp_neg_mul_sq (c := 1 / σ ^ 2) (by positivity)
    exact h.congr fun j => by
      rw [show -(1 / σ ^ 2) * (j : ℝ) ^ 2 = -(j : ℝ) ^ 2 / σ ^ 2 by ring]
  have hEq : (fun j : ℤ => entTerm ((pEven σ hσ).pmf j)) = fun j : ℤ =>
      (Real.log (theta3 σ) / theta3 σ) * Real.exp (-(j : ℝ) ^ 2 / σ ^ 2) +
        (1 / (σ ^ 2 * theta3 σ)) * ((j : ℝ) ^ 2 * Real.exp (-(j : ℝ) ^ 2 / σ ^ 2)) := by
    funext j
    have hp : 0 < (pEven σ hσ).pmf j := div_pos (Real.exp_pos _) hpos
    unfold entTerm
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp))]
    dsimp only [pEven]
    rw [Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    field_simp [hpos.ne', hσ.ne']
    ring
  change Summable (fun j : ℤ => entTerm ((pEven σ hσ).pmf j))
  rw [hEq]
  exact (hs1.mul_left _).add (hs2.mul_left _)

lemma hasFiniteEntropy_pOdd {σ : ℝ} (hσ : 0 < σ) : (pOdd σ hσ).HasFiniteEntropy := by
  have hpos := theta2_pos hσ
  have hs1 := summable_theta2 hσ
  have hs2 : Summable (fun j : ℤ => ((j : ℝ) + 1 / 2) ^ 2 * Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2)) := by
    -- Bound `(j + 1/2)^2 * exp(-(j+1/2)^2 / σ^2) ≤ (2 σ^2) * exp(-(j+1/2)^2 / (2 σ^2))`
    have hhalf := summable_theta2 (σ := Real.sqrt 2 * σ) (by positivity)
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (fun j => ?_) (hhalf.mul_left (2 * σ ^ 2))
    have h1 : ((j : ℝ) + 1 / 2) ^ 2 / (2 * σ ^ 2) ≤ Real.exp (((j : ℝ) + 1 / 2) ^ 2 / (2 * σ ^ 2)) := by
      linarith [Real.add_one_le_exp (((j : ℝ) + 1 / 2) ^ 2 / (2 * σ ^ 2))]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2)).le
    rw [← Real.exp_add] at h2
    have h3 : ((j : ℝ) + 1 / 2) ^ 2 / (2 * σ ^ 2) + -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 =
        -((j : ℝ) + 1 / 2) ^ 2 / (Real.sqrt 2 * σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hσ.ne']; ring
    rw [h3] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)
    have hEq : 2 * σ ^ 2 * (((j : ℝ) + 1 / 2) ^ 2 / (2 * σ ^ 2) *
        Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2)) =
        ((j : ℝ) + 1 / 2) ^ 2 * Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2) := by
      field_simp [hσ.ne']
    rw [hEq] at hmul
    exact hmul
  have hEq : (fun j : ℤ => entTerm ((pOdd σ hσ).pmf j)) = fun j : ℤ =>
      (Real.log (theta2 σ) / theta2 σ) * Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2) +
        (1 / (σ ^ 2 * theta2 σ)) * (((j : ℝ) + 1 / 2) ^ 2 * Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2)) := by
    funext j
    have hp : 0 < (pOdd σ hσ).pmf j := div_pos (Real.exp_pos _) hpos
    unfold entTerm
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp))]
    dsimp only [pOdd]
    rw [Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    field_simp [hpos.ne', hσ.ne']
    ring
  change Summable (fun j : ℤ => entTerm ((pOdd σ hσ).pmf j))
  rw [hEq]
  exact (hs1.mul_left _).add (hs2.mul_left _)

lemma hasFiniteEntropy_centeredDG {σ : ℝ} (hσ : 0 < σ) : (centeredDG σ hσ).HasFiniteEntropy := by
  have h := hasFiniteEntropy_pEven (σ := Real.sqrt 2 * σ) (by positivity)
  have hEq : centeredDG σ hσ = pEven (Real.sqrt 2 * σ) (by positivity) := by
    ext k
    dsimp only [centeredDG, pEven, theta3]
    have hsq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hsq]
  rw [hEq]
  exact h

lemma hasFiniteEntropy_halfShiftedDG {σ : ℝ} (hσ : 0 < σ) : (halfShiftedDG σ hσ).HasFiniteEntropy := by
  have h := hasFiniteEntropy_pOdd (σ := Real.sqrt 2 * σ) (by positivity)
  let e : ℤ ≃ ℤ := Equiv.subRight 1
  have hZeq : (∑' j : ℤ, Real.exp (-((j : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2))) =
      ∑' j : ℤ, Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / (2 * σ ^ 2)) := by
    rw [← e.tsum_eq (fun j : ℤ => Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / (2 * σ ^ 2)))]
    refine tsum_congr fun j => ?_
    have hj : ((e j : ℤ) : ℝ) + 1 / 2 = (j : ℝ) - 1 / 2 := by
      change ((j - 1 : ℤ) : ℝ) + 1 / 2 = (j : ℝ) - 1 / 2; push_cast; ring
    rw [hj]
  have hEq : ∀ k : ℤ, (halfShiftedDG σ hσ).pmf k = (pOdd (Real.sqrt 2 * σ) (by positivity)).pmf (e k) := by
    intro k
    change Real.exp (-((k : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2)) /
        (∑' j : ℤ, Real.exp (-((j : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2))) =
      Real.exp (-((e k : ℝ) + 1 / 2) ^ 2 / (Real.sqrt 2 * σ) ^ 2) /
        (∑' j : ℤ, Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / (Real.sqrt 2 * σ) ^ 2))
    have hsq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hsq]
    have hnum : (e k : ℝ) + 1 / 2 = (k : ℝ) - 1 / 2 := by
      change ((k - 1 : ℤ) : ℝ) + 1 / 2 = (k : ℝ) - 1 / 2; push_cast; ring
    rw [hnum, hZeq]
  change Summable (fun k : ℤ => entTerm ((halfShiftedDG σ hσ).pmf k))
  simp_rw [hEq]
  exact (e.summable_iff).mpr h

/-- Helper: entropy of a scaled PMF `w * P` (`0 < w ≤ 1`):
    `∑' x, entTerm (w * P(x)) = entTerm w + w * H(P)`. -/
private lemma tsum_entTerm_mul {α : Type*} (P : GroupPMF α) (hP : P.HasFiniteEntropy)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Summable (fun x => entTerm (w * P.pmf x)) ∧
    ∑' x, entTerm (w * P.pmf x) = entTerm w + w * P.entropy := by
  have hEq : ∀ x : α, entTerm (w * P.pmf x) = (-w * Real.log w) * P.pmf x + w * entTerm (P.pmf x) := by
    intro x
    by_cases hx : P.pmf x ≤ 0
    · have hx0 : P.pmf x = 0 := le_antisymm hx (P.nonneg x)
      simp [hx0, entTerm_zero]
    · have hxp : 0 < P.pmf x := lt_of_not_ge hx
      unfold entTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (mul_pos hw0 hxp))),
          ite_eq_right_iff.mpr (fun h => absurd h hx), Real.log_mul hw0.ne' hxp.ne']
      ring
  simp_rw [hEq]
  have hs1 : Summable (fun x => (-w * Real.log w) * P.pmf x) := P.summable.mul_left _
  have hs2 : Summable (fun x => w * entTerm (P.pmf x)) := hP.mul_left _
  refine ⟨hs1.add hs2, ?_⟩
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, P.tsum_one, mul_one]
  conv_rhs => unfold entTerm; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hw0))]
  rfl

/-- Helper: entropy of a product PMF `P ⊗ Q` equals `H(P) + H(Q)`. -/
private lemma entropy_prod {α β : Type*} (P : GroupPMF α) (Q : GroupPMF β)
    (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy) :
    (P.prod Q).HasFiniteEntropy ∧ (P.prod Q).entropy = P.entropy + Q.entropy := by
  have hEq : ∀ p : α × β, entTerm ((P.prod Q).pmf p) =
      entTerm (P.pmf p.1) * Q.pmf p.2 + P.pmf p.1 * entTerm (Q.pmf p.2) := by
    intro ⟨a, b⟩
    dsimp only [prod]
    by_cases ha : P.pmf a ≤ 0
    · have ha0 : P.pmf a = 0 := le_antisymm ha (P.nonneg a)
      simp [ha0, entTerm_zero]
    · by_cases hb : Q.pmf b ≤ 0
      · have hb0 : Q.pmf b = 0 := le_antisymm hb (Q.nonneg b)
        simp [hb0, entTerm_zero]
      · have hap : 0 < P.pmf a := lt_of_not_ge ha
        have hbp : 0 < Q.pmf b := lt_of_not_ge hb
        unfold entTerm
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (mul_pos hap hbp))),
            ite_eq_right_iff.mpr (fun h => absurd h ha),
            ite_eq_right_iff.mpr (fun h => absurd h hb), Real.log_mul hap.ne' hbp.ne']
        ring
  have hs1 : Summable (fun p : α × β => entTerm (P.pmf p.1) * Q.pmf p.2) :=
    hP.mul_of_nonneg Q.summable (fun a => entTerm_nonneg (P.nonneg a) (P.le_one a)) Q.nonneg
  have hs2 : Summable (fun p : α × β => P.pmf p.1 * entTerm (Q.pmf p.2)) :=
    P.summable.mul_of_nonneg hQ P.nonneg (fun b => entTerm_nonneg (Q.nonneg b) (Q.le_one b))
  refine ⟨(hs1.add hs2).congr (fun p => (hEq p).symm), ?_⟩
  unfold entropy
  simp_rw [hEq]
  rw [hs1.tsum_add hs2, (tsum_mul_tsum_of_summable_norm hP.norm Q.summable.norm).symm,
      (tsum_mul_tsum_of_summable_norm P.summable.norm hQ.norm).symm,
      Q.tsum_one, P.tsum_one, mul_one, one_mul]

/-- Parity bijection `ℤ × ℤ ≃ (ℤ × ℤ) ⊕ (ℤ × ℤ)` sending `(x₁, x₂)` to
    `inl (j, m)` if `x₁ + x₂ = 2j, x₁ - x₂ = 2m` and `inr (j, m)` if `x₁ + x₂ = 2j+1, x₁ - x₂ = 2m+1`. -/
private def parityBijection : ℤ × ℤ ≃ (ℤ × ℤ) ⊕ (ℤ × ℤ) where
  toFun p :=
    if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  invFun
    | Sum.inl (j, m) => (j + m, j - m)
    | Sum.inr (j, m) => (j + m + 1, j - m)
  left_inv p := by
    dsimp only
    split_ifs with h <;> dsimp only <;> refine Prod.ext ?_ ?_ <;> omega
  right_inv
    | Sum.inl (j, m) => by
      dsimp only
      have h1 : (j + m + (j - m)) % 2 = 0 := by omega
      have h2 : (j + m + (j - m)) / 2 = j := by omega
      have h3 : (j + m - (j - m)) / 2 = m := by omega
      rw [if_pos h1, h2, h3]
    | Sum.inr (j, m) => by
      dsimp only
      have h1' : (j + m + 1 + (j - m)) % 2 ≠ 0 := by omega
      have h2 : (j + m + 1 + (j - m)) / 2 = j := by omega
      have h3 : (j + m + 1 - (j - m)) / 2 = m := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1'), h2, h3]

/-- **Theorem 7(a) exact identity**: For every `σ > 0`, the centered discrete Gaussian `G_σ`
    satisfies `H(G_σ * G_σ) - H(G_σ) = (1/2) h₂(w_σ) < (1/2) ln 2`. -/
theorem discreteGaussian_centered_exact {σ : ℝ} (hσ : 0 < σ) :
    ((centeredDG σ hσ).conv (centeredDG σ hσ)).entropy - (centeredDG σ hσ).entropy =
      (1 / 2 : ℝ) * binEnt (dgWeight σ) ∧
    (1 / 2 : ℝ) * binEnt (dgWeight σ) < (1 / 2 : ℝ) * Real.log 2 := by
  let P := centeredDG σ hσ
  let Z := ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))
  have hZpos : 0 < Z := by
    have hs : Summable (fun k : ℤ => Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) :=
      (summable_exp_neg_mul_sq (c := 1 / (2 * σ ^ 2)) (by positivity)).congr fun k => by congr 1; ring
    have h := hs.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
    simp only [Int.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero] at h
    linarith
  have hPpmf : ∀ k : ℤ, P.pmf k = Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z := fun _ => rfl
  -- Compute `(P * P).pmf` at even and odd integers
  have hZsq : Z ^ 2 = theta3 σ ^ 2 + theta2 σ ^ 2 := by
    have hsP := (P.prod P).summable
    have h1 := (P.prod P).tsum_one
    rw [tsum_equiv_sum parityBijection.symm hsP] at h1
    have hL : (∑' q : ℤ × ℤ, (P.prod P).pmf (parityBijection.symm (Sum.inl q))) =
        theta3 σ ^ 2 / Z ^ 2 := by
      have hEq : ∀ q : ℤ × ℤ, (P.prod P).pmf (parityBijection.symm (Sum.inl q)) =
          (Real.exp (-(q.1 : ℝ) ^ 2 / σ ^ 2) * Real.exp (-(q.2 : ℝ) ^ 2 / σ ^ 2)) / Z ^ 2 := by
        intro ⟨j, m⟩
        simp only [prod, parityBijection, Equiv.coe_fn_symm_mk, hPpmf]
        have hexp : -(((j + m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) + -(((j - m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) =
            -(j : ℝ) ^ 2 / σ ^ 2 + -(m : ℝ) ^ 2 / σ ^ 2 := by
          push_cast; field_simp [hσ.ne']; ring
        rw [div_mul_div_comm, ← Real.exp_add, ← sq, ← Real.exp_add, hexp]
      simp_rw [hEq, tsum_div_const]
      rw [(tsum_mul_tsum_of_summable_norm (summable_theta3 hσ).norm (summable_theta3 hσ).norm).symm]
      simp [theta3, sq]
    have hR : (∑' q : ℤ × ℤ, (P.prod P).pmf (parityBijection.symm (Sum.inr q))) =
        theta2 σ ^ 2 / Z ^ 2 := by
      have hEq : ∀ q : ℤ × ℤ, (P.prod P).pmf (parityBijection.symm (Sum.inr q)) =
          (Real.exp (-((q.1 : ℝ) + 1 / 2) ^ 2 / σ ^ 2) * Real.exp (-((q.2 : ℝ) + 1 / 2) ^ 2 / σ ^ 2)) / Z ^ 2 := by
        intro ⟨j, m⟩
        simp only [prod, parityBijection, Equiv.coe_fn_symm_mk, hPpmf]
        have hexp : -(((j + m + 1 : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) + -(((j - m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) =
            -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 + -((m : ℝ) + 1 / 2) ^ 2 / σ ^ 2 := by
          push_cast; field_simp [hσ.ne']; ring
        rw [div_mul_div_comm, ← Real.exp_add, ← sq, ← Real.exp_add, hexp]
      simp_rw [hEq, tsum_div_const]
      rw [(tsum_mul_tsum_of_summable_norm (summable_theta2 hσ).norm (summable_theta2 hσ).norm).symm]
      simp [theta2, sq]
    rw [hL, hR, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hZpos.ne')] at h1
    exact h1.symm
  have hsum_pos : 0 < theta3 σ ^ 2 + theta2 σ ^ 2 :=
    add_pos (sq_pos_of_pos (theta3_pos hσ)) (sq_pos_of_pos (theta2_pos hσ))
  have hw0 : 0 < dgWeight σ := by
    unfold dgWeight; exact div_pos (sq_pos_of_pos (theta3_pos hσ)) hsum_pos
  have hw1 : dgWeight σ < 1 := dgWeight_lt_one hσ
  have h1mw : 1 - dgWeight σ = theta2 σ ^ 2 / (theta3 σ ^ 2 + theta2 σ ^ 2) := by
    unfold dgWeight; field_simp [hsum_pos.ne']; ring
  -- Convolution PMF at `2j` and `2j + 1`
  have hconv_even : ∀ j : ℤ, (P.conv P).pmf (2 * j) = dgWeight σ * (pEven σ hσ).pmf j := by
    intro j
    rw [conv_pmf_eq]
    let e : ℤ ≃ ℤ := Equiv.addLeft j
    rw [← e.tsum_eq]
    have hEq : ∀ m : ℤ, P.pmf (e m) * P.pmf (2 * j - e m) =
        (Real.exp (-(j : ℝ) ^ 2 / σ ^ 2) / Z ^ 2) * Real.exp (-(m : ℝ) ^ 2 / σ ^ 2) := by
      intro m
      simp only [e, Equiv.coe_addLeft, hPpmf]
      have hexp : -(((j + m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) + -(((2 * j - (j + m) : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) =
          -(j : ℝ) ^ 2 / σ ^ 2 + -(m : ℝ) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']; ring
      rw [div_mul_div_comm, ← Real.exp_add, ← sq, div_mul_eq_mul_div, ← Real.exp_add, hexp]
    simp_rw [hEq, tsum_mul_left]
    change (Real.exp (-(j : ℝ) ^ 2 / σ ^ 2) / Z ^ 2) * theta3 σ = dgWeight σ * (pEven σ hσ).pmf j
    rw [hZsq]; unfold dgWeight pEven
    field_simp [(theta3_pos hσ).ne', hsum_pos.ne']
  have hconv_odd : ∀ j : ℤ, (P.conv P).pmf (2 * j + 1) = (1 - dgWeight σ) * (pOdd σ hσ).pmf j := by
    intro j
    rw [conv_pmf_eq]
    let e : ℤ ≃ ℤ := Equiv.addLeft (j + 1)
    rw [← e.tsum_eq]
    have hEq : ∀ m : ℤ, P.pmf (e m) * P.pmf (2 * j + 1 - e m) =
        (Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2) / Z ^ 2) * Real.exp (-((m : ℝ) + 1 / 2) ^ 2 / σ ^ 2) := by
      intro m
      simp only [e, Equiv.coe_addLeft, hPpmf]
      have hexp : -(((j + 1 + m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) +
          -(((2 * j + 1 - (j + 1 + m) : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) =
          -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 + -((m : ℝ) + 1 / 2) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']; ring
      rw [div_mul_div_comm, ← Real.exp_add, ← sq, div_mul_eq_mul_div, ← Real.exp_add, hexp]
    simp_rw [hEq, tsum_mul_left]
    change (Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2) / Z ^ 2) * theta2 σ =
      (1 - dgWeight σ) * (pOdd σ hσ).pmf j
    rw [hZsq, h1mw]; unfold pOdd
    field_simp [(theta2_pos hσ).ne', hsum_pos.ne']
  -- Compute `H(P * P)` by splitting `ℤ` into even and odd
  have hHconv : (P.conv P).entropy =
      binEnt (dgWeight σ) + dgWeight σ * (pEven σ hσ).entropy + (1 - dgWeight σ) * (pOdd σ hσ).entropy := by
    conv_lhs => unfold entropy
    have hs := hasFiniteEntropy_conv P P (hasFiniteEntropy_centeredDG hσ) (hasFiniteEntropy_centeredDG hσ)
    rw [tsum_equiv_sum intEvenOddEquiv hs]
    simp only [intEvenOddEquiv, Equiv.coe_fn_mk, hconv_even, hconv_odd]
    rw [(tsum_entTerm_mul (pEven σ hσ) (hasFiniteEntropy_pEven hσ) hw0 hw1.le).2,
        (tsum_entTerm_mul (pOdd σ hσ) (hasFiniteEntropy_pOdd hσ) (by linarith) (by linarith)).2]
    unfold binEnt; ring
  -- Compute `2 * H(P) = H(P ⊗ P)` via `parityBijection`
  have hHprod : 2 * P.entropy =
      binEnt (dgWeight σ) + 2 * dgWeight σ * (pEven σ hσ).entropy + 2 * (1 - dgWeight σ) * (pOdd σ hσ).entropy := by
    have hPP := entropy_prod P P (hasFiniteEntropy_centeredDG hσ) (hasFiniteEntropy_centeredDG hσ)
    have h2 : 2 * P.entropy = (P.prod P).entropy := by linarith [hPP.2]
    rw [h2]
    conv_lhs => unfold entropy
    rw [tsum_equiv_sum parityBijection.symm hPP.1]
    have hEqL : ∀ q : ℤ × ℤ, (P.prod P).pmf (parityBijection.symm (Sum.inl q)) =
        dgWeight σ * ((pEven σ hσ).prod (pEven σ hσ)).pmf q := by
      intro ⟨j, m⟩
      simp only [prod, parityBijection, Equiv.coe_fn_symm_mk, hPpmf, dgWeight, pEven]
      rw [div_mul_div_comm, ← Real.exp_add, div_mul_div_comm, ← Real.exp_add, ← sq, hZsq]
      have hexp : -(((j + m : ℤ) : ℝ) ^ 2 / (2 * σ ^ 2)) + -(((j - m : ℤ) : ℝ) ^ 2 / (2 * σ ^ 2)) =
          -((j : ℝ) ^ 2 / σ ^ 2) + -((m : ℝ) ^ 2 / σ ^ 2) := by push_cast; field_simp [hσ.ne']; ring
      have h1 : -(((j + m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) + -(((j - m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) =
          -(j : ℝ) ^ 2 / σ ^ 2 + -(m : ℝ) ^ 2 / σ ^ 2 := by push_cast; field_simp [hσ.ne']; ring
      rw [h1]
      field_simp [(theta3_pos hσ).ne', hsum_pos.ne']
    have hEqR : ∀ q : ℤ × ℤ, (P.prod P).pmf (parityBijection.symm (Sum.inr q)) =
        (1 - dgWeight σ) * ((pOdd σ hσ).prod (pOdd σ hσ)).pmf q := by
      intro ⟨j, m⟩
      simp only [prod, parityBijection, Equiv.coe_fn_symm_mk, hPpmf, pOdd]
      rw [h1mw, div_mul_div_comm, ← Real.exp_add, div_mul_div_comm, ← Real.exp_add, ← sq, hZsq]
      have h1 : -(((j + m + 1 : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) + -(((j - m : ℤ) : ℝ) ^ 2) / (2 * σ ^ 2) =
          -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 + -((m : ℝ) + 1 / 2) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']; ring
      rw [h1]
      field_simp [(theta2_pos hσ).ne', hsum_pos.ne']
    simp_rw [hEqL, hEqR]
    have hpe2 := entropy_prod (pEven σ hσ) (pEven σ hσ) (hasFiniteEntropy_pEven hσ) (hasFiniteEntropy_pEven hσ)
    have hpo2 := entropy_prod (pOdd σ hσ) (pOdd σ hσ) (hasFiniteEntropy_pOdd hσ) (hasFiniteEntropy_pOdd hσ)
    rw [(tsum_entTerm_mul _ hpe2.1 hw0 hw1.le).2,
        (tsum_entTerm_mul _ hpo2.1 (by linarith) (by linarith)).2, hpe2.2, hpo2.2]
    unfold binEnt; ring
  refine ⟨by linarith, ?_⟩
  have hlt := binEnt_lt_log_two hw0 hw1 (ne_of_gt (dgWeight_gt_half hσ))
  linarith

/-- Parity bijection for half-shifted discrete Gaussians:
    `(x₁, x₂) ↦ (u, v) = (x₁ + x₂ - 1, x₁ - x₂)` maps `ℤ²` bijectively onto
    `{(u, v) : u ≢ v (mod 2)} ≃ (ℤ × ℤ) ⊕ (ℤ × ℤ)`. -/
private def halfShiftedBijection : ℤ × ℤ ≃ (ℤ × ℤ) ⊕ (ℤ × ℤ) where
  toFun p :=
    if (p.1 + p.2 - 1) % 2 = 0 then Sum.inl ((p.1 + p.2 - 1) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2) / 2)
  invFun
    | Sum.inl (j, m) => (j + m + 1, j - m)
    | Sum.inr (j, m) => (j + m + 1, j - m + 1)
  left_inv p := by
    dsimp only
    split_ifs with h <;> dsimp only <;> refine Prod.ext ?_ ?_ <;> omega
  right_inv
    | Sum.inl (j, m) => by
      dsimp only
      have h1 : (j + m + 1 + (j - m) - 1) % 2 = 0 := by omega
      have h2 : (j + m + 1 + (j - m) - 1) / 2 = j := by omega
      have h3 : (j + m + 1 - (j - m)) / 2 = m := by omega
      rw [if_pos h1, h2, h3]
    | Sum.inr (j, m) => by
      dsimp only
      have h1 : (j + m + 1 + (j - m + 1) - 1) % 2 = 1 := by omega
      have h1' : (j + m + 1 + (j - m + 1) - 1) % 2 ≠ 0 := by omega
      have h2 : (j + m + 1 + (j - m + 1) - 1) / 2 = j := by omega
      have h3 : (j + m + 1 - (j - m + 1)) / 2 = m := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1'), h2, h3]

/-- **Theorem 7(b)**: For every `σ > 0`, the half-shifted discrete Gaussian `G_σ^half`
    satisfies `H(X₁ + X₂) - H(X₁) = (1/2) ln 2` identically. -/
theorem discreteGaussian_halfShifted_exact {σ : ℝ} (hσ : 0 < σ) :
    ((halfShiftedDG σ hσ).conv (halfShiftedDG σ hσ)).entropy - (halfShiftedDG σ hσ).entropy =
      (1 / 2 : ℝ) * Real.log 2 := by
  let P := halfShiftedDG σ hσ
  let Z := ∑' k : ℤ, Real.exp (-((k : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2))
  have hZpos : 0 < Z := by
    have hs : Summable (fun k : ℤ => Real.exp (-((k : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2))) := by
      have h := summable_theta2 (σ := Real.sqrt 2 * σ) (by positivity)
      let e : ℤ ≃ ℤ := Equiv.subRight 1
      have h' : Summable (fun k : ℤ => Real.exp (-((e k : ℝ) + 1 / 2) ^ 2 / (Real.sqrt 2 * σ) ^ 2)) :=
        (e.summable_iff).mpr h
      refine h'.congr fun k => ?_
      simp only [e, Equiv.subRight_apply, Int.cast_sub, Int.cast_one]
      congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    exact lt_of_lt_of_le (Real.exp_pos _) (hs.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le))
  have hPpmf : ∀ k : ℤ, P.pmf k = Real.exp (-((k : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2)) / Z := fun _ => rfl
  -- `Z² = 2 θ₃(σ) θ₂(σ)`
  have hZsq : Z ^ 2 = 2 * theta3 σ * theta2 σ := by
    have h1 := (P.prod P).tsum_one
    rw [tsum_equiv_sum halfShiftedBijection.symm (P.prod P).summable] at h1
    have hL : (∑' q : ℤ × ℤ, (P.prod P).pmf (halfShiftedBijection.symm (Sum.inl q))) =
        theta3 σ * theta2 σ / Z ^ 2 := by
      have hEq : ∀ q : ℤ × ℤ, (P.prod P).pmf (halfShiftedBijection.symm (Sum.inl q)) =
          (Real.exp (-(q.1 : ℝ) ^ 2 / σ ^ 2) * Real.exp (-((q.2 : ℝ) + 1 / 2) ^ 2 / σ ^ 2)) / Z ^ 2 := by
        intro ⟨j, m⟩
        simp only [prod, halfShiftedBijection, Equiv.coe_fn_symm_mk, hPpmf]
        rw [div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, ← sq]
        congr 2; push_cast; field_simp [hσ.ne']; ring
      simp_rw [hEq, tsum_div_const]
      rw [(tsum_mul_tsum_of_summable_norm (summable_theta3 hσ).norm (summable_theta2 hσ).norm).symm]
      rfl
    have hR : (∑' q : ℤ × ℤ, (P.prod P).pmf (halfShiftedBijection.symm (Sum.inr q))) =
        theta2 σ * theta3 σ / Z ^ 2 := by
      have hEq : ∀ q : ℤ × ℤ, (P.prod P).pmf (halfShiftedBijection.symm (Sum.inr q)) =
          (Real.exp (-((q.1 : ℝ) + 1 / 2) ^ 2 / σ ^ 2) * Real.exp (-(q.2 : ℝ) ^ 2 / σ ^ 2)) / Z ^ 2 := by
        intro ⟨j, m⟩
        simp only [prod, halfShiftedBijection, Equiv.coe_fn_symm_mk, hPpmf]
        rw [div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, ← sq]
        congr 2; push_cast; field_simp [hσ.ne']; ring
      simp_rw [hEq, tsum_div_const]
      rw [(tsum_mul_tsum_of_summable_norm (summable_theta2 hσ).norm (summable_theta3 hσ).norm).symm]
      rfl
    rw [hL, hR, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hZpos.ne')] at h1
    linarith
  -- Compute `(P * P).pmf (2j + 1)` and `(P * P).pmf (2j + 2)` (i.e. `U = X₁ + X₂ - 1` even / odd)
  have hconv_odd : ∀ j : ℤ, (P.conv P).pmf (2 * j + 1) = (1 / 2 : ℝ) * (pEven σ hσ).pmf j := by
    intro j
    rw [conv_pmf_eq]
    let e : ℤ ≃ ℤ := Equiv.addLeft (j + 1)
    rw [← e.tsum_eq]
    have hEq : ∀ m : ℤ, P.pmf (e m) * P.pmf (2 * j + 1 - e m) =
        (Real.exp (-(j : ℝ) ^ 2 / σ ^ 2) / Z ^ 2) * Real.exp (-((m : ℝ) + 1 / 2) ^ 2 / σ ^ 2) := by
      intro m
      simp only [e, Equiv.coe_addLeft, hPpmf]
      have hexp : -(((j + 1 + m : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) +
          -(((2 * j + 1 - (j + 1 + m) : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) =
          -(j : ℝ) ^ 2 / σ ^ 2 + -((m : ℝ) + 1 / 2) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']; ring
      rw [div_mul_div_comm, ← Real.exp_add, ← sq, div_mul_eq_mul_div, ← Real.exp_add, hexp]
    simp_rw [hEq, tsum_mul_left]
    change (Real.exp (-(j : ℝ) ^ 2 / σ ^ 2) / Z ^ 2) * theta2 σ = (1 / 2 : ℝ) * (pEven σ hσ).pmf j
    rw [hZsq]; unfold pEven
    field_simp [(theta3_pos hσ).ne', (theta2_pos hσ).ne']
  have hconv_even : ∀ j : ℤ, (P.conv P).pmf (2 * j + 2) = (1 / 2 : ℝ) * (pOdd σ hσ).pmf j := by
    intro j
    rw [conv_pmf_eq]
    let e : ℤ ≃ ℤ := Equiv.addLeft (j + 1)
    rw [← e.tsum_eq]
    have hEq : ∀ m : ℤ, P.pmf (e m) * P.pmf (2 * j + 2 - e m) =
        (Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2) / Z ^ 2) * Real.exp (-(m : ℝ) ^ 2 / σ ^ 2) := by
      intro m
      simp only [e, Equiv.coe_addLeft, hPpmf]
      have hexp : -(((j + 1 + m : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) +
          -(((2 * j + 2 - (j + 1 + m) : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) =
          -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 + -(m : ℝ) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']; ring
      rw [div_mul_div_comm, ← Real.exp_add, ← sq, div_mul_eq_mul_div, ← Real.exp_add, hexp]
    simp_rw [hEq, tsum_mul_left]
    change (Real.exp (-((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2) / Z ^ 2) * theta3 σ = (1 / 2 : ℝ) * (pOdd σ hσ).pmf j
    rw [hZsq]; unfold pOdd
    field_simp [(theta3_pos hσ).ne', (theta2_pos hσ).ne']
  -- Compute `H(P * P)` by shifting by `1` then splitting into even/odd
  have hHconv : (P.conv P).entropy =
      Real.log 2 + (1 / 2 : ℝ) * (pEven σ hσ).entropy + (1 / 2 : ℝ) * (pOdd σ hσ).entropy := by
    conv_lhs => unfold entropy
    have hs := hasFiniteEntropy_conv P P (hasFiniteEntropy_halfShiftedDG hσ) (hasFiniteEntropy_halfShiftedDG hσ)
    let eShift : ℤ ⊕ ℤ ≃ ℤ := intEvenOddEquiv.trans (Equiv.addRight 1)
    rw [tsum_equiv_sum eShift hs]
    have h1 : ∀ j : ℤ, eShift (Sum.inl j) = 2 * j + 1 := fun _ => rfl
    have h2 : ∀ j : ℤ, eShift (Sum.inr j) = 2 * j + 2 := fun j => by
      change 2 * j + 1 + 1 = 2 * j + 2; ring
    simp_rw [h1, h2, hconv_odd, hconv_even]
    rw [(tsum_entTerm_mul (pEven σ hσ) (hasFiniteEntropy_pEven hσ) (by norm_num) (by norm_num)).2,
        (tsum_entTerm_mul (pOdd σ hσ) (hasFiniteEntropy_pOdd hσ) (by norm_num) (by norm_num)).2]
    have hhalf : entTerm (1 / 2) + entTerm (1 / 2) = Real.log 2 := by
      have := binEnt_half; unfold binEnt at this; norm_num at this; exact this
    linarith
  -- Compute `2 * H(P) = H(P ⊗ P)` via `halfShiftedBijection`
  have hHprod : 2 * P.entropy = Real.log 2 + (pEven σ hσ).entropy + (pOdd σ hσ).entropy := by
    have hPP := entropy_prod P P (hasFiniteEntropy_halfShiftedDG hσ) (hasFiniteEntropy_halfShiftedDG hσ)
    have h2 : 2 * P.entropy = (P.prod P).entropy := by linarith [hPP.2]
    rw [h2]; conv_lhs => unfold entropy
    rw [tsum_equiv_sum halfShiftedBijection.symm hPP.1]
    have hEqL : ∀ q : ℤ × ℤ, (P.prod P).pmf (halfShiftedBijection.symm (Sum.inl q)) =
        (1 / 2 : ℝ) * ((pEven σ hσ).prod (pOdd σ hσ)).pmf q := by
      intro ⟨j, m⟩
      simp only [prod, halfShiftedBijection, Equiv.coe_fn_symm_mk, hPpmf, pEven, pOdd]
      rw [div_mul_div_comm, ← Real.exp_add, div_mul_div_comm, ← Real.exp_add, ← sq, hZsq]
      have h1 : -(((j + m + 1 : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) +
          -(((j - m : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) =
          -(j : ℝ) ^ 2 / σ ^ 2 + -((m : ℝ) + 1 / 2) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']; ring
      rw [h1]
      field_simp [(theta3_pos hσ).ne', (theta2_pos hσ).ne']
    have hEqR : ∀ q : ℤ × ℤ, (P.prod P).pmf (halfShiftedBijection.symm (Sum.inr q)) =
        (1 / 2 : ℝ) * ((pOdd σ hσ).prod (pEven σ hσ)).pmf q := by
      intro ⟨j, m⟩
      simp only [prod, halfShiftedBijection, Equiv.coe_fn_symm_mk, hPpmf, pEven, pOdd]
      rw [div_mul_div_comm, ← Real.exp_add, div_mul_div_comm, ← Real.exp_add, ← sq, hZsq]
      have h1 : -(((j + m + 1 : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) +
          -(((j - m + 1 : ℤ) : ℝ) - 1 / 2) ^ 2 / (2 * σ ^ 2) =
          -((j : ℝ) + 1 / 2) ^ 2 / σ ^ 2 + -(m : ℝ) ^ 2 / σ ^ 2 := by
        push_cast; field_simp [hσ.ne']; ring
      rw [h1]
      field_simp [(theta3_pos hσ).ne', (theta2_pos hσ).ne']
    simp_rw [hEqL, hEqR]
    have hpeo := entropy_prod (pEven σ hσ) (pOdd σ hσ) (hasFiniteEntropy_pEven hσ) (hasFiniteEntropy_pOdd hσ)
    have hpoe := entropy_prod (pOdd σ hσ) (pEven σ hσ) (hasFiniteEntropy_pOdd hσ) (hasFiniteEntropy_pEven hσ)
    rw [(tsum_entTerm_mul _ hpeo.1 (by norm_num) (by norm_num)).2,
        (tsum_entTerm_mul _ hpoe.1 (by norm_num) (by norm_num)).2, hpeo.2, hpoe.2]
    have hhalf : entTerm (1 / 2) + entTerm (1 / 2) = Real.log 2 := by
      have := binEnt_half; unfold binEnt at this; norm_num at this; exact this
    linarith
  linarith

/-- Lower bound `H(G_σ) ≥ ln(σ √(2π))` for `σ > 0`, giving unbounded entropy as `σ → ∞`. -/
theorem centeredDG_entropy_ge_log {σ : ℝ} (hσ : 0 < σ) :
    Real.log (σ * Real.sqrt (2 * Real.pi)) ≤ (centeredDG σ hσ).entropy := by
  -- Note `H(G_σ) = ln Z_σ + (1/(2σ²)) E[X²] ≥ ln Z_σ`, and `Z_σ = θ₃(√2 σ) ≥ √(2π) σ` by Poisson summation!
  let P := centeredDG σ hσ
  let Z := ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))
  have hZeq : Z = theta3 (Real.sqrt 2 * σ) := by
    unfold theta3
    refine tsum_congr fun k => ?_
    congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hZge : σ * Real.sqrt (2 * Real.pi) ≤ Z := by
    rw [hZeq, theta3_poisson (by positivity : 0 < Real.sqrt 2 * σ)]
    have hs := summable_exp_neg_mul_sq (c := Real.pi ^ 2 * (Real.sqrt 2 * σ) ^ 2) (by positivity)
    have h1 : (1 : ℝ) ≤ ∑' k : ℤ, Real.exp (-Real.pi ^ 2 * (Real.sqrt 2 * σ) ^ 2 * (k : ℝ) ^ 2) := by
      have h0 := hs.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
      simpa using h0
    have hfac : Real.sqrt 2 * σ * Real.sqrt Real.pi = σ * Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hfac]
    nlinarith [mul_pos hσ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))]
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZge
  have hHge : Real.log Z ≤ P.entropy := by
    have hpt : ∀ k : ℤ, Real.log Z * P.pmf k ≤ entTerm (P.pmf k) := by
      intro k
      have hp : 0 < P.pmf k := div_pos (Real.exp_pos _) hZpos
      unfold entTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp))]
      change Real.log Z * (Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) ≤
        -(Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) * Real.log (Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z)
      rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
      have hnonneg : 0 ≤ (k : ℝ) ^ 2 / (2 * σ ^ 2) * (Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) := by
        positivity
      have halg : -(Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) * (-(k : ℝ) ^ 2 / (2 * σ ^ 2) - Real.log Z) =
          Real.log Z * (Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) +
            (k : ℝ) ^ 2 / (2 * σ ^ 2) * (Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z) := by ring
      linarith
    have hs1 : Summable (fun k : ℤ => Real.log Z * P.pmf k) := P.summable.mul_left _
    have hsum := hs1.tsum_le_tsum hpt (hasFiniteEntropy_centeredDG hσ)
    rw [tsum_mul_left, P.tsum_one, mul_one] at hsum
    exact hsum
  exact le_trans (Real.log_le_log (by positivity) hZge) hHge

/-- **Theorem 7(a) necessity of positive tolerance**: For every `M > 0`, there exists a
    finite-entropy integer distribution `P` with `H(P) ≥ M` and `H(P * P) - H(P) < ½ ln 2`. -/
theorem discreteGaussian_necessity_of_epsilon (M : ℝ) :
    ∃ P : GroupPMF ℤ, P.HasFiniteEntropy ∧ M ≤ P.entropy ∧
      (P.conv P).entropy - P.entropy < (1 / 2 : ℝ) * Real.log 2 := by
  let σ : ℝ := Real.exp M / Real.sqrt (2 * Real.pi) + 1
  have hσ : 0 < σ := by positivity
  refine ⟨centeredDG σ hσ, hasFiniteEntropy_centeredDG hσ, ?_, ?_⟩
  · have hge := centeredDG_entropy_ge_log hσ
    have h1 : Real.exp M ≤ σ * Real.sqrt (2 * Real.pi) := by
      dsimp only [σ]
      have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hEq : (Real.exp M / Real.sqrt (2 * Real.pi) + 1) * Real.sqrt (2 * Real.pi) =
          Real.exp M + Real.sqrt (2 * Real.pi) := by field_simp [hsq.ne']
      linarith
    have hlog := Real.log_le_log (Real.exp_pos M) h1
    rw [Real.log_exp] at hlog
    exact le_trans hlog hge
  · have ⟨heq, hlt⟩ := discreteGaussian_centered_exact hσ
    linarith

section DiscreteGaussianAsymptotics

/-- Helper: tail bound for `∑_{k ≥ 2} exp(-c * k^2) ≤ 2 * exp(-4c)` when `c ≥ 1`. -/
private lemma tsum_nat_tail_exp_neg_sq {c : ℝ} (hc : 1 ≤ c) :
    ∑' k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 2 * Real.exp (-4 * c) := by
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle_half : Real.exp (-c) ≤ 1 / 2 := by
    have h1 : Real.exp (-c) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
      simpa [one_div] using hinv
    exact le_trans h1 h2
  have hgeom : Summable (fun k : ℕ => Real.exp (-4 * c) * Real.exp (-c) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _
  have hpt : ∀ k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-4 * c) * Real.exp (-c) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : (4 : ℝ) + (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hs_lhs : Summable (fun k : ℕ => Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hpt hgeom
  calc ∑' k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)
      ≤ ∑' k : ℕ, Real.exp (-4 * c) * Real.exp (-c) ^ k := hs_lhs.tsum_le_tsum hpt hgeom
    _ = Real.exp (-4 * c) * (1 - Real.exp (-c))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
    _ ≤ Real.exp (-4 * c) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hpos : 0 < 1 - Real.exp (-c) := by linarith
        rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith
    _ = 2 * Real.exp (-4 * c) := mul_comm _ _

/-- Helper: split `∑' k : ℤ, f k` for an even function `f (-k) = f k` as `f 0 + 2 * ∑' k : ℕ, f (k + 1)`. -/
private lemma tsum_int_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ k : ℤ, f (-k) = f k) :
    ∑' k : ℤ, f k = f 0 + 2 * ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun
        | Sum.inl n => (n : ℤ)
        | Sum.inr n => -((n + 1 : ℕ) : ℤ)
      invFun := fun z => if 0 ≤ z then Sum.inl z.toNat else Sum.inr ((-z).toNat - 1)
      left_inv := fun
        | Sum.inl n => by simp
        | Sum.inr n => by
            have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
            simp only [hneg, ↓reduceIte, neg_neg, Int.toNat_natCast, add_tsub_cancel_right]
      right_inv := fun z => by
        dsimp only
        split_ifs with h <;> dsimp only <;> omega }
  rw [tsum_equiv_sum e hf]
  have hs_nat : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective Int.ofNat_injective
  change (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) = _
  rw [hs_nat.tsum_eq_zero_add]
  have hneg : (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
    tsum_congr fun n => heven ((n + 1 : ℕ) : ℤ)
  rw [hneg]
  simp only [Nat.cast_zero]
  ring

/-- Helper: `t^2 ≤ (1+t) ln(1+t) + (1-t) ln(1-t) ≤ t^2 + t^4` for `|t| ≤ 1/2`. -/
private lemma binEnt_taylor_bounds {t : ℝ} (ht : |t| ≤ 1 / 2) :
    t ^ 2 ≤ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) ∧
    (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) ≤ t ^ 2 + t ^ 4 := by
  -- Prove for `t ≥ 0` first, then extend by evenness!
  suffices hpos : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
      s ^ 2 ≤ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) ∧
      (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) ≤ s ^ 2 + s ^ 4 by
    rcases le_total 0 t with h0 | h0
    · exact hpos t h0 (by rwa [abs_of_nonneg h0] at ht)
    · have h := hpos (-t) (by linarith) (by rwa [abs_of_nonpos h0] at ht)
      have hsym : (1 + -t) * Real.log (1 + -t) + (1 - -t) * Real.log (1 - -t) =
          (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) := by
        have h1 : 1 + -t = 1 - t := by ring
        have h2 : 1 - -t = 1 + t := by ring
        rw [h1, h2]; ring
      have h4 : (-t) ^ 4 = t ^ 4 := by ring
      have h2' : (-t) ^ 2 = t ^ 2 := by ring
      rw [hsym, h4, h2'] at h
      exact h
  intro s hs0 hs1
  let F : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) - x ^ 2
  let G : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hF_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt F (G x) x := by
    intro x hx
    have hp : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have hm : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have h1a : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2a : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have h1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      h1a.mul (h1a.log hp)
    have h2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
      h2a.mul (h2a.log hm)
    have h3 : HasDerivAt (fun y => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert (h1.add h2).sub h3 using 1
    dsimp only [G]
    field_simp [hp, hm]; ring
  have hG_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt G (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hp : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have hm : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have h1a : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2a : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have h1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := h1a.log hp
    have h2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := h2a.log hm
    have h3 : HasDerivAt (fun y => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    convert (h1.sub h2).sub h3 using 1
    have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [hp, hm, h1x]; ring
  -- `0 ≤ G'(x) ≤ 3 x^2` on `[0, 1/2]`, so `0 ≤ G(x) ≤ x^3`, hence `0 ≤ F(x) ≤ x^4 / 4 ≤ x^4`!
  have hG_ge : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ G x := by
    intro x hx
    have hmono : MonotoneOn G (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun y hy => (hG_deriv y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hG_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_)
      have hy' := interior_subset hy
      rw [(hG_deriv y hy').deriv]
      exact div_nonneg (by positivity) (by nlinarith [hy'.1, hy'.2])
    have h0 : G 0 = 0 := by simp [G]
    rw [← h0]; exact hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
  have hG_le : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), G x ≤ 4 * x ^ 3 := by
    intro x hx
    have hanti : AntitoneOn (fun y => G y - 4 * y ^ 3) (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        (fun y hy => ((hG_deriv y hy).sub ((hasDerivAt_pow 3 y).const_mul 4)).continuousAt.continuousWithinAt)
        (fun y hy => ((hG_deriv y (interior_subset hy)).sub ((hasDerivAt_pow 3 y).const_mul 4)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_)
      have hy' := interior_subset hy
      have hd : HasDerivAt (fun z => G z - 4 * z ^ 3) (2 * y ^ 2 / (1 - y ^ 2) - 12 * y ^ 2) y := by
        convert (hG_deriv y hy').sub ((hasDerivAt_pow 3 y).const_mul 4) using 1; ring
      rw [hd.deriv]
      have hden : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
      have hy_sq : 0 ≤ y ^ 2 := sq_nonneg y
      have hden_ge : 3 / 4 ≤ 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
      rw [sub_nonpos, div_le_iff₀ hden]
      nlinarith
    have h0 : G 0 - 4 * (0 : ℝ) ^ 3 = 0 := by simp [G]
    have hle := hanti ⟨le_refl 0, by norm_num⟩ hx hx.1
    linarith
  have hF_ge : 0 ≤ F s := by
    have hmono : MonotoneOn F (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun y hy => (hF_deriv y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hF_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hF_deriv y (interior_subset hy)).deriv]; exact hG_ge y (interior_subset hy))
    have h0 : F 0 = 0 := by simp [F]
    rw [← h0]; exact hmono ⟨le_refl 0, by norm_num⟩ ⟨hs0, hs1⟩ hs0
  have hF_le : F s ≤ s ^ 4 := by
    have hanti : AntitoneOn (fun y => F y - y ^ 4) (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        (fun y hy => ((hF_deriv y hy).sub (hasDerivAt_pow 4 y)).continuousAt.continuousWithinAt)
        (fun y hy => ((hF_deriv y (interior_subset hy)).sub (hasDerivAt_pow 4 y)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_)
      have hy' := interior_subset hy
      have hd : HasDerivAt (fun z => F z - z ^ 4) (G y - 4 * y ^ 3) y := by
        have h4 : HasDerivAt (fun z : ℝ => z ^ 4) (4 * y ^ 3) y := by simpa using hasDerivAt_pow 4 y
        exact (hF_deriv y hy').sub h4
      rw [hd.deriv]; linarith [hG_le y hy']
    have h0 : F 0 - (0 : ℝ) ^ 4 = 0 := by simp [F]
    have hle := hanti ⟨le_refl 0, by norm_num⟩ ⟨hs0, hs1⟩ hs0
    linarith
  exact ⟨by dsimp only [F] at hF_ge; linarith, by dsimp only [F] at hF_le; linarith⟩

set_option maxHeartbeats 400000 in
/-- **Theorem 7(a) weight asymptotic** (eq. (16), first part):
    `w_σ - 1/2 = 2 e^{-π²σ²}(1 + O(e^{-2π²σ²}))` as `σ → ∞`. -/
theorem dgWeight_asymptotic :
    (fun σ : ℝ => dgWeight σ - 1 / 2 - 2 * Real.exp (-Real.pi ^ 2 * σ ^ 2)) =O[atTop]
      (fun σ : ℝ => Real.exp (-3 * Real.pi ^ 2 * σ ^ 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.eventually_atTop.mpr ⟨10 / Real.pi, fun σ hσ1 => ?_⟩⟩
  have hpiσ : 10 ≤ Real.pi * σ := by
    have h := mul_le_mul_of_nonneg_left hσ1 Real.pi_pos.le
    rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  set c := Real.pi ^ 2 * σ ^ 2
  have hc10 : 10 ≤ c := by
    have : c = (Real.pi * σ) ^ 2 := by dsimp only [c]; ring
    rw [this]; nlinarith
  have hc1 : 1 ≤ c := by linarith
  set u := Real.exp (-c)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 1 / 1000 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he10 : (1000 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he2 10
      rw [← Real.exp_nat_mul] at h1
      norm_num at h1 ⊢; linarith
    have h2 : Real.exp (-c) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg (10 : ℝ)] at h2
    have h3 : (Real.exp 10)⁻¹ ≤ (1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he10
    have h4 : (1000 : ℝ)⁻¹ = 1 / 1000 := by norm_num
    change Real.exp (-c) ≤ 1 / 1000
    linarith
  -- Express `θ₃(σ) / (σ √π) = 1 + 2 u + T₃` and `θ₂(σ) / (σ √π) = 1 - 2 u + T₂` with `|T₃|, |T₂| ≤ 4 u^4`!
  have hs3 : Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := summable_exp_neg_mul_sq (by linarith)
  have hs2 : Summable (fun k : ℤ => (if k % 2 = 0 then (1 : ℝ) else -1) * Real.exp (-c * (k : ℝ) ^ 2)) :=
    Summable.of_norm_bounded hs3 fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; split_ifs <;> simp
  set A := ∑' k : ℤ, Real.exp (-c * (k : ℝ) ^ 2)
  set B := ∑' k : ℤ, (if k % 2 = 0 then (1 : ℝ) else -1) * Real.exp (-c * (k : ℝ) ^ 2)
  have hA_eq : theta3 σ = σ * Real.sqrt Real.pi * A := by
    rw [theta3_poisson hσ]; congr 1; refine tsum_congr fun k => by congr 1; dsimp only [c]; ring
  have hB_eq : theta2 σ = σ * Real.sqrt Real.pi * B := by
    have hts : (∑' k : ℤ, (if k % 2 = 0 then (1 : ℝ) else -1) * Real.exp (-Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) = B := by
      refine tsum_congr fun k => ?_
      have heq : -Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2 = -c * (k : ℝ) ^ 2 := by dsimp only [c]; ring
      rw [heq]
    rw [theta2_poisson hσ, hts]
  have hw_eq : dgWeight σ = A ^ 2 / (A ^ 2 + B ^ 2) := by
    unfold dgWeight
    rw [hA_eq, hB_eq]
    have hpos : 0 < σ * Real.sqrt Real.pi := mul_pos hσ (Real.sqrt_pos.mpr Real.pi_pos)
    have hsq : (σ * Real.sqrt Real.pi) ^ 2 ≠ 0 := (pow_pos hpos 2).ne'
    have hApos : 0 < A := by
      have := theta3_pos hσ; rw [hA_eq] at this; nlinarith
    have hden : A ^ 2 + B ^ 2 ≠ 0 := by nlinarith
    field_simp [hsq, hden]
  -- Split `A` and `B` using `tsum_int_even` and `tsum_eq_zero_add`!
  have hA_split : A = 1 + 2 * u + 2 * ∑' k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h1 := tsum_int_even hs3 (fun k => by simp)
    simp only [Int.cast_natCast] at h1
    have hs_nat : Summable (fun k : ℕ => Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      hs3.comp_injective (fun a b h => by omega)
    rw [hs_nat.tsum_eq_zero_add] at h1
    have h0' : Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
    have h1' : Real.exp (-c * ((0 + 1 : ℕ) : ℝ) ^ 2) = u := by simp [u]
    have h2' : (fun b : ℕ => Real.exp (-c * ((b + 1 + 1 : ℕ) : ℝ) ^ 2)) =
        fun k : ℕ => Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) := by
      funext b; congr 1
    rw [h0', h1', h2'] at h1
    change A = 1 + 2 * (u + ∑' k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)) at h1
    linarith
  have hB_split : B = 1 - 2 * u + 2 * ∑' k : ℕ, (if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
      Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h1 := tsum_int_even hs2 (fun k => by simp)
    simp only [Int.cast_natCast] at h1
    have hs_nat : Summable (fun k : ℕ => (if ((k + 1 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      hs2.comp_injective (fun a b h => by omega)
    rw [hs_nat.tsum_eq_zero_add] at h1
    simp only [Int.zero_emod, ↓reduceIte, Int.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero,
      one_mul, Nat.cast_zero, zero_add, Nat.cast_one, Int.one_emod_two, one_ne_zero, one_pow, mul_one] at h1
    change B = _ at h1
    have h2 : 1 + 2 * (-1 * u + ∑' k : ℕ, (if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)) =
      1 - 2 * u + 2 * ∑' k : ℕ, (if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) := by ring
    linarith
  set T3 := 2 * ∑' k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)
  set T2 := 2 * ∑' k : ℕ, (if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
      Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)
  have hT3_nn : 0 ≤ T3 := mul_nonneg (by norm_num) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hT3_le : T3 ≤ 4 * u ^ 4 := by
    have ht := tsum_nat_tail_exp_neg_sq hc1
    have hu4 : Real.exp (-4 * c) = u ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have hT2_abs : |T2| ≤ 4 * u ^ 4 := by
    have hs_tail : Summable (fun k : ℕ => Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)) :=
      hs3.comp_injective (fun a b h => by omega)
    have hnorm : ‖∑' k : ℕ, (if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)‖ ≤ ∑' k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) := by
      calc ‖∑' k : ℕ, (if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
              Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)‖
          ≤ ∑' k : ℕ, ‖(if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
              Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)‖ := norm_tsum_le_tsum_norm (hs_tail.of_norm_bounded fun k => by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; split_ifs <;> simp)
        _ = ∑' k : ℕ, Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2) := by
            refine tsum_congr fun k => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; split_ifs <;> simp
    rw [Real.norm_eq_abs] at hnorm
    have habs : |T2| = 2 * |∑' k : ℕ, (if ((k + 2 : ℕ) : ℤ) % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-c * ((k + 2 : ℕ) : ℝ) ^ 2)| := by dsimp only [T2]; rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  -- Now algebra: `w_σ - 1/2 - 2u = ((A^2 - B^2) - 4u (A^2 + B^2)) / (2 (A^2 + B^2))`!
  have hT2_lo : -(4 * u ^ 4) ≤ T2 := (abs_le.mp hT2_abs).1
  have hT2_hi : T2 ≤ 4 * u ^ 4 := (abs_le.mp hT2_abs).2
  have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu_pos.le 3
  have hu4_le : u ^ 4 ≤ u ^ 3 := by
    calc u ^ 4 = u ^ 3 * u := by ring
      _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith) hu3_nn
      _ = u ^ 3 := mul_one _
  have hu4_le1 : u ^ 4 ≤ 1 / 1000 := by
    have h1 : u ^ 3 ≤ 1 := pow_le_one₀ hu_pos.le (by linarith)
    calc u ^ 4 = u ^ 3 * u := by ring
      _ ≤ 1 * (1 / 1000) := mul_le_mul h1 hu_le hu_pos.le zero_le_one
      _ = 1 / 1000 := one_mul _
  have hA_ge : 1 ≤ A := by linarith [hA_split]
  have hden_ge : 1 ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg B]
  have hnum : |(A ^ 2 - B ^ 2) - 4 * u * (A ^ 2 + B ^ 2)| ≤ 40 * u ^ 3 := by
    have halg1 : (A ^ 2 - B ^ 2) - 4 * u * (A ^ 2 + B ^ 2) =
        -32 * u ^ 3 + (2 - 4 * u - 16 * u ^ 2) * T3 - (2 + 4 * u - 16 * u ^ 2) * T2 +
          (1 - 4 * u) * T3 ^ 2 - (1 + 4 * u) * T2 ^ 2 := by
      rw [hA_split, hB_split]; ring
    rw [halg1]
    have hT3_abs : |T3| ≤ 4 * u ^ 3 := by rw [abs_of_nonneg hT3_nn]; linarith
    have hT2_abs3 : |T2| ≤ 4 * u ^ 3 := by linarith
    have hT3_sq : |T3 ^ 2| ≤ u ^ 3 := by
      rw [abs_of_nonneg (sq_nonneg T3)]
      calc T3 ^ 2 = T3 * T3 := sq T3
        _ ≤ (4 * (1 / 1000)) * (4 * u ^ 3) := mul_le_mul (by linarith) (by linarith) hT3_nn (by norm_num)
        _ ≤ u ^ 3 := by linarith
    have hT2_sq : |T2 ^ 2| ≤ u ^ 3 := by
      rw [abs_of_nonneg (sq_nonneg T2), ← sq_abs]
      calc |T2| ^ 2 = |T2| * |T2| := sq _
        _ ≤ (4 * (1 / 1000)) * (4 * u ^ 3) := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by norm_num)
        _ ≤ u ^ 3 := by linarith
    have hc1' : |2 - 4 * u - 16 * u ^ 2| ≤ 2 := by
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hu2_le : u ^ 2 ≤ 1 / 1000 := by
        calc u ^ 2 = u * u := sq u
          _ ≤ (1 / 1000) * 1 := mul_le_mul hu_le (by linarith) hu_pos.le (by norm_num)
          _ = 1 / 1000 := mul_one _
      rw [abs_le]; constructor <;> linarith
    have hc2' : |2 + 4 * u - 16 * u ^ 2| ≤ 3 := by
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hu2_le : u ^ 2 ≤ 1 / 1000 := by
        calc u ^ 2 = u * u := sq u
          _ ≤ (1 / 1000) * 1 := mul_le_mul hu_le (by linarith) hu_pos.le (by norm_num)
          _ = 1 / 1000 := mul_one _
      rw [abs_le]; constructor <;> linarith
    have hc3' : |1 - 4 * u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hc4' : |1 + 4 * u| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hb3 : |(1 - 4 * u) * T3 ^ 2| ≤ u ^ 3 := by
      rw [abs_mul]
      calc |1 - 4 * u| * |T3 ^ 2| ≤ 1 * u ^ 3 := mul_le_mul hc3' hT3_sq (abs_nonneg _) zero_le_one
        _ = u ^ 3 := one_mul _
    have hb4 : |(1 + 4 * u) * T2 ^ 2| ≤ 2 * u ^ 3 := by
      rw [abs_mul]; exact mul_le_mul hc4' hT2_sq (abs_nonneg _) (by norm_num)
    have h4u4 : 4 * u ^ 4 ≤ u ^ 3 := by
      calc 4 * u ^ 4 = (4 * u) * u ^ 3 := by ring
        _ ≤ 1 * u ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hu3_nn
        _ = u ^ 3 := one_mul _
    have hT3_tiny : |T3| ≤ u ^ 3 := by rw [abs_of_nonneg hT3_nn]; linarith
    have hT2_tiny : |T2| ≤ u ^ 3 := by linarith
    have hb1' : |(2 - 4 * u - 16 * u ^ 2) * T3| ≤ 2 * u ^ 3 := by
      rw [abs_mul]; exact mul_le_mul hc1' hT3_tiny (abs_nonneg _) (by norm_num)
    have hb2' : |(2 + 4 * u - 16 * u ^ 2) * T2| ≤ 3 * u ^ 3 := by
      rw [abs_mul]; exact mul_le_mul hc2' hT2_tiny (abs_nonneg _) (by norm_num)
    rw [abs_le]
    have h1a := abs_le.mp hb1'
    have h2a := abs_le.mp hb2'
    have h3a := abs_le.mp hb3
    have h4a := abs_le.mp hb4
    constructor <;> linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h3 : Real.exp (-3 * Real.pi ^ 2 * σ ^ 2) = u ^ 3 := by
    dsimp only [u, c]; rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 : Real.exp (-Real.pi ^ 2 * σ ^ 2) = u := by dsimp only [u, c]; congr 1; ring
  rw [h3, h1, hw_eq]
  have halg : A ^ 2 / (A ^ 2 + B ^ 2) - 1 / 2 - 2 * u =
      ((A ^ 2 - B ^ 2) - 4 * u * (A ^ 2 + B ^ 2)) / (2 * (A ^ 2 + B ^ 2)) := by
    field_simp [(by linarith : A ^ 2 + B ^ 2 ≠ 0)]; ring
  rw [halg, abs_div, abs_of_pos (by linarith : 0 < 2 * (A ^ 2 + B ^ 2))]
  rw [div_le_iff₀ (by linarith : 0 < 2 * (A ^ 2 + B ^ 2))]
  calc |A ^ 2 - B ^ 2 - 4 * u * (A ^ 2 + B ^ 2)| ≤ 40 * u ^ 3 := hnum
    _ = 20 * u ^ 3 * 2 := by ring
    _ ≤ 20 * u ^ 3 * (2 * (A ^ 2 + B ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

set_option maxHeartbeats 400000 in
/-- **Theorem 7(a) deficit asymptotic** (eq. (16), second part):
    `½ ln 2 - (H(G_σ * G_σ) - H(G_σ)) = 4 e^{-2π²σ²}(1 + O(e^{-2π²σ²}))` as `σ → ∞`. -/
theorem discreteGaussian_deficit_asymptotic :
    (fun σ : ℝ => (1 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * binEnt (dgWeight σ) -
        4 * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2)) =O[atTop]
      (fun σ : ℝ => Real.exp (-4 * Real.pi ^ 2 * σ ^ 2)) := by
  have hw := (Asymptotics.isBigO_iff.mp dgWeight_asymptotic)
  rcases hw with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨M, hM⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * |C| + C ^ 2 + 400, Filter.eventually_atTop.mpr ⟨max M (max (10 / Real.pi) (|C| + 1)), fun σ hσ => ?_⟩⟩
  have hσM : M ≤ σ := le_trans (le_max_left _ _) hσ
  have hσ10 : 10 / Real.pi ≤ σ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hσ
  have hσC : |C| + 1 ≤ σ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hσ
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ10
  have hpiσ : 10 ≤ Real.pi * σ := by
    have h := mul_le_mul_of_nonneg_left hσ10 Real.pi_pos.le
    rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  set u := Real.exp (-Real.pi ^ 2 * σ ^ 2)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 1 / 1000 := by
    have hc10 : (10 : ℝ) ≤ Real.pi ^ 2 * σ ^ 2 := by
      have : Real.pi ^ 2 * σ ^ 2 = (Real.pi * σ) ^ 2 := by ring
      rw [this]; nlinarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he10 : (1000 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he2 10
      rw [← Real.exp_nat_mul] at h1; norm_num at h1 ⊢; linarith
    have h2 : Real.exp (-Real.pi ^ 2 * σ ^ 2) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg (10 : ℝ)] at h2
    have h3 : (Real.exp 10)⁻¹ ≤ (1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he10
    have h4 : (1000 : ℝ)⁻¹ = 1 / 1000 := by norm_num
    change Real.exp (-Real.pi ^ 2 * σ ^ 2) ≤ 1 / 1000
    linarith
  have hMσ := hM σ hσM
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hMσ
  have h3 : Real.exp (-3 * Real.pi ^ 2 * σ ^ 2) = u ^ 3 := by
    dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2) = u ^ 2 := by
    dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (-4 * Real.pi ^ 2 * σ ^ 2) = u ^ 4 := by
    dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h3] at hMσ
  set ε := dgWeight σ - 1 / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [dgWeight_gt_half hσ_pos]
  have hε_err : |ε - 2 * u| ≤ |C| * u ^ 3 := by
    have hle : C * u ^ 3 ≤ |C| * u ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    exact le_trans hMσ hle
  -- Check `|C| * u ≤ 1 / 100`: `exp(π² σ²) ≥ exp(10) * (1 + π² σ² - 10) ≥ 1000 * σ ≥ 100 σ`!
  have hCu_le : |C| * u ≤ 1 / 100 := by
    have h1 : σ * u ≤ 1 / 100 := by
      have he10 : (1000 : ℝ) ≤ Real.exp 10 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he2 10
        rw [← Real.exp_nat_mul] at h1'; norm_num at h1' ⊢; linarith
      have hlin : 1 + (Real.pi ^ 2 * σ ^ 2 - 10) ≤ Real.exp (Real.pi ^ 2 * σ ^ 2 - 10) := by
        linarith [Real.add_one_le_exp (Real.pi ^ 2 * σ ^ 2 - 10)]
      have hmul := mul_le_mul hlin he10 (by norm_num) (Real.exp_pos _).le
      rw [← Real.exp_add] at hmul
      have hsum : Real.pi ^ 2 * σ ^ 2 - 10 + 10 = Real.pi ^ 2 * σ ^ 2 := by ring
      rw [hsum] at hmul
      have hsq : Real.pi ^ 2 * σ ^ 2 = (Real.pi * σ) ^ 2 := by ring
      have h100 : 100 * σ ≤ Real.exp (Real.pi ^ 2 * σ ^ 2) := by
        have hge : 10 * Real.pi * σ ≤ Real.pi ^ 2 * σ ^ 2 := by nlinarith
        have hσge : σ ≤ Real.pi ^ 2 * σ ^ 2 - 9 := by
          -- `π σ ≥ 10` and `π ≥ 1`? Even simpler: `Real.pi ^ 2 * σ ^ 2 ≥ 100`, and `Real.pi * σ ≥ 10`!
          -- Wait: if `σ ≤ 10`, `σ ≤ 10 ≤ 91 ≤ (π σ)^2 - 9`; if `σ > 10`, `(π σ)^2 ≥ 10 π σ ≥ 10 σ`? No, we need `π ≥ 1` (`Real.pi_gt_d2` or `2 < Real.pi`!).
          -- `Real.two_le_pi` is in `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`!
          have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
          nlinarith
        nlinarith
      have hu_inv : u = (Real.exp (Real.pi ^ 2 * σ ^ 2))⁻¹ := by
        dsimp only [u]; rw [← Real.exp_neg]; congr 1; ring
      rw [hu_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    nlinarith
  have h2ε_le : |2 * ε| ≤ 1 / 2 := by
    rw [abs_of_pos (by linarith)]
    have h1 : ε ≤ 2 * u + |C| * u ^ 3 := by linarith [(abs_le.mp hε_err).2]
    nlinarith [sq_nonneg u]
  -- Apply `binEnt_taylor_bounds` to `t = 2ε`!
  have htay := binEnt_taylor_bounds h2ε_le
  have hident : (1 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * binEnt (dgWeight σ) =
      (1 / 4 : ℝ) * ((1 + 2 * ε) * Real.log (1 + 2 * ε) + (1 - 2 * ε) * Real.log (1 - 2 * ε)) := by
    have hw_eq : dgWeight σ = 1 / 2 + ε := by dsimp only [ε]; ring
    have hw0 : 0 < dgWeight σ := by linarith [dgWeight_gt_half hσ_pos]
    have hw1 : dgWeight σ < 1 := dgWeight_lt_one hσ_pos
    unfold binEnt entTerm
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hw0)),
        ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (by linarith : 0 < 1 - dgWeight σ)))]
    rw [hw_eq]
    have h1 : (1 / 2 + ε) = (1 + 2 * ε) / 2 := by ring
    have h2' : (1 - (1 / 2 + ε)) = (1 - 2 * ε) / 2 := by ring
    rw [h2', h1, Real.log_div (by linarith : 1 + 2 * ε ≠ 0) two_ne_zero,
        Real.log_div (by linarith : 1 - 2 * ε ≠ 0) two_ne_zero]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), h2, h4, hident]
  have hlo : ε ^ 2 ≤ (1 / 4 : ℝ) * ((1 + 2 * ε) * Real.log (1 + 2 * ε) + (1 - 2 * ε) * Real.log (1 - 2 * ε)) := by
    linarith [htay.1]
  have hhi : (1 / 4 : ℝ) * ((1 + 2 * ε) * Real.log (1 + 2 * ε) + (1 - 2 * ε) * Real.log (1 - 2 * ε)) ≤ ε ^ 2 + 4 * ε ^ 4 := by
    linarith [htay.2]
  have hε_sq : |ε ^ 2 - 4 * u ^ 2| ≤ (4 * |C| + C ^ 2) * u ^ 4 := by
    have h1 : ε ^ 2 - 4 * u ^ 2 = (ε - 2 * u) * (4 * u + (ε - 2 * u)) := by ring
    rw [h1, abs_mul]
    have h2' : |4 * u + (ε - 2 * u)| ≤ 4 * u + |C| * u ^ 3 := by
      calc |4 * u + (ε - 2 * u)| ≤ |4 * u| + |ε - 2 * u| := abs_add_le _ _
        _ ≤ 4 * u + |C| * u ^ 3 := by rw [abs_of_pos (by linarith)]; linarith
    have hCsq : |C| * |C| = C ^ 2 := by rw [← sq, sq_abs]
    calc |ε - 2 * u| * |4 * u + (ε - 2 * u)|
        ≤ (|C| * u ^ 3) * (4 * u + |C| * u ^ 3) :=
          mul_le_mul hε_err h2' (abs_nonneg _) (by positivity)
      _ = (4 * |C| + C ^ 2 * u ^ 2) * u ^ 4 := by
          have hmul : |C| * u ^ 3 * (4 * u + |C| * u ^ 3) = 4 * |C| * u ^ 4 + (|C| * |C|) * u ^ 2 * u ^ 4 := by ring
          rw [hmul, hCsq]; ring
      _ ≤ (4 * |C| + C ^ 2) * u ^ 4 := by
          have hu2_le : u ^ 2 ≤ 1 := by nlinarith
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (pow_nonneg hu_pos.le 4)
  have hε4 : 4 * ε ^ 4 ≤ 400 * u ^ 4 := by
    have h1 : ε ≤ 3 * u := by
      have := (abs_le.mp hε_err).2
      have hCu2 : |C| * u ^ 3 ≤ u := by
        have hu2 : u ^ 2 ≤ u := by
          calc u ^ 2 = u * u := sq u
            _ ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu_pos.le
            _ = u := mul_one u
        calc |C| * u ^ 3 = (|C| * u) * u ^ 2 := by ring
          _ ≤ (1 / 100) * u := mul_le_mul hCu_le hu2 (sq_nonneg u) (by norm_num)
          _ ≤ u := by linarith
      linarith
    have h2' : ε ^ 4 ≤ (3 * u) ^ 4 := pow_le_pow_left₀ hε_pos.le h1 4
    have h3' : (3 * u) ^ 4 = 81 * u ^ 4 := by ring
    have hu4_nn : 0 ≤ u ^ 4 := pow_nonneg hu_pos.le 4
    linarith
  rw [abs_le]
  have hlo2 : -(4 * |C| + C ^ 2) * u ^ 4 ≤ ε ^ 2 - 4 * u ^ 2 := by linarith [(abs_le.mp hε_sq).1]
  have hhi2 : ε ^ 2 - 4 * u ^ 2 ≤ (4 * |C| + C ^ 2) * u ^ 4 := (abs_le.mp hε_sq).2
  have hu4_nn : 0 ≤ u ^ 4 := pow_nonneg hu_pos.le 4
  constructor <;> linarith

end DiscreteGaussianAsymptotics

end DiscreteGaussianPMFs

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
