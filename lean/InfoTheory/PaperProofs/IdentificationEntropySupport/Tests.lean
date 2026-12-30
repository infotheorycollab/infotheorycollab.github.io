import InfoTheory.PaperProofs.IdentificationEntropySupport.Regularization
import InfoTheory.PaperProofs.IdentificationEntropySupport.TreeExtraction
import InfoTheory.PaperProofs.IdentificationEntropySupport.BudgetAllocation

/-!
# Multiscale Tests and Proof of Theorem 1 (Section V)

Formalizes Section V of `main.tex`:
1. Elementary exponential inequality `exp t ≤ 1 + t + t²` for `|t| ≤ 1`, and Bernstein tail bounds
   for both classical product measures (`Measure.pi`) and finite product distributions.
2. Quantum noncommuting spectral cutoff `Q = 1_{[0, √ε]}(∑_j (I - P_j))` with target miss
   `≤ J √ε` and rival false acceptance `≤ (√ε + ε^{1/4})² ≤ 4 √ε`.
3. Assembly of **Theorem 1** (`thm:sandwich`) for both classical (ordinary measurable sets) and
   quantum channels, in both the cost-constrained and unconstrained models, for both fixed
   tolerances and exponential tolerances `exp(-s)` (`s ≥ 1`).
-/

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section BernsteinTail

/-- Elementary MGF bound: `exp t ≤ 1 + t + t²` for `|t| ≤ 1`. -/
lemma exp_le_one_add_add_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have h := Real.exp_bound ht (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
  have hle := (abs_sub_le_iff.mp h).1
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac, sq_abs] at hle
  nlinarith [sq_nonneg t]

private lemma finset_prod_le_prod_nn {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

/-- Finite-product Bernstein tail bound (used for the quantum local-observable sum `T_j` in its
product eigenbasis):
given probability distributions `p i` on `Fin d` and centered variables `Z i` bounded by `b > 0`
with total variance `∑ i, ∑ k, p i k * (Z i k)² ≤ V` (`V > 0`), for any `δ > 0`:
`∑_{k : Fin n → Fin d, δ ≤ ∑ i, Z i (k i)} ∏ i, p i (k i) ≤ exp (-min (δ² / (4 V)) (δ / (2 b)))`. -/
lemma finite_prod_bernstein_tail {n d : ℕ} (p : Fin n → Fin d → ℝ)
    (hp0 : ∀ i k, 0 ≤ p i k) (hp1 : ∀ i, ∑ k : Fin d, p i k = 1)
    (Z : Fin n → Fin d → ℝ) {b V δ : ℝ} (hb : 0 < b) (hV : 0 < V) (hδ : 0 < δ)
    (hZ_bd : ∀ i k, |Z i k| ≤ b)
    (hZ_mean : ∀ i, ∑ k : Fin d, p i k * Z i k = 0)
    (hZ_var : ∑ i : Fin n, ∑ k : Fin d, p i k * Z i k ^ 2 ≤ V) :
    ∑ k ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun k => δ ≤ ∑ i : Fin n, Z i (k i)),
      (∏ i : Fin n, p i (k i)) ≤
    Real.exp (-min (δ ^ 2 / (4 * V)) (δ / (2 * b))) := by
  set u : ℝ := min (1 / b) (δ / (2 * V))
  have hu_pos : 0 < u := lt_min (by positivity) (by positivity)
  have hub : u * b ≤ 1 := by
    have h1 : u ≤ 1 / b := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hb.le
    rwa [one_div_mul_cancel hb.ne'] at h2
  -- Coordinate MGF bound: `∑_k p i k * exp (u * Z i k) ≤ exp (u² * Var_i)`.
  have hmgf_coord : ∀ i : Fin n,
      ∑ k : Fin d, p i k * Real.exp (u * Z i k) ≤
        Real.exp (u ^ 2 * ∑ k : Fin d, p i k * Z i k ^ 2) := by
    intro i
    have hpt : ∀ k : Fin d, p i k * Real.exp (u * Z i k) ≤
        p i k * (1 + u * Z i k + (u * Z i k) ^ 2) := by
      intro k
      refine mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq ?_) (hp0 i k)
      rw [abs_mul, abs_of_pos hu_pos]
      exact le_trans (mul_le_mul_of_nonneg_left (hZ_bd i k) hu_pos.le) hub
    calc
      ∑ k : Fin d, p i k * Real.exp (u * Z i k)
        ≤ ∑ k : Fin d, p i k * (1 + u * Z i k + (u * Z i k) ^ 2) := Finset.sum_le_sum fun k _ => hpt k
      _ = (∑ k : Fin d, p i k) + u * (∑ k : Fin d, p i k * Z i k) +
            u ^ 2 * (∑ k : Fin d, p i k * Z i k ^ 2) := by
            have h1 : ∀ k : Fin d, p i k * (1 + u * Z i k + (u * Z i k) ^ 2) =
                p i k + u * (p i k * Z i k) + u ^ 2 * (p i k * Z i k ^ 2) := fun k => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 + u ^ 2 * (∑ k : Fin d, p i k * Z i k ^ 2) := by rw [hp1 i, hZ_mean i, mul_zero, add_zero]
      _ ≤ Real.exp (u ^ 2 * ∑ k : Fin d, p i k * Z i k ^ 2) := by
            linarith [Real.add_one_le_exp (u ^ 2 * ∑ k : Fin d, p i k * Z i k ^ 2)]
  -- Product MGF bound.
  have hmgf_prod :
      ∑ k : Fin n → Fin d, (∏ i : Fin n, p i (k i)) * Real.exp (u * ∑ i : Fin n, Z i (k i)) ≤
        Real.exp (u ^ 2 * V) := by
    have hfac : ∀ k : Fin n → Fin d,
        (∏ i : Fin n, p i (k i)) * Real.exp (u * ∑ i : Fin n, Z i (k i)) =
        ∏ i : Fin n, (p i (k i) * Real.exp (u * Z i (k i))) := by
      intro k
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun i k => p i k * Real.exp (u * Z i k))]
    calc
      ∏ i : Fin n, ∑ k : Fin d, p i k * Real.exp (u * Z i k)
        ≤ ∏ i : Fin n, Real.exp (u ^ 2 * ∑ k : Fin d, p i k * Z i k ^ 2) :=
            finset_prod_le_prod_nn Finset.univ
              (fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (hp0 i k) (Real.exp_pos _).le)
              (fun i _ => hmgf_coord i)
      _ = Real.exp (∑ i : Fin n, u ^ 2 * ∑ k : Fin d, p i k * Z i k ^ 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (u ^ 2 * ∑ i : Fin n, ∑ k : Fin d, p i k * Z i k ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (u ^ 2 * V) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ_var (sq_nonneg u))
  -- Markov's inequality.
  have hmarkov :
      Real.exp (u * δ) *
        ∑ k ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun k => δ ≤ ∑ i : Fin n, Z i (k i)),
          (∏ i : Fin n, p i (k i)) ≤ Real.exp (u ^ 2 * V) := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun k => δ ≤ ∑ i : Fin n, Z i (k i)),
          Real.exp (u * δ) * ∏ i : Fin n, p i (k i)
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun k => δ ≤ ∑ i : Fin n, Z i (k i)),
            (∏ i : Fin n, p i (k i)) * Real.exp (u * ∑ i : Fin n, Z i (k i)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hk).2 hu_pos.le))
              (Finset.prod_nonneg fun i _ => hp0 i (k i))
      _ ≤ ∑ k : Fin n → Fin d, (∏ i : Fin n, p i (k i)) * Real.exp (u * ∑ i : Fin n, Z i (k i)) :=
            Finset.sum_le_univ_sum_of_nonneg fun k =>
              mul_nonneg (Finset.prod_nonneg fun i _ => hp0 i (k i)) (Real.exp_pos _).le
      _ ≤ Real.exp (u ^ 2 * V) := hmgf_prod
  -- Exponent bound: `-u * δ + u² * V ≤ -u * δ / 2 = -min (δ² / (4 V)) (δ / (2 b))`.
  have hexp_le : u ^ 2 * V - u * δ ≤ -min (δ ^ 2 / (4 * V)) (δ / (2 * b)) := by
    have huV : u * V ≤ δ / 2 := by
      have h1 : u ≤ δ / (2 * V) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hV.le
      have h3 : δ / (2 * V) * V = δ / 2 := by field_simp [hV.ne']
      linarith
    have h1 : u ^ 2 * V - u * δ ≤ -u * δ / 2 := by nlinarith
    have h2 : min (δ ^ 2 / (4 * V)) (δ / (2 * b)) ≤ u * δ / 2 := by
      rw [min_le_iff]
      rcases le_total (1 / b) (δ / (2 * V)) with hle | hle
      · right
        have hu_eq : u = 1 / b := min_eq_left hle
        rw [hu_eq]; field_simp [hb.ne']; exact le_rfl
      · left
        have hu_eq : u = δ / (2 * V) := min_eq_right hle
        rw [hu_eq]; field_simp [hV.ne']; ring_nf; exact le_rfl
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-u * δ)).le
  rw [← mul_assoc, ← Real.exp_add, show -u * δ + u * δ = 0 by ring, Real.exp_zero, one_mul,
    ← Real.exp_add] at hdiv
  exact le_trans hdiv (Real.exp_le_exp.mpr (by linarith))

/-- Classical Bernstein tail bound on `Measure.pi`:
for independent probability measures `μ i` on `Ω` and centered measurable variables `Z i` bounded
by `b > 0` with total variance `∑ i, ∫ (Z i)² d(μ i) ≤ V` (`V > 0`), for any `δ > 0`:
`((Measure.pi μ) {ω | δ ≤ ∑ i, Z i (ω i)}).toReal ≤ exp (-min (δ² / (4 V)) (δ / (2 b)))`. -/
lemma classical_bernstein_tail {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : Fin n → Ω → ℝ) (hZm : ∀ i, Measurable (Z i))
    {b V δ : ℝ} (hb : 0 < b) (hV : 0 < V) (hδ : 0 < δ)
    (hZ_bd : ∀ i ω, |Z i ω| ≤ b)
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂(μ i) = 0)
    (hZ_var : ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂(μ i) ≤ V) :
    ((Measure.pi μ) {ω : Fin n → Ω | δ ≤ ∑ i : Fin n, Z i (ω i)}).toReal ≤
      Real.exp (-min (δ ^ 2 / (4 * V)) (δ / (2 * b))) := by
  set u : ℝ := min (1 / b) (δ / (2 * V))
  have hu_pos : 0 < u := lt_min (by positivity) (by positivity)
  have hub : u * b ≤ 1 := by
    have h1 : u ≤ 1 / b := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hb.le
    rwa [one_div_mul_cancel hb.ne'] at h2
  -- Coordinate MGF bound.
  have hmgf_coord : ∀ i : Fin n,
      ∫ ω, Real.exp (u * Z i ω) ∂(μ i) ≤ Real.exp (u ^ 2 * ∫ ω, Z i ω ^ 2 ∂(μ i)) := by
    intro i
    have hZ_int : Integrable (Z i) (μ i) :=
      (integrable_const b).mono' (hZm i).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hZ_bd i ω)
    have hZ2_int : Integrable (fun ω => Z i ω ^ 2) (μ i) :=
      (integrable_const (b ^ 2)).mono' ((hZm i).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bd i ω) 2)
    have hexp_int : Integrable (fun ω => Real.exp (u * Z i ω)) (μ i) :=
      (integrable_const (Real.exp 1)).mono' ((measurable_const.mul (hZm i)).exp).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          have h1 : |u * Z i ω| ≤ 1 := by
            rw [abs_mul, abs_of_pos hu_pos]
            exact le_trans (mul_le_mul_of_nonneg_left (hZ_bd i ω) hu_pos.le) hub
          exact le_trans (le_abs_self _) h1)
    have hrhs_int : Integrable (fun ω => (1 + u * Z i ω) + u ^ 2 * Z i ω ^ 2) (μ i) :=
      ((integrable_const (1 : ℝ)).add (hZ_int.const_mul u)).add (hZ2_int.const_mul (u ^ 2))
    have hle : ∫ ω, Real.exp (u * Z i ω) ∂(μ i) ≤
        ∫ ω, ((1 + u * Z i ω) + u ^ 2 * Z i ω ^ 2) ∂(μ i) :=
      integral_mono hexp_int hrhs_int fun ω => by
        have h1 : |u * Z i ω| ≤ 1 := by
          rw [abs_mul, abs_of_pos hu_pos]
          exact le_trans (mul_le_mul_of_nonneg_left (hZ_bd i ω) hu_pos.le) hub
        have h2 := exp_le_one_add_add_sq h1
        linarith [show (u * Z i ω) ^ 2 = u ^ 2 * Z i ω ^ 2 by ring]
    have hadd1 : ∫ ω, ((1 + u * Z i ω) + u ^ 2 * Z i ω ^ 2) ∂(μ i) =
        (∫ ω, (1 + u * Z i ω) ∂(μ i)) + ∫ ω, u ^ 2 * Z i ω ^ 2 ∂(μ i) :=
      integral_add ((integrable_const (1 : ℝ)).add (hZ_int.const_mul u)) (hZ2_int.const_mul (u ^ 2))
    have hadd2 : ∫ ω, (1 + u * Z i ω) ∂(μ i) = (∫ _ : Ω, (1 : ℝ) ∂(μ i)) + ∫ ω, u * Z i ω ∂(μ i) :=
      integral_add (integrable_const (1 : ℝ)) (hZ_int.const_mul u)
    rw [hadd1, hadd2, integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
      ENNReal.toReal_one, integral_const_mul, hZ_mean i, mul_zero, add_zero, integral_const_mul] at hle
    exact le_trans hle (by linarith [Real.add_one_le_exp (u ^ 2 * ∫ ω, Z i ω ^ 2 ∂(μ i))])
  -- Product MGF bound via `integral_fintype_prod_eq_prod`.
  have hmgf_prod :
      ∫ ω, Real.exp (u * ∑ i : Fin n, Z i (ω i)) ∂(Measure.pi μ) ≤ Real.exp (u ^ 2 * V) := by
    have hfun : (fun ω : Fin n → Ω => Real.exp (u * ∑ i : Fin n, Z i (ω i))) =
        fun ω => ∏ i : Fin n, Real.exp (u * Z i (ω i)) := by
      funext ω; rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun, integral_fintype_prod_eq_prod (fun i x => Real.exp (u * Z i x))]
    calc
      ∏ i : Fin n, ∫ x, Real.exp (u * Z i x) ∂(μ i)
        ≤ ∏ i : Fin n, Real.exp (u ^ 2 * ∫ x, Z i x ^ 2 ∂(μ i)) :=
            finset_prod_le_prod_nn Finset.univ
              (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
              (fun i _ => hmgf_coord i)
      _ = Real.exp (∑ i : Fin n, u ^ 2 * ∫ x, Z i x ^ 2 ∂(μ i)) := (Real.exp_sum _ _).symm
      _ = Real.exp (u ^ 2 * ∑ i : Fin n, ∫ x, Z i x ^ 2 ∂(μ i)) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (u ^ 2 * V) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ_var (sq_nonneg u))
  -- Markov's inequality on `E = {ω | δ ≤ ∑ i, Z i (ω i)}`.
  set E : Set (Fin n → Ω) := {ω : Fin n → Ω | δ ≤ ∑ i : Fin n, Z i (ω i)}
  have hEm : MeasurableSet E :=
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ => (hZm i).comp (measurable_pi_apply i))
  have hexp_prod_int : Integrable (fun ω : Fin n → Ω => Real.exp (u * ∑ i : Fin n, Z i (ω i))) (Measure.pi μ) :=
    (integrable_const (Real.exp (n : ℝ))).mono'
      ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (hZm i).comp (measurable_pi_apply i))).exp).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc
          u * ∑ i : Fin n, Z i (ω i) = ∑ i : Fin n, u * Z i (ω i) := Finset.mul_sum _ _ _
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                have h1 : |u * Z i (ω i)| ≤ 1 := by
                  rw [abs_mul, abs_of_pos hu_pos]
                  exact le_trans (mul_le_mul_of_nonneg_left (hZ_bd i (ω i)) hu_pos.le) hub
                exact le_trans (le_abs_self _) h1
          _ = (n : ℝ) := by simp)
  have hmarkov : Real.exp (u * δ) * ((Measure.pi μ) E).toReal ≤ Real.exp (u ^ 2 * V) := by
    have hind : ∫ ω, E.indicator (fun _ => Real.exp (u * δ)) ω ∂(Measure.pi μ) ≤
        ∫ ω, Real.exp (u * ∑ i : Fin n, Z i (ω i)) ∂(Measure.pi μ) := by
      refine integral_mono ((integrable_const _).indicator hEm) hexp_prod_int fun ω => ?_
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hu_pos.le)
      · rw [Set.indicator_of_notMem hω]
        exact (Real.exp_pos _).le
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm, Measure.real] at hind
    exact le_trans hind hmgf_prod
  have hexp_le : u ^ 2 * V - u * δ ≤ -min (δ ^ 2 / (4 * V)) (δ / (2 * b)) := by
    have huV : u * V ≤ δ / 2 := by
      have h1 : u ≤ δ / (2 * V) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hV.le
      have h3 : δ / (2 * V) * V = δ / 2 := by field_simp [hV.ne']
      linarith
    have h1 : u ^ 2 * V - u * δ ≤ -u * δ / 2 := by nlinarith
    have h2 : min (δ ^ 2 / (4 * V)) (δ / (2 * b)) ≤ u * δ / 2 := by
      rw [min_le_iff]
      rcases le_total (1 / b) (δ / (2 * V)) with hle | hle
      · right
        have hu_eq : u = 1 / b := min_eq_left hle
        rw [hu_eq]; field_simp [hb.ne']; exact le_rfl
      · left
        have hu_eq : u = δ / (2 * V) := min_eq_right hle
        rw [hu_eq]; field_simp [hV.ne']; ring_nf; exact le_rfl
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-u * δ)).le
  rw [← mul_assoc, ← Real.exp_add, show -u * δ + u * δ = 0 by ring, Real.exp_zero, one_mul,
    ← Real.exp_add] at hdiv
  exact le_trans hdiv (Real.exp_le_exp.mpr (by linarith))

end BernsteinTail

section QuantumSpectralCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operator-norm symmetry for PSD bounds: if `B Bᴴ ≤ c I` (with `c ≥ 0`), then `Bᴴ B ≤ c I`. -/
lemma posSemidef_sub_conjTranspose_mul_of_mul_conjTranspose
    (B : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hBB : ((c : ℂ) • (1 : Matrix ι ι ℂ) - B * Bᴴ).PosSemidef) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) - Bᴴ * B).PosSemidef := by
  have hBhB_psd : (Bᴴ * B).PosSemidef := by
    simpa using Matrix.PosSemidef.one.conjTranspose_mul_mul_same B
  set hH := hBhB_psd.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  -- Show every eigenvalue `μ = hH.eigenvalues i` satisfies `μ ≤ c`.
  have heig_le : ∀ i : ι, hH.eigenvalues i ≤ c := by
    intro i
    set μ := hH.eigenvalues i
    have hμ0 : 0 ≤ μ := hBhB_psd.eigenvalues_nonneg i
    by_cases hμz : μ = 0
    · linarith
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
    set v : ι → ℂ := fun k => hH.eigenvectorBasis i k
    have hv_eig : (Bᴴ * B).mulVec v = (μ : ℂ) • v := hH.mulVec_eigenvectorBasis i
    have hvv : dotProduct (star v) v = 1 := by
      have h1 := hH.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)] at hsq
      simp only [dotProduct, Pi.star_apply]
      have hsum : ∑ k : ι, star (v k) * v k = ∑ k : ι, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, ← Complex.ofReal_sum]
      simpa [v] using congrArg (fun r : ℝ => (r : ℂ)) hsq
    have hdot_adj : ∀ (A : Matrix ι ι ℂ) (u : ι → ℂ),
        dotProduct (star (A.mulVec u)) (A.mulVec u) = dotProduct (star u) ((Aᴴ * A).mulVec u) := by
      intro A u
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    set w : ι → ℂ := B.mulVec v
    have hww : dotProduct (star w) w = (μ : ℂ) := by
      rw [hdot_adj B v, hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    have hwBBw : dotProduct (star w) ((B * Bᴴ).mulVec w) = ((μ ^ 2 : ℝ) : ℂ) := by
      have hBw : (Bᴴ).mulVec w = (μ : ℂ) • v := by
        simp only [w, Matrix.mulVec_mulVec, hv_eig]
      have h1 : dotProduct (star w) ((B * Bᴴ).mulVec w) =
          dotProduct (star ((Bᴴ).mulVec w)) ((Bᴴ).mulVec w) := by
        have h := (hdot_adj Bᴴ w).symm
        rwa [Matrix.conjTranspose_conjTranspose] at h
      rw [h1, hBw, Pi.star_def]
      simp only [dotProduct, smul_eq_mul, Pi.smul_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have hsum : ∑ k : ι, (μ : ℂ) * (starRingEnd ℂ) (v k) * ((μ : ℂ) * v k) =
          ((μ ^ 2 : ℝ) : ℂ) * dotProduct (star v) v := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hsum, hvv, mul_one]
    have hq : 0 ≤ dotProduct (star w) (((c : ℂ) • (1 : Matrix ι ι ℂ) - B * Bᴴ).mulVec w) := by
      have hq' := hBB.2 (Finsupp.equivFunOnFinite.symm w)
      have heq_dot : dotProduct (star w) (((c : ℂ) • (1 : Matrix ι ι ℂ) - B * Bᴴ).mulVec w) =
          ∑ x, ∑ x_1, (starRingEnd ℂ) (w x) * (((c : ℂ) • (1 : Matrix ι ι ℂ) - B * Bᴴ) x x_1) * w x_1 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc, Complex.star_def]
      rw [heq_dot]
      simpa [Finsupp.sum_fintype, mul_assoc] using hq'
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, hww, hwBBw] at hq
    have hre := (Complex.le_def.mp hq).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hre
    nlinarith
  -- Diagonalize `c • 1 - Bᴴ * B` in `U`.
  have hdiag : (c : ℂ) • (1 : Matrix ι ι ℂ) - Bᴴ * B =
      U * Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose_gen hH]
    have hspec : Bᴴ * B = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ :=
      spectral_decomp_gen hH
    conv_lhs => rw [h1, hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag]
  have hd_psd : (Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast sub_nonneg.mpr (heig_le i)
  simpa [Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U

/-- Quantum spectral cutoff lemma (Section V, lines 183–194 of `main.tex`):
Given `J` Hermitian projections `P j` (`(P j).IsHermitian`, `P j * P j = P j`) and `ε ∈ (0, 1]`,
define `Q = 1_{[0, √ε]}(∑_j (I - P_j))`. Then `0 ≤ Q ≤ I`, and:
1. For any PSD `ρ`: `Re Tr(ρ (I - Q)) ≤ (1 / √ε) ∑_j Re Tr(ρ (I - P_j))`.
2. For any PSD `σ` with `Tr(σ) = 1` and any `j : Fin J`:
   `√(Re Tr(σ Q)) ≤ √(Re Tr(σ P_j)) + ε^{1/4}`. -/
theorem quantum_spectral_cutoff {J : ℕ} (P : Fin J → Matrix ι ι ℂ)
    (hPh : ∀ j, (P j).IsHermitian) (hPid : ∀ j, P j * P j = P j)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ Q : Matrix ι ι ℂ,
      Q.PosSemidef ∧ (1 - Q).PosSemidef ∧
      (∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef →
        (ρ * (1 - Q)).trace.re ≤ (1 / Real.sqrt ε) * ∑ j : Fin J, (ρ * (1 - P j)).trace.re) ∧
      (∀ (σ : Matrix ι ι ℂ), σ.PosSemidef → σ.trace = 1 → ∀ j : Fin J,
        Real.sqrt ((σ * Q).trace.re) ≤
          Real.sqrt ((σ * P j).trace.re) + Real.sqrt (Real.sqrt ε)) := by
  classical
  -- Each `I - P j` is a Hermitian projection, hence PSD.
  have h1P_herm : ∀ j, (1 - P j).IsHermitian := fun j => Matrix.IsHermitian.sub Matrix.isHermitian_one (hPh j)
  have h1P_id : ∀ j, (1 - P j) * (1 - P j) = 1 - P j := fun j => by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPid j]; abel
  have h1P_psd : ∀ j, (1 - P j).PosSemidef := fun j => by
    have heq : 1 - P j = (1 - P j) * (1 - P j)ᴴ := by rw [(h1P_herm j).eq, h1P_id j]
    have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same (1 - P j)
    rw [Matrix.mul_one] at h
    rwa [heq]
  have hP_psd : ∀ j, (P j).PosSemidef := fun j => by
    have heq : P j = P j * (P j)ᴴ := by rw [(hPh j).eq, hPid j]
    have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same (P j)
    rw [Matrix.mul_one] at h
    rwa [heq]
  set A : Matrix ι ι ℂ := ∑ j : Fin J, (1 - P j)
  have hA_psd : A.PosSemidef := by
    change (∑ j ∈ (Finset.univ : Finset (Fin J)), (1 - P j)).PosSemidef
    induction (Finset.univ : Finset (Fin J)) using Finset.cons_induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | cons j s hj ih => rw [Finset.sum_cons]; exact (h1P_psd j).add ih
  set hA := hA_psd.isHermitian
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  set evalA : ι → ℝ := hA.eigenvalues
  set ind : ι → ℝ := fun i => if evalA i ≤ Real.sqrt ε then 1 else 0
  set Q : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => (ind i : ℂ)) * Uᴴ
  have hQ_herm : Q.IsHermitian := by
    have hD : (Matrix.diagonal (fun i => (ind i : ℂ)))ᴴ = Matrix.diagonal (fun i => (ind i : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD, ← Matrix.mul_assoc]
  have hQ_id : Q * Q = Q := by
    calc
      U * Matrix.diagonal (fun i => (ind i : ℂ)) * Uᴴ * (U * Matrix.diagonal (fun i => (ind i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (ind i : ℂ)) * ((Uᴴ * U) * Matrix.diagonal (fun i => (ind i : ℂ)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (ind i : ℂ)) * Uᴴ := by
            rw [unitary_conjTranspose_mul hA, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; funext i; simp only [ind]; split_ifs <;> simp
  have hQ_psd : Q.PosSemidef := by
    have hd : (Matrix.diagonal (fun i => (ind i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; simp only [ind]; split_ifs <;> norm_num
    simpa [Q, Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
  have h1Q_diag : 1 - Q = U * Matrix.diagonal (fun i => ((1 - ind i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose_gen hA]
    conv_lhs => rw [h1]
    simp only [Q, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h1Q_psd : (1 - Q).PosSemidef := by
    rw [h1Q_diag]
    have hd : (Matrix.diagonal (fun i => ((1 - ind i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; simp only [ind]; split_ifs <;> norm_num
    simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
  have hsmul_in : ∀ (c : ℂ) (D : Matrix ι ι ℂ), c • (U * D * Uᴴ) = U * (c • D) * Uᴴ := fun c D => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  refine ⟨Q, hQ_psd, h1Q_psd, ?_, ?_⟩
  · -- Part 1: Markov's inequality `(1 / √ε) • A - (1 - Q) ≥ 0`.
    intro ρ hρ
    have hmarkov_psd : ((((1 / Real.sqrt ε : ℝ) : ℂ) • A) - (1 - Q)).PosSemidef := by
      have hdiag : (((1 / Real.sqrt ε : ℝ) : ℂ) • A) - (1 - Q) =
          U * Matrix.diagonal (fun i => ((evalA i / Real.sqrt ε - (1 - ind i) : ℝ) : ℂ)) * Uᴴ := by
        have hA_spec : A = U * Matrix.diagonal (fun i => (evalA i : ℂ)) * Uᴴ := spectral_decomp_gen hA
        rw [h1Q_diag, hA_spec, hsmul_in, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp [div_eq_inv_mul]
        · simp [hij]
      rw [hdiag]
      have hd : (Matrix.diagonal (fun i => ((evalA i / Real.sqrt ε - (1 - ind i) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        have hnn : 0 ≤ evalA i / Real.sqrt ε - (1 - ind i) := by
          simp only [ind]
          split_ifs with hle
          · have : 0 ≤ evalA i := hA_psd.eigenvalues_nonneg i
            have : 0 ≤ evalA i / Real.sqrt ε := div_nonneg this (Real.sqrt_nonneg ε)
            linarith
          · push_neg at hle
            have h1 : 1 ≤ evalA i / Real.sqrt ε := (one_le_div (Real.sqrt_pos.mpr hε0)).mpr hle.le
            linarith
        exact_mod_cast hnn
      simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
    have htr := trace_mul_le_of_posSemidef_sub hρ hmarkov_psd
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at htr
    have hsum_tr : (ρ * A).trace.re = ∑ j : Fin J, (ρ * (1 - P j)).trace.re := by
      simp only [A, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rwa [hsum_tr] at htr
  · -- Part 2: Rival false acceptance bound `√(Tr(σ Q)) ≤ √(Tr(σ P_j)) + √(√ε)`.
    intro σ hσ hσtr j
    set Sσ := posSemidefSqrt hσ
    have hSσ_herm : Sσᴴ = Sσ := (posSemidefSqrt_isHermitian hσ).eq
    have hSσ_sq : Sσ * Sσ = σ := posSemidefSqrt_mul_self hσ
    -- `hsNorm (Q * Sσ) = √(Re Tr(σ Q))`.
    have hnorm_Q : hsNorm (Q * Sσ) = Real.sqrt ((σ * Q).trace.re) := by
      unfold hsNorm
      have h1 : ((Q * Sσ)ᴴ * (Q * Sσ)).trace = (σ * Q).trace := by
        rw [Matrix.conjTranspose_mul, hSσ_herm, hQ_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q Sσ,
          hQ_id, Matrix.trace_mul_comm, Matrix.mul_assoc, hSσ_sq, Matrix.trace_mul_comm]
      rw [h1]
    -- Split `Q * Sσ = Q * P j * Sσ + Q * (1 - P j) * Sσ`.
    have hsplit : Q * Sσ = Q * P j * Sσ + Q * (1 - P j) * Sσ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, add_sub_cancel]
    have htri : hsNorm (Q * Sσ) ≤ hsNorm (Q * P j * Sσ) + hsNorm (Q * (1 - P j) * Sσ) := by
      rw [hsplit]; exact hsNorm_add_le _ _
    -- Term 1: `hsNorm (Q * P j * Sσ) ≤ √(Re Tr(σ P_j))`.
    have ht1 : hsNorm (Q * P j * Sσ) ≤ Real.sqrt ((σ * P j).trace.re) := by
      unfold hsNorm
      apply Real.sqrt_le_sqrt
      have h1 : ((Q * P j * Sσ)ᴴ * (Q * P j * Sσ)).trace = (Sσ * P j * Q * P j * Sσ).trace := by
        have heq : (Q * P j * Sσ)ᴴ * (Q * P j * Sσ) = Sσ * P j * Q * P j * Sσ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSσ_herm, (hPh j).eq, hQ_herm.eq]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Q (P j * Sσ), hQ_id]
        rw [heq]
      have h2 : (Sσ * P j * Q * P j * Sσ).trace = (σ * (P j * Q * P j)).trace := by
        rw [Matrix.mul_assoc Sσ, Matrix.mul_assoc Sσ, Matrix.mul_assoc Sσ, Matrix.trace_mul_comm,
          Matrix.mul_assoc _ Sσ Sσ, hSσ_sq, Matrix.trace_mul_comm]
      rw [h1, h2]
      have hdiff_psd : (P j - P j * Q * P j).PosSemidef := by
        have heq : P j - P j * Q * P j = P j * (1 - Q) * (P j)ᴴ := by
          rw [(hPh j).eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPid j]
        rw [heq]
        exact h1Q_psd.mul_mul_conjTranspose_same (P j)
      exact trace_mul_le_of_posSemidef_sub hσ hdiff_psd
    -- Term 2: `hsNorm (Q * (1 - P j) * Sσ) ≤ √(√ε)`.
    have ht2 : hsNorm (Q * (1 - P j) * Sσ) ≤ Real.sqrt (Real.sqrt ε) := by
      -- First show `√ε • I - Q * (1 - P j) * Q ≥ 0`.
      have hQ1PQ_le : (((Real.sqrt ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Q * (1 - P j) * Q).PosSemidef := by
        have hA_ge : (A - (1 - P j)).PosSemidef := by
          have hsum : A - (1 - P j) = ∑ k ∈ Finset.univ.erase j, (1 - P k) := by
            simp only [A]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            abel
          rw [hsum]
          induction (Finset.univ.erase j) using Finset.cons_induction with
          | empty => simpa using Matrix.PosSemidef.zero
          | cons k s hk ih => rw [Finset.sum_cons]; exact (h1P_psd k).add ih
        have hQAQ_ge : (Q * A * Q - Q * (1 - P j) * Q).PosSemidef := by
          have heq : Q * A * Q - Q * (1 - P j) * Q = Q * (A - (1 - P j)) * Qᴴ := by
            conv_rhs => rw [hQ_herm.eq, Matrix.mul_sub, Matrix.sub_mul]
          rw [heq]
          exact hA_ge.mul_mul_conjTranspose_same Q
        have hQAQ_le : (((Real.sqrt ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Q * A * Q).PosSemidef := by
          have hQAQ_diag : Q * A * Q = U * Matrix.diagonal (fun i => ((ind i * evalA i : ℝ) : ℂ)) * Uᴴ := by
            have hA_spec : A = U * Matrix.diagonal (fun i => (evalA i : ℂ)) * Uᴴ := spectral_decomp_gen hA
            rw [hA_spec]
            simp only [Q]
            have hUU := unitary_conjTranspose_mul hA
            calc
              U * Matrix.diagonal (fun i => (ind i : ℂ)) * Uᴴ *
                (U * Matrix.diagonal (fun i => (evalA i : ℂ)) * Uᴴ) *
                (U * Matrix.diagonal (fun i => (ind i : ℂ)) * Uᴴ)
                = U * (Matrix.diagonal (fun i => (ind i : ℂ)) * ((Uᴴ * U) *
                    (Matrix.diagonal (fun i => (evalA i : ℂ)) * ((Uᴴ * U) *
                      Matrix.diagonal (fun i => (ind i : ℂ)))))) * Uᴴ := by simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal (fun i => (ind i : ℂ)) *
                    Matrix.diagonal (fun i => (evalA i : ℂ)) *
                    Matrix.diagonal (fun i => (ind i : ℂ))) * Uᴴ := by
                      rw [hUU, Matrix.one_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i => ((ind i * evalA i : ℝ) : ℂ)) * Uᴴ := by
                    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                    congr 2; congr 1; funext i; simp only [ind]; split_ifs <;> simp
          have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose_gen hA]
          rw [hQAQ_diag, h1, hsmul_in, ← Matrix.sub_mul, ← Matrix.mul_sub]
          have hd : (Matrix.diagonal (fun i => ((Real.sqrt ε - ind i * evalA i : ℝ) : ℂ))).PosSemidef := by
            rw [Matrix.posSemidef_diagonal_iff]
            intro i
            have hnn : 0 ≤ Real.sqrt ε - ind i * evalA i := by
              simp only [ind]; split_ifs with hle
              · linarith
              · simp [Real.sqrt_nonneg]
            exact_mod_cast hnn
          have hdiag_eq : ((Real.sqrt ε : ℝ) : ℂ) • Matrix.diagonal (fun _ : ι => (1 : ℂ)) -
              Matrix.diagonal (fun i => ((ind i * evalA i : ℝ) : ℂ)) =
              Matrix.diagonal (fun i => ((Real.sqrt ε - ind i * evalA i : ℝ) : ℂ)) := by
            ext i j; by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
          rw [hdiag_eq]
          simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
        have heq : ((Real.sqrt ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Q * (1 - P j) * Q =
            (((Real.sqrt ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Q * A * Q) + (Q * A * Q - Q * (1 - P j) * Q) := by abel
        rw [heq]
        exact hQAQ_le.add hQAQ_ge
      -- Let `B = Q * (1 - P j)`. Then `B * Bᴴ = Q * (1 - P j) * Q ≤ √ε • I`, so `Bᴴ * B ≤ √ε • I`!
      set B : Matrix ι ι ℂ := Q * (1 - P j)
      have hBB : B * Bᴴ = Q * (1 - P j) * Q := by
        simp only [B, Matrix.conjTranspose_mul, (h1P_herm j).eq, hQ_herm.eq]
        calc
          Q * (1 - P j) * ((1 - P j) * Q) = Q * ((1 - P j) * (1 - P j)) * Q := by simp only [Matrix.mul_assoc]
          _ = Q * (1 - P j) * Q := by rw [h1P_id j]
      have hBhB_le : (((Real.sqrt ε : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Bᴴ * B).PosSemidef :=
        posSemidef_sub_conjTranspose_mul_of_mul_conjTranspose B (Real.sqrt_nonneg ε) (by rwa [hBB])
      -- Now `hsNorm (B * Sσ)² = Re Tr(σ * (Bᴴ * B)) ≤ √ε * Re Tr(σ) = √ε`.
      unfold hsNorm
      apply Real.sqrt_le_sqrt
      have htr_eq : ((B * Sσ)ᴴ * (B * Sσ)).trace = (σ * (Bᴴ * B)).trace := by
        calc
          ((B * Sσ)ᴴ * (B * Sσ)).trace = (Sσ * (Bᴴ * B * Sσ)).trace := by
            rw [Matrix.conjTranspose_mul, hSσ_herm]; simp only [Matrix.mul_assoc]
          _ = (Bᴴ * B * Sσ * Sσ).trace := Matrix.trace_mul_comm _ _
          _ = (Bᴴ * B * σ).trace := by rw [Matrix.mul_assoc, hSσ_sq]
          _ = (σ * (Bᴴ * B)).trace := Matrix.trace_mul_comm _ _
      rw [htr_eq]
      have hle := trace_mul_le_of_posSemidef_sub hσ hBhB_le
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hσtr] at hle
      simpa using hle
    linarith

end QuantumSpectralCutoff

end InfoTheory.PaperProofs.IdentificationEntropy
