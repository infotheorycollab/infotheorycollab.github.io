import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.ProtocolModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Weighted Collision-versus-Prediction Lower Bound (Theorem 1)

Proves:
- Hoeffding's inequality for `Binomial(n, 1/2)` (`hoeffding_binomial_half`)
- Theorem 1(1): Finite-`n` weighted collision-vs.-prediction lower bound (`weighted_collision_prediction_finite`)
- Theorem 1(2): Asymptotic threshold (`weighted_collision_prediction_asymptotic`)
- Theorem 1(3): Linear lower bound `c + s = Ω_{ε, δ}(n)` (`weighted_collision_prediction_linear_lb`)
-/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset Real Filter
open scoped BigOperators

/-! ### Hoeffding inequality for `Binomial(n, 1/2)` -/

/-- Discrepancy set `D(z, z') = {i : z i ≠ z' i}`. -/
def discrepSet {n : ℕ} (z z' : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => z i ≠ z' i

/-- Elementary bound `cosh u ≤ exp (u^2 / 2)` for all `u ≥ 0`. -/
private theorem cosh_le_exp_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  have hsinh_deriv : ∀ t : ℝ, HasDerivAt Real.sinh (Real.cosh t) t := by
    intro t
    have h1 : HasDerivAt (fun s => (Real.exp s - Real.exp (-s)) / 2)
        ((Real.exp t - Real.exp (-t) * (-1)) / 2) t :=
      ((Real.hasDerivAt_exp t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
    have hfun : (fun s => (Real.exp s - Real.exp (-s)) / 2) = Real.sinh := by
      funext s; exact (Real.sinh_eq s).symm
    rw [hfun] at h1
    convert h1 using 1
    rw [Real.cosh_eq]; ring
  have hcosh_deriv : ∀ t : ℝ, HasDerivAt Real.cosh (Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2)
        ((Real.exp t + Real.exp (-t) * (-1)) / 2) t :=
      ((Real.hasDerivAt_exp t).add ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
    have hfun : (fun s => (Real.exp s + Real.exp (-s)) / 2) = Real.cosh := by
      funext s; exact (Real.cosh_eq s).symm
    rw [hfun] at h1
    convert h1 using 1
    rw [Real.sinh_eq]; ring
  have hsinh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t := by
    intro t ht
    rw [Real.sinh_eq]
    have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsinh_le : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    let k : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hk_deriv : ∀ t : ℝ, HasDerivAt k (t * Real.sinh t) t := by
      intro t
      have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (hcosh_deriv t)
      convert h1.sub (hsinh_deriv t) using 1
      ring
    have hk_mono : MonotoneOn k (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hk_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hk_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hk_deriv t).deriv]
        exact mul_nonneg ht.le (hsinh_nn t ht.le)
    have h0 : k 0 ≤ k x := hk_mono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [k, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let h : ℝ → ℝ := fun t => Real.log (Real.cosh t) - t ^ 2 / 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (Real.sinh t / Real.cosh t - t) t := by
    intro t
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    have h1 : HasDerivAt (fun s => Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
        (Real.hasDerivAt_log hcosh_pos.ne').comp t (hcosh_deriv t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    exact h1.sub h2
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hh_deriv t).deriv]
      have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
      rw [sub_nonpos, div_le_iff₀ hcosh_pos]
      exact hsinh_le t ht.le
  have hle : h u ≤ h 0 := hh_anti (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [h, Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at hle
  have hlog : Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by linarith
  calc Real.cosh u = Real.exp (Real.log (Real.cosh u)) := (Real.exp_log (Real.cosh_pos u)).symm
    _ ≤ Real.exp (u ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- Hoeffding's inequality for `|D(Z, Z')| ~ Binomial(n, 1/2)`:
    `Pr_{Z, Z'}[|D(Z, Z')| / n < 1/2 - η] ≤ exp(-2 η^2 n)`. -/
theorem hoeffding_binomial_half {n : ℕ} {η : ℝ} (hη : 0 < η) :
    (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) *
      ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
        (if ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
  let t : ℝ := 4 * η
  have ht : 0 < t := by positivity
  -- Pointwise Chernoff bound
  have hpt : ∀ z z' : Fin n → Bool,
      (if ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-t * η * (n : ℝ)) *
        ∏ i : Fin n, Real.exp (t * (1 / 2 - if z i ≠ z' i then (1 : ℝ) else 0)) := by
    intro z z'
    split_ifs with hlt
    · rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.one_le_exp ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcard : ∑ i : Fin n, (if z i ≠ z' i then (1 : ℝ) else 0) = ((discrepSet z z').card : ℝ) := by
        rw [discrepSet, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard]
      nlinarith
    · positivity
  -- Sum over z, z' and factor across coordinates
  have hsum_le :
      ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
        (if ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-t * η * (n : ℝ)) *
        ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
          ∏ i : Fin n, Real.exp (t * (1 / 2 - if z i ≠ z' i then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z' _ => hpt z z'
  have hfactor :
      ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
        ∏ i : Fin n, Real.exp (t * (1 / 2 - if z i ≠ z' i then (1 : ℝ) else 0)) =
      (4 * Real.cosh (t / 2)) ^ n := by
    rw [← Fintype.sum_prod_type']
    let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun zz i => (zz.1 i, zz.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Equiv.coe_fn_symm_mk]
    have hpi := Finset.sum_prod_piFinset (Finset.univ : Finset (Bool × Bool))
      (fun (_ : Fin n) (ab : Bool × Bool) =>
        Real.exp (t * (1 / 2 - if ab.1 ≠ ab.2 then (1 : ℝ) else 0)))
    simp only [Fintype.piFinset_univ] at hpi
    rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
      not_false_eq_true, Bool.false_eq_true, Real.cosh_eq]
    have h1 : t * (1 / 2 - 0 : ℝ) = t / 2 := by ring
    have h2 : t * (1 / 2 - 1 : ℝ) = -(t / 2) := by ring
    rw [h1, h2]
    ring
  have hcosh : Real.cosh (t / 2) ≤ Real.exp (2 * η ^ 2) := by
    have h := cosh_le_exp_sq_div_two (show 0 ≤ t / 2 by positivity)
    convert h using 2
    dsimp [t]; ring
  calc (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) *
        ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
          (if ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) then (1 : ℝ) else 0)
      ≤ (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) *
        (Real.exp (-t * η * (n : ℝ)) * (4 * Real.cosh (t / 2)) ^ n) := by
          rw [← hfactor]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Real.exp (-t * η * (n : ℝ)) * (Real.cosh (t / 2)) ^ n := by
          rw [mul_pow]
          have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
            rw [← mul_pow]; norm_num
          rw [h4]
          have hne : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hne]
    _ ≤ Real.exp (-t * η * (n : ℝ)) * (Real.exp (2 * η ^ 2)) ^ n := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le hcosh n)
            (Real.exp_pos _).le
    _ = Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; dsimp [t]; ring

/-! ### Theorem 1(1): Finite-`n` weighted collision-vs.-prediction lower bound -/

/-- Support lemma: `muI n i` is supported on pairs with unique intersection `{i}`. -/
private theorem muI_support {n : ℕ} (i : Fin n) {x y : Fin n → Bool}
    (h : 0 < (muI n i).pmf (x, y)) :
    x i = true ∧ y i = true ∧ ∀ j, j ≠ i → ¬(x j = true ∧ y j = true) := by
  unfold muI at h
  dsimp only at h
  split_ifs at h with hxy
  · refine ⟨hxy.1, hxy.2, fun j hji ⟨hxj, hyj⟩ => ?_⟩
    have hzero : ∏ k ∈ Finset.univ.erase i, piCoord.pmf (x k, y k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
        (by simp [hxj, hyj, piCoord])
    linarith
  · linarith

/-- On any pair in the support of `muI n i`, `disj3 x y z = !z i`. -/
private theorem disj3_of_muI_support {n : ℕ} (i : Fin n) {x y z : Fin n → Bool}
    (h : 0 < (muI n i).pmf (x, y)) :
    disj3 x y z = !z i := by
  obtain ⟨hxi, hyi, hother⟩ := muI_support i h
  unfold disj3
  cases hzi : z i with
  | true =>
    simp only [Bool.not_true, decide_eq_false_iff_not, not_forall, not_not]
    exact ⟨i, hxi, hyi, hzi⟩
  | false =>
    simp only [Bool.not_false, decide_eq_true_eq]
    intro j ⟨hxj, hyj, hzj⟩
    by_cases hji : j = i
    · subst hji; rw [hzi] at hzj; exact Bool.noConfusion hzj
    · exact hother j hji ⟨hxj, hyj⟩

set_option maxHeartbeats 400000 in
/-- **Theorem 1(1) (Finite-`n` Weighted Collision-vs.-Prediction Lower Bound).** -/
theorem weighted_collision_prediction_finite {n c s : ℕ} (hn : 0 < n)
    {ε lam L η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hlam : 0 < lam) (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (prot : NOFRandProtocol n c) (A : AuxEstimator prot s)
    (herr : prot.avgSingletonError hn ≤ ε) :
    ENNReal.ofReal
      ((1 + (1 - 2 * ε) ^ 2 - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam)
        - ((2 : ℝ) ^ c / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))
        - ((2 : ℝ) ^ (2 * c + s) / lam) * Real.exp (-L)) ≤
      expectedRatioENN prot A hn := by
  classical
  set M : ℝ := (2 : ℝ) ^ c
  have hM_pos : 0 < M := by positivity
  have hcard_T : (Fintype.card (Fin c → Bool) : ℝ) = M := by
    simp [M, Fintype.card_fun, Fintype.card_bool]
  have hcard_Z : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool]
  -- Regularized weights h_t(x, y, r) = q_t(x, y, r) + lam / M
  let hW : (Fin n → Bool) → (Fin n → Bool) → prot.R → (Fin c → Bool) → ℝ :=
    fun x y r t => A.qVal x y r t + lam / M
  have hhW_lb : ∀ x y r t, lam / M ≤ hW x y r t := fun x y r t => by
    dsimp [hW, AuxEstimator.qVal]; linarith [A.q_nonneg r t ((A.proto r t).transcript x y)]
  have hhW_pos : ∀ x y r t, 0 < hW x y r t := fun x y r t =>
    lt_of_lt_of_le (div_pos hlam hM_pos) (hhW_lb x y r t)
  have hhW_sum : ∀ x y r, ∑ t : Fin c → Bool, hW x y r t ≤ 1 + lam := fun x y r => by
    dsimp [hW, AuxEstimator.qVal]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_T,
      mul_div_cancel₀ _ hM_pos.ne']
    linarith [A.subprob r x y]
  -- Step 0: Regularized expectation is ≤ expectedRatioENN
  let regExp : ℝ :=
    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
      ∑ r : prot.R, prot.probR.pmf r *
        ∑ t : Fin c → Bool, (prot.pLeaf xy.1 xy.2 r t) ^ 2 / hW xy.1 xy.2 r t
  have hreg_le_enn : ENNReal.ofReal regExp ≤ expectedRatioENN prot A hn := by
    unfold expectedRatioENN
    dsimp only [regExp]
    rw [ENNReal.ofReal_sum_of_nonneg (fun xy _ => mul_nonneg ((nuDist n hn).nonneg xy)
      (Finset.sum_nonneg fun r _ => mul_nonneg (prot.probR.nonneg r)
        (Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (hhW_pos xy.1 xy.2 r t).le)))]
    refine Finset.sum_le_sum fun xy _ => ?_
    rw [ENNReal.ofReal_mul ((nuDist n hn).nonneg xy)]
    gcongr
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (prot.probR.nonneg r)
      (Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (hhW_pos xy.1 xy.2 r t).le))]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [ENNReal.ofReal_mul (prot.probR.nonneg r)]
    gcongr
    rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => div_nonneg (sq_nonneg _) (hhW_pos xy.1 xy.2 r t).le)]
    refine Finset.sum_le_sum fun t _ => ?_
    exact sqDivENN_ge_of_le (A.q_nonneg r t _) (by dsimp [hW]; linarith [div_pos hlam hM_pos])
      (hhW_pos xy.1 xy.2 r t)
  -- It suffices to prove the real lower bound on `regExp`!
  suffices hmain :
      (1 + (1 - 2 * ε) ^ 2 - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam)
        - (M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))
        - ((2 : ℝ) ^ (2 * c + s) / lam) * Real.exp (-L) ≤ regExp by
    exact (ENNReal.ofReal_le_ofReal hmain).trans hreg_le_enn
  -- Weighted collision indicator W(x, y, r, z, z')
  let W : (Fin n → Bool) → (Fin n → Bool) → prot.R → (Fin n → Bool) → (Fin n → Bool) → ℝ :=
    fun x y r z z' =>
      ∑ t : Fin c → Bool,
        if (prot.tree r).transcript x y z = t ∧ (prot.tree r).transcript x y z' = t
        then 1 / hW x y r t else 0
  have hW_nonneg : ∀ x y r z z', 0 ≤ W x y r z z' := fun x y r z z' =>
    Finset.sum_nonneg fun t _ => by split_ifs; exact div_nonneg zero_le_one (hhW_pos x y r t).le; exact le_rfl
  have hW_le : ∀ x y r z z', W x y r z z' ≤ M / lam := by
    intro x y r z z'
    dsimp only [W]
    by_cases hcol : (prot.tree r).transcript x y z = (prot.tree r).transcript x y z'
    · rw [Finset.sum_eq_single ((prot.tree r).transcript x y z)]
      · rw [if_pos ⟨rfl, hcol.symm⟩]
        rw [one_div, inv_le_comm₀ (hhW_pos x y r _) (by positivity)]
        have : (M / lam)⁻¹ = lam / M := by field_simp
        rw [this]; exact hhW_lb x y r _
      · intro t _ ht; rw [if_neg (fun h => ht h.1.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz : ∀ t, ¬((prot.tree r).transcript x y z = t ∧ (prot.tree r).transcript x y z' = t) :=
        fun t ⟨h1, h2⟩ => hcol (h1.trans h2.symm)
      simp [hz]; positivity
  -- E_{Z, Z'}[W(x, y, r, Z, Z')] = ∑_t p_t^2 / h_t ≥ 1 / (1 + lam)
  let unifZ : ProbDist (Fin n → Bool) := ProbDist.uniform
  have hEZ_W : ∀ x y r,
      ∑ z : Fin n → Bool, unifZ.pmf z * ∑ z' : Fin n → Bool, unifZ.pmf z' * W x y r z z' =
        ∑ t : Fin c → Bool, (prot.pLeaf x y r t) ^ 2 / hW x y r t := by
    intro x y r
    dsimp only [W]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsplit : ∀ z z' : Fin n → Bool,
        unifZ.pmf z * (unifZ.pmf z' *
          (if (prot.tree r).transcript x y z = t ∧ (prot.tree r).transcript x y z' = t
           then 1 / hW x y r t else 0)) =
        (if (prot.tree r).transcript x y z = t then unifZ.pmf z else 0) *
        (if (prot.tree r).transcript x y z' = t then unifZ.pmf z' else 0) * (1 / hW x y r t) := by
      intro z z'; by_cases h1 : (prot.tree r).transcript x y z = t <;>
        by_cases h2 : (prot.tree r).transcript x y z' = t <;> simp [h1, h2] <;> ring
    simp_rw [hsplit, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [NOFRandProtocol.pLeaf, ProbDist.map, Finset.sum_filter, unifZ, pow_two,
      div_eq_mul_inv, one_mul]
    ring
  have hcs_mu0_pt : ∀ x y r,
      1 / (1 + lam) ≤
        ∑ z : Fin n → Bool, unifZ.pmf z * ∑ z' : Fin n → Bool, unifZ.pmf z' * W x y r z z' := by
    intro x y r
    rw [hEZ_W]
    have hsum_p : ∑ t : Fin c → Bool, prot.pLeaf x y r t = 1 :=
      (unifZ.map fun z => (prot.tree r).transcript x y z).sum_one
    have hcs : (∑ t : Fin c → Bool, prot.pLeaf x y r t) ^ 2 ≤
        (∑ t : Fin c → Bool, (prot.pLeaf x y r t) ^ 2 / hW x y r t) *
        (∑ t : Fin c → Bool, hW x y r t) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun t _ => div_nonneg (sq_nonneg _) (hhW_pos x y r t).le
      · exact fun t _ => (hhW_pos x y r t).le
      · intro t _; exact (div_mul_cancel₀ _ (hhW_pos x y r t).ne').symm.le
    rw [hsum_p, one_pow] at hcs
    have h1 : 1 ≤ (∑ t : Fin c → Bool, (prot.pLeaf x y r t) ^ 2 / hW x y r t) * (1 + lam) := by
      calc (1 : ℝ) ≤ (∑ t : Fin c → Bool, (prot.pLeaf x y r t) ^ 2 / hW x y r t) *
            (∑ t : Fin c → Bool, hW x y r t) := hcs
        _ ≤ (∑ t : Fin c → Bool, (prot.pLeaf x y r t) ^ 2 / hW x y r t) * (1 + lam) :=
            mul_le_mul_of_nonneg_left (hhW_sum x y r)
              (Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (hhW_pos x y r t).le)
    exact (div_le_iff₀ (by linarith)).mpr h1
  -- Rectangle transfer for fixed (r, z, z') with |D(z, z')| ≥ (1/2 - η) n
  let α : ℝ := 1 / 2 - η - 3 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))
  have hα_le : α ≤ 1 / 2 := by
    dsimp [α]; linarith [show 0 ≤ 3 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ)) by positivity]
  have htransfer_pt : ∀ r z z',
      (1 / 2 - η) * (n : ℝ) ≤ ((discrepSet z z').card : ℝ) →
      (1 / (n : ℝ)) * ∑ i ∈ discrepSet z z',
          ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy * W xy.1 xy.2 r z z' ≥
        α * (∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z') -
          (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by
    intro r z z' hgood
    -- Partition collision event for each t into ≤ 2^s rectangles U_τ (τ ∈ Γ(r, t))
    have hfor_t : ∀ t : Fin c → Bool,
        (1 / (n : ℝ)) * ∑ i ∈ discrepSet z z',
            ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
              (if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
               then 1 / hW xy.1 xy.2 r t else 0) ≥
          α * (∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy *
              (if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
               then 1 / hW xy.1 xy.2 r t else 0)) -
            (M * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by
      intro t
      let A₂ : Finset (Fin n → Bool) :=
        Finset.univ.filter fun x => (prot.tree r).p2Consistent x z t ∧ (prot.tree r).p2Consistent x z' t
      let B₁ : Finset (Fin n → Bool) :=
        Finset.univ.filter fun y => (prot.tree r).p1Consistent y z t ∧ (prot.tree r).p1Consistent y z' t
      let Γ : Finset (Fin s → Bool) :=
        Finset.univ.filter fun τ => A.consistent r t τ = true
      let Aτ : (Fin s → Bool) → Finset (Fin n → Bool) :=
        fun τ => A₂.filter fun x => (A.proto r t).aConsistent x τ
      let Bτ : (Fin s → Bool) → Finset (Fin n → Bool) :=
        fun τ => B₁.filter fun y => (A.proto r t).bConsistent y τ
      let wτ : (Fin s → Bool) → ℝ := fun τ => 1 / (A.q r t τ + lam / M)
      -- Decomposition identity for any distribution P on (Fin n → Bool) × (Fin n → Bool)
      have hdecomp : ∀ P : ProbDist ((Fin n → Bool) × (Fin n → Bool)),
          ∑ xy : (Fin n → Bool) × (Fin n → Bool), P.pmf xy *
            (if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
             then 1 / hW xy.1 xy.2 r t else 0) =
          ∑ τ ∈ Γ, wτ τ * rectMass P (Aτ τ) (Bτ τ) := by
        intro P
        simp only [rectMass, Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        have hswap : ∑ τ ∈ Γ, ∑ x ∈ Aτ τ, ∑ y ∈ Bτ τ, wτ τ * P.pmf (x, y) =
            ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              ∑ τ ∈ Γ, if x ∈ Aτ τ ∧ y ∈ Bτ τ then wτ τ * P.pmf (x, y) else 0 := by
          trans ∑ τ ∈ Γ, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              if x ∈ Aτ τ ∧ y ∈ Bτ τ then wτ τ * P.pmf (x, y) else 0
          · refine Finset.sum_congr rfl fun τ _ => ?_
            have hfA : Finset.univ.filter (fun x => x ∈ Aτ τ) = Aτ τ := by ext x; simp
            conv_lhs => rw [← hfA, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hfB : Finset.univ.filter (fun y => y ∈ Bτ τ) = Bτ τ := by ext y; simp
            conv_lhs => rw [← hfB, Finset.sum_filter]
            by_cases hx : x ∈ Aτ τ
            · simp only [hx, true_and, ↓reduceIte]
            · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        -- Unique τ = (A.proto r t).transcript x y
        let τ₀ := (A.proto r t).transcript x y
        have hmem_iff : ∀ τ, (x ∈ Aτ τ ∧ y ∈ Bτ τ) ↔
            ((prot.tree r).p1Consistent y z t ∧ (prot.tree r).p1Consistent y z' t ∧
             (prot.tree r).p2Consistent x z t ∧ (prot.tree r).p2Consistent x z' t ∧
             τ₀ = τ) := by
          intro τ
          simp only [Aτ, Bτ, A₂, B₁, Finset.mem_filter, Finset.mem_univ, true_and, τ₀,
            TwoPartyDetTree.transcript_eq_iff]
          tauto
        by_cases hcol : (prot.tree r).transcript x y z = t ∧ (prot.tree r).transcript x y z' = t
        · rw [if_pos hcol]
          rw [NOFDetTree.transcript_eq_iff, NOFDetTree.transcript_eq_iff] at hcol
          have hτ₀_mem : τ₀ ∈ Γ := by
            simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and, τ₀, A.consistent_iff]
            exact hcol.1.2.2
          rw [Finset.sum_eq_single τ₀]
          · rw [if_pos ((hmem_iff τ₀).mpr ⟨hcol.1.1, hcol.2.1, hcol.1.2.1, hcol.2.2.1, rfl⟩)]
            dsimp [wτ, hW, AuxEstimator.qVal, τ₀]; ring
          · intro τ _ hne
            rw [if_neg (fun h => hne ((hmem_iff τ).mp h).2.2.2.2.symm)]
          · intro h; exact absurd hτ₀_mem h
        · rw [if_neg hcol, mul_zero]
          symm
          refine Finset.sum_eq_zero fun τ hτ => ?_
          rw [if_neg]
          intro hmem
          obtain ⟨hp1, hp1', hp2, hp2', hτeq⟩ := (hmem_iff τ).mp hmem
          have hp3 : (prot.tree r).p3Consistent x y t := by
            rw [← A.consistent_iff r t x y]
            have hτc := (Finset.mem_filter.mp hτ).2
            rwa [← hτeq] at hτc
          exact hcol ⟨(NOFDetTree.transcript_eq_iff _ _ _ _ _).mpr ⟨hp1, hp2, hp3⟩,
            (NOFDetTree.transcript_eq_iff _ _ _ _ _).mpr ⟨hp1', hp2', hp3⟩⟩
      rw [hdecomp (mu0 n)]
      simp_rw [hdecomp (muI n _)]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      have hcard_Γ : (Γ.card : ℝ) ≤ (2 : ℝ) ^ s := by
        have hle : Γ.card ≤ Fintype.card (Fin s → Bool) := Finset.card_le_univ Γ
        simpa [Fintype.card_fun, Fintype.card_bool] using (Nat.cast_le (α := ℝ)).mpr hle
      -- Bound each τ ∈ Γ using Lemma 1 (for R_τ ≥ e^{-L}) or trivial 0 bound (for R_τ < e^{-L})
      have hper_τ : ∀ τ ∈ Γ,
          (1 / (n : ℝ)) * ∑ i ∈ discrepSet z z', wτ τ * rectMass (muI n i) (Aτ τ) (Bτ τ) ≥
            α * (wτ τ * rectMass (mu0 n) (Aτ τ) (Bτ τ)) - (M / (2 * lam)) * Real.exp (-L) := by
        intro τ _
        set Rτ := rectMass (mu0 n) (Aτ τ) (Bτ τ)
        have hw_pos : 0 < wτ τ := by
          dsimp [wτ]; have := A.q_nonneg r t τ; positivity
        have hw_le : wτ τ ≤ M / lam := by
          dsimp [wτ]
          rw [div_le_iff₀ (by have := A.q_nonneg r t τ; positivity)]
          have h1 : 1 ≤ (M / lam) * (lam / M) := by field_simp [hM_pos.ne', hlam.ne']; rfl
          have h2 : 0 ≤ (M / lam) * A.q r t τ := mul_nonneg (by positivity) (A.q_nonneg r t τ)
          linarith
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (n : ℝ)) (wτ τ), mul_assoc]
        by_cases hR : Real.exp (-L) ≤ Rτ
        · have hR_pos : 0 < Rτ := lt_of_lt_of_le (Real.exp_pos _) hR
          have hcor := (rectangle_corruption_sharp hn (Aτ τ) (Bτ τ) (discrepSet z z') hR_pos)
          have hcor2 := hcor.2.trans hcor.1
          have hlog_le : Real.log (1 / Rτ) ≤ L := by
            rw [one_div, Real.log_inv]
            have hle' := Real.log_le_log (Real.exp_pos (-L)) hR
            rw [Real.log_exp] at hle'
            linarith
          have hsqrt_le : Real.sqrt (Real.log (1 / Rτ) / (n : ℝ)) ≤ Real.sqrt (L / (n : ℝ)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n))
          have hD_ge : 1 / 2 - η ≤ ((discrepSet z z').card : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]; exact hgood
          have hα_le_cor : α ≤ ((discrepSet z z').card : ℝ) / (n : ℝ) -
              3 * Real.sqrt 2 * Real.sqrt (Real.log (1 / Rτ) / (n : ℝ)) := by
            dsimp [α]; nlinarith [Real.sqrt_nonneg 2]
          have hmul1 : wτ τ * ((1 / (n : ℝ)) * ∑ i ∈ discrepSet z z', rectMass (muI n i) (Aτ τ) (Bτ τ)) ≥
              wτ τ * (Rτ * α) := by
            refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
            exact (mul_le_mul_of_nonneg_left hα_le_cor hR_pos.le).trans hcor2
          have hsub_nn : 0 ≤ (M / (2 * lam)) * Real.exp (-L) := by positivity
          linarith
        · push_neg at hR
          have hLHS_nn : 0 ≤ wτ τ * ((1 / (n : ℝ)) * ∑ i ∈ discrepSet z z', rectMass (muI n i) (Aτ τ) (Bτ τ)) := by
            refine mul_nonneg hw_pos.le (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_))
            exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => (muI n i).nonneg _
          have hR_nn : 0 ≤ Rτ :=
            Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => (mu0 n).nonneg _
          have hRHS_le : α * (wτ τ * Rτ) ≤ (M / (2 * lam)) * Real.exp (-L) := by
            calc α * (wτ τ * Rτ)
                ≤ (1 / 2) * (wτ τ * Rτ) := mul_le_mul_of_nonneg_right hα_le (mul_nonneg hw_pos.le hR_nn)
              _ ≤ (1 / 2) * ((M / lam) * Real.exp (-L)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  exact mul_le_mul hw_le hR.le hR_nn (by positivity)
              _ = (M / (2 * lam)) * Real.exp (-L) := by ring
          linarith
      have hsum_τ := Finset.sum_le_sum hper_τ
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_τ
      have hcard_mul : (Γ.card : ℝ) * ((M / (2 * lam)) * Real.exp (-L)) ≤
          (M * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by
        calc (Γ.card : ℝ) * ((M / (2 * lam)) * Real.exp (-L))
            ≤ (2 : ℝ) ^ s * ((M / (2 * lam)) * Real.exp (-L)) :=
              mul_le_mul_of_nonneg_right hcard_Γ (by positivity)
          _ = (M * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by ring
      linarith
    -- Sum `hfor_t` over all `t : Fin c → Bool`
    have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin c → Bool))) => hfor_t t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_T] at hsum_t
    have hLHS_eq :
        ∑ t : Fin c → Bool, (1 / (n : ℝ)) * ∑ i ∈ discrepSet z z',
          ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
            (if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
             then 1 / hW xy.1 xy.2 r t else 0) =
        (1 / (n : ℝ)) * ∑ i ∈ discrepSet z z',
          ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy * W xy.1 xy.2 r z z' := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← Finset.mul_sum]
    have hRHS_eq :
        ∑ t : Fin c → Bool, α * (∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy *
            (if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
             then 1 / hW xy.1 xy.2 r t else 0)) =
        α * (∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z') := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← Finset.mul_sum]
    rw [hLHS_eq, hRHS_eq] at hsum_t
    have hpow_eq : M * ((M * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L)) =
        (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by ring
    linarith
  -- Expectation over (r, Z, Z') of discrepant weighted collisions
  let LHS_coll : ℝ :=
    (1 / (n : ℝ)) * ∑ i : Fin n,
      ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
        ∑ r : prot.R, prot.probR.pmf r *
          ∑ z : Fin n → Bool, unifZ.pmf z *
            ∑ z' : Fin n → Bool, unifZ.pmf z' *
              (W xy.1 xy.2 r z z' * (if z i ≠ z' i then (1 : ℝ) else 0))
  have hcoll_lb :
      α / (1 + lam) - (M / (2 * lam)) * Real.exp (-2 * η ^ 2 * (n : ℝ)) -
        (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) ≤ LHS_coll := by
    by_cases hα : α < 0
    · have hLHS_nn : 0 ≤ LHS_coll := by
        dsimp only [LHS_coll]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun xy _ => mul_nonneg ((muI n i).nonneg xy)
            (Finset.sum_nonneg fun r _ => mul_nonneg (prot.probR.nonneg r)
              (Finset.sum_nonneg fun z _ => mul_nonneg (unifZ.nonneg z)
                (Finset.sum_nonneg fun z' _ => mul_nonneg (unifZ.nonneg z')
                  (mul_nonneg (hW_nonneg _ _ _ _ _) (by split_ifs <;> norm_num))))))
      have hneg : α / (1 + lam) < 0 := div_neg_of_neg_of_pos hα (by linarith)
      have ht1 : 0 ≤ (M / (2 * lam)) * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by positivity
      have ht2 : 0 ≤ (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by positivity
      linarith
    · push_neg at hα
      -- Rewrite LHS_coll by moving (r, z, z') outside
      have hLHS_rew : LHS_coll =
          ∑ r : prot.R, prot.probR.pmf r *
            ∑ z : Fin n → Bool, unifZ.pmf z *
              ∑ z' : Fin n → Bool, unifZ.pmf z' *
                ((1 / (n : ℝ)) * ∑ i ∈ discrepSet z z',
                  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy * W xy.1 xy.2 r z z') := by
        dsimp only [LHS_coll]
        have hstep1 : ∀ i : Fin n,
            ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
              ∑ r : prot.R, prot.probR.pmf r *
                ∑ z : Fin n → Bool, unifZ.pmf z *
                  ∑ z' : Fin n → Bool, unifZ.pmf z' *
                    (W xy.1 xy.2 r z z' * (if z i ≠ z' i then (1 : ℝ) else 0)) =
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ z : Fin n → Bool, unifZ.pmf z *
                ∑ z' : Fin n → Bool, unifZ.pmf z' *
                  ((if i ∈ discrepSet z z' then (1 : ℝ) else 0) *
                    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy * W xy.1 xy.2 r z z') := by
          intro i
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          refine Finset.sum_congr rfl fun xy _ => ?_
          simp only [discrepSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hne : z i ≠ z' i <;> simp [hne] <;> ring
        simp_rw [hstep1]
        trans ∑ i : Fin n, ∑ r : prot.R, ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
            prot.probR.pmf r * unifZ.pmf z * unifZ.pmf z' * (1 / (n : ℝ)) *
              (if i ∈ discrepSet z z' then
                ∑ xy, (muI n i).pmf xy * W xy.1 xy.2 r z z' else 0)
        · simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
          by_cases hi : i ∈ discrepSet z z'
          · simp only [hi, ↓reduceIte, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun xy _ => by ring
          · simp [hi]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z' _ => ?_
          have hf : Finset.univ.filter (fun i => i ∈ discrepSet z z') = discrepSet z z' := by
            ext i; simp
          rw [← hf, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ discrepSet z z' <;> simp [hi] <;> ring
      -- Drop bad discrepancy events and apply htransfer_pt
      let isGood : (Fin n → Bool) → (Fin n → Bool) → Prop :=
        fun z z' => (1 / 2 - η) * (n : ℝ) ≤ ((discrepSet z z').card : ℝ)
      have hdrop : LHS_coll ≥
          ∑ r : prot.R, prot.probR.pmf r *
            ∑ z : Fin n → Bool, unifZ.pmf z *
              ∑ z' : Fin n → Bool, unifZ.pmf z' *
                (if isGood z z' then
                  α * (∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z') -
                    (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L)
                else 0) := by
        rw [hLHS_rew]
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left ?_ (unifZ.nonneg z'))
            (unifZ.nonneg z)) (prot.probR.nonneg r)
        by_cases hg : isGood z z'
        · rw [if_pos hg]; exact htransfer_pt r z z' hg
        · rw [if_neg hg]
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun xy _ => mul_nonneg ((muI n i).nonneg xy) (hW_nonneg _ _ _ _ _))
      -- Bound E[W * 1_G] = E[W] - E[W * 1_{G^c}] ≥ 1/(1+lam) - (M/lam) * exp(-2 η^2 n)
      have hEW_good :
          ∑ r : prot.R, prot.probR.pmf r *
            ∑ z : Fin n → Bool, unifZ.pmf z *
              ∑ z' : Fin n → Bool, unifZ.pmf z' *
                (if isGood z z' then
                  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z'
                else 0) ≥
          1 / (1 + lam) - (M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
        have htot :
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ z : Fin n → Bool, unifZ.pmf z *
                ∑ z' : Fin n → Bool, unifZ.pmf z' *
                  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z' ≥
            1 / (1 + lam) := by
          have hswap :
              ∑ r : prot.R, prot.probR.pmf r *
                ∑ z : Fin n → Bool, unifZ.pmf z *
                  ∑ z' : Fin n → Bool, unifZ.pmf z' *
                    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z' =
              ∑ r : prot.R, prot.probR.pmf r *
                ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy *
                  ∑ z : Fin n → Bool, unifZ.pmf z *
                    ∑ z' : Fin n → Bool, unifZ.pmf z' * W xy.1 xy.2 r z z' := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext z'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext xy; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xy _ => Finset.sum_congr rfl fun z _ =>
              Finset.sum_congr rfl fun z' _ => by ring
          rw [hswap]
          calc 1 / (1 + lam)
              = ∑ r : prot.R, prot.probR.pmf r * ∑ xy : (Fin n → Bool) × (Fin n → Bool),
                  (mu0 n).pmf xy * (1 / (1 + lam)) := by
                have hinner : ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * (1 / (1 + lam)) =
                    1 / (1 + lam) := by rw [← Finset.sum_mul, (mu0 n).sum_one, one_mul]
                simp_rw [hinner, ← Finset.sum_mul, prot.probR.sum_one, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hcs_mu0_pt xy.1 xy.2 r)
                  ((mu0 n).nonneg xy)) (prot.probR.nonneg r)
        have hbad :
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ z : Fin n → Bool, unifZ.pmf z *
                ∑ z' : Fin n → Bool, unifZ.pmf z' *
                  (if ¬isGood z z' then
                    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z'
                  else 0) ≤
            (M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
          have h1 : ∀ r z z',
              (if ¬isGood z z' then
                ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z'
              else 0) ≤
              (M / lam) * (if ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) then 1 else 0) := by
            intro r z z'
            by_cases hg : isGood z z'
            · rw [if_neg (not_not.mpr hg), if_neg (not_lt.mpr hg), mul_zero]
            · have hlt : ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) := lt_of_not_ge hg
              rw [if_pos hg, if_pos hlt, mul_one]
              calc ∑ xy, (mu0 n).pmf xy * W xy.1 xy.2 r z z'
                  ≤ ∑ xy, (mu0 n).pmf xy * (M / lam) :=
                    Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hW_le xy.1 xy.2 r z z')
                      ((mu0 n).nonneg xy)
                _ = M / lam := by rw [← Finset.sum_mul, (mu0 n).sum_one, one_mul]
          calc _ ≤ ∑ r : prot.R, prot.probR.pmf r *
                ∑ z : Fin n → Bool, unifZ.pmf z *
                  ∑ z' : Fin n → Bool, unifZ.pmf z' *
                    ((M / lam) * (if ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) then 1 else 0)) :=
                Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (h1 r z z') (unifZ.nonneg z'))
                    (unifZ.nonneg z)) (prot.probR.nonneg r)
            _ = (M / lam) * ((1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) *
                  ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
                    (if ((discrepSet z z').card : ℝ) < (1 / 2 - η) * (n : ℝ) then 1 else 0)) := by
                have hunif : ∀ z : Fin n → Bool, unifZ.pmf z = 1 / (2 : ℝ) ^ n := fun z => by
                  simp [unifZ, ProbDist.uniform, hcard_Z]
                simp_rw [hunif, ← Finset.mul_sum, ← Finset.sum_mul, prot.probR.sum_one, one_mul]
                ring
            _ ≤ (M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (hoeffding_binomial_half hη0) (by positivity)
        have hsplit :
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ z : Fin n → Bool, unifZ.pmf z *
                ∑ z' : Fin n → Bool, unifZ.pmf z' *
                  (if isGood z z' then
                    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z'
                  else 0) +
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ z : Fin n → Bool, unifZ.pmf z *
                ∑ z' : Fin n → Bool, unifZ.pmf z' *
                  (if ¬isGood z z' then
                    ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z'
                  else 0) =
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ z : Fin n → Bool, unifZ.pmf z *
                ∑ z' : Fin n → Bool, unifZ.pmf z' *
                  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z' := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [← mul_add]
          by_cases hg : isGood z z' <;> simp [hg]
        linarith
      -- Combine hdrop with hEW_good
      have hconst_le :
          ∑ r : prot.R, prot.probR.pmf r *
            ∑ z : Fin n → Bool, unifZ.pmf z *
              ∑ z' : Fin n → Bool, unifZ.pmf z' *
                (if isGood z z' then (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) else 0) ≤
          (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by
        calc _ ≤ ∑ r : prot.R, prot.probR.pmf r *
              ∑ z : Fin n → Bool, unifZ.pmf z *
                ∑ z' : Fin n → Bool, unifZ.pmf z' *
                  ((M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L)) := by
              refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left
                    (by split_ifs; exact le_rfl; positivity) (unifZ.nonneg z'))
                  (unifZ.nonneg z)) (prot.probR.nonneg r)
          _ = (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) := by
              simp_rw [← Finset.sum_mul, unifZ.sum_one, one_mul, prot.probR.sum_one, one_mul]
      have hdrop_split :
          ∑ r : prot.R, prot.probR.pmf r *
            ∑ z : Fin n → Bool, unifZ.pmf z *
              ∑ z' : Fin n → Bool, unifZ.pmf z' *
                (if isGood z z' then
                  α * (∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z') -
                    (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L)
                else 0) =
          α * (∑ r : prot.R, prot.probR.pmf r *
            ∑ z : Fin n → Bool, unifZ.pmf z *
              ∑ z' : Fin n → Bool, unifZ.pmf z' *
                (if isGood z z' then
                  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (mu0 n).pmf xy * W xy.1 xy.2 r z z'
                else 0)) -
          ∑ r : prot.R, prot.probR.pmf r *
            ∑ z : Fin n → Bool, unifZ.pmf z *
              ∑ z' : Fin n → Bool, unifZ.pmf z' *
                (if isGood z z' then (M ^ 2 * (2 : ℝ) ^ s / (2 * lam)) * Real.exp (-L) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_left_comm, ← mul_sub]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_left_comm, ← mul_sub]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z' _ => ?_
        by_cases hg : isGood z z' <;> simp [hg] <;> ring
      rw [hdrop_split] at hdrop
      have hmul_α := mul_le_mul_of_nonneg_left hEW_good hα
      have hα_err : α * ((M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))) ≤
          (M / (2 * lam)) * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
        calc α * ((M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ)))
            ≤ (1 / 2) * ((M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hα_le (by positivity)
          _ = (M / (2 * lam)) * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by ring
      have hα_div : α * (1 / (1 + lam)) = α / (1 + lam) := by ring
      linarith
  -- Step 2: Identify 2 * LHS_coll = regExp - predEnergy using `discrepant_collision_mass`
  let predEnergy : ℝ :=
    (1 / (n : ℝ)) * ∑ i : Fin n,
      ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
        ∑ r : prot.R, prot.probR.pmf r *
          ∑ t : Fin c → Bool, (prot.dLeaf xy.1 xy.2 r i t) ^ 2 / hW xy.1 xy.2 r t
  have hLHS_id : 2 * LHS_coll = regExp - predEnergy := by
    have hpt_id : ∀ (i : Fin n) (xy : (Fin n → Bool) × (Fin n → Bool)) (r : prot.R),
        2 * (∑ z : Fin n → Bool, unifZ.pmf z *
          ∑ z' : Fin n → Bool, unifZ.pmf z' *
            (W xy.1 xy.2 r z z' * (if z i ≠ z' i then (1 : ℝ) else 0))) =
        ∑ t : Fin c → Bool, ((prot.pLeaf xy.1 xy.2 r t) ^ 2 - (prot.dLeaf xy.1 xy.2 r i t) ^ 2) / hW xy.1 xy.2 r t := by
      intro i xy r
      dsimp only [W]
      trans ∑ t : Fin c → Bool, 2 * ∑ z : Fin n → Bool, ∑ z' : Fin n → Bool,
          unifZ.pmf z * (unifZ.pmf z' *
            ((if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
              then 1 / hW xy.1 xy.2 r t else 0) * (if z i ≠ z' i then (1 : ℝ) else 0)))
      · rw [Finset.mul_sum]
        trans ∑ z : Fin n → Bool, ∑ t : Fin c → Bool, 2 * ∑ z' : Fin n → Bool,
            unifZ.pmf z * (unifZ.pmf z' *
              ((if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
                then 1 / hW xy.1 xy.2 r t else 0) * (if z i ≠ z' i then (1 : ℝ) else 0)))
        · refine Finset.sum_congr rfl fun z _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hdcm := discrepant_collision_mass unifZ (fun z => (prot.tree r).transcript xy.1 xy.2 z)
        (fun z => z i) t
      have hterm : ∀ z z' : Fin n → Bool,
          unifZ.pmf z * (unifZ.pmf z' *
            ((if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t
              then 1 / hW xy.1 xy.2 r t else 0) * (if z i ≠ z' i then (1 : ℝ) else 0))) =
          (if (prot.tree r).transcript xy.1 xy.2 z = t ∧ (prot.tree r).transcript xy.1 xy.2 z' = t ∧ z i ≠ z' i
           then unifZ.pmf z * unifZ.pmf z' else 0) * (1 / hW xy.1 xy.2 r t) := by
        intro z z'
        by_cases h1 : (prot.tree r).transcript xy.1 xy.2 z = t <;>
          by_cases h2 : (prot.tree r).transcript xy.1 xy.2 z' = t <;>
          by_cases h3 : z i ≠ z' i <;> simp [h1, h2, h3] <;> ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hdcm' : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if (prot.tree r).transcript xy.1 xy.2 x = t ∧ (prot.tree r).transcript xy.1 xy.2 y = t ∧ x i ≠ y i
          then unifZ.pmf x * unifZ.pmf y else 0) =
          ((prot.pLeaf xy.1 xy.2 r t) ^ 2 - (prot.dLeaf xy.1 xy.2 r i t) ^ 2) / 2 := by
        simpa only [NOFRandProtocol.pLeaf, NOFRandProtocol.dLeaf, unifZ] using hdcm
      rw [hdcm']
      ring
    have hreg_rew : regExp =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ t : Fin c → Bool, (prot.pLeaf xy.1 xy.2 r t) ^ 2 / hW xy.1 xy.2 r t := by
      dsimp only [regExp, nuDist]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hreg_rew]
    dsimp only [LHS_coll, predEnergy]
    rw [← mul_sub, ← mul_assoc, mul_comm 2 (1 / (n : ℝ)), mul_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm, ← mul_sub, hpt_id i xy r]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  -- Step 3: Prediction lower bound (1 - 2ε)^2 / (1 + lam) ≤ predEnergy
  have hpred_lb : (1 - 2 * ε) ^ 2 / (1 + lam) ≤ predEnergy := by
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    have hbias_ge : 1 - 2 * ε ≤
        (1 / (n : ℝ)) * ∑ i : Fin n,
          ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ t : Fin c → Bool, |prot.dLeaf xy.1 xy.2 r i t| := by
      have h1 : 1 - 2 * prot.avgSingletonError hn =
          (1 / (n : ℝ)) * ∑ i : Fin n,
            ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
              ∑ r : prot.R, prot.probR.pmf r *
                ∑ t : Fin c → Bool, sgn (prot.decide xy.1 xy.2 r t) * prot.dLeaf xy.1 xy.2 r i t := by
        have havg_rew : prot.avgSingletonError hn =
            (1 / (n : ℝ)) * ∑ i : Fin n,
              ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
                ∑ r : prot.R, prot.probR.pmf r *
                  ∑ z : Fin n → Bool, unifZ.pmf z *
                    (if prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) ≠ disj3 xy.1 xy.2 z
                     then (1 : ℝ) else 0) := by
          unfold NOFRandProtocol.avgSingletonError nuDist
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
        have hone : (1 : ℝ) =
            (1 / (n : ℝ)) * ∑ i : Fin n,
              ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
                ∑ r : prot.R, prot.probR.pmf r *
                  ∑ z : Fin n → Bool, unifZ.pmf z * (1 : ℝ) := by
          simp_rw [mul_one, unifZ.sum_one, mul_one, prot.probR.sum_one, mul_one, (muI n _).sum_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
          field_simp [hn']
        rw [havg_rew]
        conv_lhs => arg 1; rw [hone]
        rw [← mul_assoc, mul_comm 2 (1 / (n : ℝ)), mul_assoc, ← mul_sub]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hsupp : (muI n i).pmf xy = 0
        · simp [hsupp]
        have hsupp_pos : 0 < (muI n i).pmf xy :=
          lt_of_le_of_ne ((muI n i).nonneg xy) (Ne.symm hsupp)
        rw [mul_left_comm, ← mul_sub]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_left_comm, ← mul_sub]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        -- Expand ∑_t sgn(decide) * d_t into ∑_z unifZ z * (1 - 2 * error)
        have hd_expand :
            ∑ t : Fin c → Bool, sgn (prot.decide xy.1 xy.2 r t) * prot.dLeaf xy.1 xy.2 r i t =
            ∑ z : Fin n → Bool, unifZ.pmf z *
              (sgn (prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z)) *
                (if z i then (-1 : ℝ) else 1)) := by
          unfold NOFRandProtocol.dLeaf signedLeafBias
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single ((prot.tree r).transcript xy.1 xy.2 z)]
          · simp only [↓reduceIte]; ring
          · intro t _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hd_expand]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_left_comm, ← mul_sub, disj3_of_muI_support i hsupp_pos]
        congr 1
        cases prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) <;> cases z i <;>
          simp [sgn] <;> norm_num
      have h2 :
          (1 / (n : ℝ)) * ∑ i : Fin n,
            ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
              ∑ r : prot.R, prot.probR.pmf r *
                ∑ t : Fin c → Bool, sgn (prot.decide xy.1 xy.2 r t) * prot.dLeaf xy.1 xy.2 r i t ≤
          (1 / (n : ℝ)) * ∑ i : Fin n,
            ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
              ∑ r : prot.R, prot.probR.pmf r *
                ∑ t : Fin c → Bool, |prot.dLeaf xy.1 xy.2 r i t| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ => ?_) (prot.probR.nonneg r))
            ((muI n i).nonneg xy)) (by positivity)
        cases prot.decide xy.1 xy.2 r t <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul,
          neg_mul]
        · exact neg_le_abs _
        · exact le_abs_self _
      linarith
    -- Cauchy-Schwarz over the product index (i, xy, r, t)
    let Idx := Fin n × ((Fin n → Bool) × (Fin n → Bool)) × prot.R × (Fin c → Bool)
    let wt : Idx → ℝ := fun u => (1 / (n : ℝ)) * (muI n u.1).pmf u.2.1 * prot.probR.pmf u.2.2.1
    let dAbs : Idx → ℝ := fun u => |prot.dLeaf u.2.1.1 u.2.1.2 u.2.2.1 u.1 u.2.2.2|
    let hIdx : Idx → ℝ := fun u => hW u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2
    have hwt_nn : ∀ u : Idx, 0 ≤ wt u := fun u =>
      mul_nonneg (mul_nonneg (by positivity) ((muI n u.1).nonneg u.2.1)) (prot.probR.nonneg u.2.2.1)
    have hcs : (∑ u : Idx, wt u * dAbs u) ^ 2 ≤
        (∑ u : Idx, wt u * ((dAbs u) ^ 2 / hIdx u)) * (∑ u : Idx, wt u * hIdx u) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun u _ => mul_nonneg (hwt_nn u) (div_nonneg (sq_nonneg _) (hhW_pos _ _ _ _).le)
      · exact fun u _ => mul_nonneg (hwt_nn u) (hhW_pos _ _ _ _).le
      · intro u _
        have hhpos : 0 < hIdx u := hhW_pos _ _ _ _
        have heq : (wt u * dAbs u) ^ 2 = (wt u * ((dAbs u) ^ 2 / hIdx u)) * (wt u * hIdx u) := by
          field_simp [hhpos.ne']
        exact heq.le
    have hsum_dAbs : ∑ u : Idx, wt u * dAbs u =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
            ∑ r : prot.R, prot.probR.pmf r *
              ∑ t : Fin c → Bool, |prot.dLeaf xy.1 xy.2 r i t| := by
      simp only [Idx, Fintype.sum_prod_type, wt, dAbs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun xy _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
    have hsum_pred : ∑ u : Idx, wt u * ((dAbs u) ^ 2 / hIdx u) = predEnergy := by
      simp only [Idx, Fintype.sum_prod_type, wt, dAbs, hIdx, predEnergy, sq_abs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun xy _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
    have hsum_h : ∑ u : Idx, wt u * hIdx u ≤ 1 + lam := by
      have heq : ∑ u : Idx, wt u * hIdx u =
          (1 / (n : ℝ)) * ∑ i : Fin n,
            ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
              ∑ r : prot.R, prot.probR.pmf r *
                ∑ t : Fin c → Bool, hW xy.1 xy.2 r t := by
        simp only [Idx, Fintype.sum_prod_type, wt, hIdx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun xy _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ xy, (muI n i).pmf xy * ∑ r, prot.probR.pmf r * ∑ t, hW xy.1 xy.2 r t
          ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ xy, (muI n i).pmf xy * ∑ r, prot.probR.pmf r * (1 + lam) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hhW_sum xy.1 xy.2 r)
                  (prot.probR.nonneg r)) ((muI n i).nonneg xy)) (by positivity)
        _ = 1 + lam := by
            have h1 : ∀ i : Fin n, ∑ xy, (muI n i).pmf xy * ∑ r, prot.probR.pmf r * (1 + lam) = 1 + lam := by
              intro i
              have hr : ∑ r : prot.R, prot.probR.pmf r * (1 + lam) = 1 + lam := by
                rw [← Finset.sum_mul, prot.probR.sum_one, one_mul]
              simp_rw [hr, ← Finset.sum_mul, (muI n i).sum_one, one_mul]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
            field_simp [hn']
    rw [hsum_dAbs, hsum_pred] at hcs
    have hpred_nn : 0 ≤ predEnergy := by
      dsimp only [predEnergy]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun xy _ => mul_nonneg ((muI n i).nonneg xy)
          (Finset.sum_nonneg fun r _ => mul_nonneg (prot.probR.nonneg r)
            (Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (hhW_pos _ _ _ _).le)))
    have hsq_ge : (1 - 2 * ε) ^ 2 ≤ predEnergy * (1 + lam) := by
      have h1 : (1 - 2 * ε) ^ 2 ≤ (∑ u : Idx, wt u * dAbs u) ^ 2 := by
        rw [hsum_dAbs]
        exact pow_le_pow_left₀ (by linarith) hbias_ge 2
      rw [hsum_dAbs] at h1
      calc (1 - 2 * ε) ^ 2 ≤ predEnergy * (∑ u : Idx, wt u * hIdx u) := h1.trans hcs
        _ ≤ predEnergy * (1 + lam) := mul_le_mul_of_nonneg_left hsum_h hpred_nn
    exact (div_le_iff₀ (by linarith)).mpr hsq_ge
  -- Combine 2 * hcoll_lb, hLHS_id, and hpred_lb
  have hM2s : M ^ 2 * (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * c + s) := by
    dsimp [M]; rw [← pow_mul, mul_comm c 2, ← pow_add]
  have h2coll : (1 - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam)
      - (M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))
      - ((2 : ℝ) ^ (2 * c + s) / lam) * Real.exp (-L) ≤ regExp - predEnergy := by
    rw [← hLHS_id, ← hM2s]
    have hmul2 := mul_le_mul_of_nonneg_left hcoll_lb (by norm_num : (0 : ℝ) ≤ 2)
    have hL : 2 * (α / (1 + lam) - M / (2 * lam) * Real.exp (-2 * η ^ 2 * (n : ℝ)) -
        M ^ 2 * (2 : ℝ) ^ s / (2 * lam) * Real.exp (-L)) =
        (1 - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam)
          - (M / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))
          - (M ^ 2 * (2 : ℝ) ^ s / lam) * Real.exp (-L) := by
      dsimp [α]; ring
    linarith
  have hadd : (1 + (1 - 2 * ε) ^ 2 - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam) =
      (1 - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam) +
        (1 - 2 * ε) ^ 2 / (1 + lam) := by ring
  linarith

/-! ### Theorem 1(2) and 1(3): Asymptotic threshold and linear lower bound -/

/-- **Theorem 1(2) (Asymptotic Threshold).**
    For any fixed `ε ∈ [0, 1/2)` and any sequence of protocols and estimators with
    `(c_n + s_n) / n → 0`, `liminf_{n → ∞} E_{ν, r}[∑_t p_t^2 / q_t] ≥ 1 + (1 - 2ε)^2`. -/
theorem weighted_collision_prediction_asymptotic
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (c s : ℕ → ℕ)
    (prot : ∀ n, NOFRandProtocol (n + 1) (c n))
    (A : ∀ n, AuxEstimator (prot n) (s n))
    (herr : ∀ n, (prot n).avgSingletonError (Nat.succ_pos n) ≤ ε)
    (hsub : Tendsto (fun n => ((c n + s n : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0)) :
    ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2) ≤
      Filter.liminf (fun n => expectedRatioENN (prot n) (A n) (Nat.succ_pos n)) atTop := by
  -- Show that for every δ > 0, eventually `ofReal (1 + (1 - 2ε)^2 - δ) ≤ expectedRatioENN ...`
  have hev_delta : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop,
        ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2 - δ) ≤ expectedRatioENN (prot n) (A n) (Nat.succ_pos n) := by
    intro δ hδ
    -- Choose lam > 0 such that (1 + (1 - 2ε)^2) / (1 + lam) > 1 + (1 - 2ε)^2 - δ / 2
    set B : ℝ := 1 + (1 - 2 * ε) ^ 2
    have hB_pos : 0 < B := by dsimp [B]; positivity
    let lam : ℝ := δ / (4 * B)
    have hlam : 0 < lam := by positivity
    -- Let γ_n = (c n + s n + 1) / (n + 1) → 0
    let γ : ℕ → ℝ := fun n => ((c n + s n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hγ_tendsto : Tendsto γ atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hsum := hsub.add h1
      rw [add_zero] at hsum
      refine hsum.congr fun n => ?_
      dsimp [γ]; push_cast; ring
    have hγ_pos : ∀ n, 0 < γ n := fun n => by dsimp [γ]; positivity
    -- Choose threshold γ₀ > 0 small enough that:
    -- (1) γ₀^{1/8} < 1/2
    -- (2) (2 * γ₀^{1/8} + 6√2 * γ₀^{1/4}) / (1 + lam) < δ / 6
    -- (3) (1 / lam) * exp(2 ln 2 - γ₀^{-1/2}) < δ / 6
    -- (4) (1 / lam) * exp(ln 2 - 2 γ₀^{-3/4}) < δ / 6
    have hsmall : ∀ᶠ n in atTop,
        γ n < (1 / 4) ^ 8 ∧
        (2 * (γ n) ^ (1 / 8 : ℝ) + 6 * Real.sqrt 2 * (γ n) ^ (1 / 4 : ℝ)) / (1 + lam) ≤ δ / 6 ∧
        (1 / lam) * Real.exp (2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ))) ≤ δ / 6 ∧
        (1 / lam) * Real.exp (Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ))) ≤ δ / 6 := by
      have h1 : ∀ᶠ n in atTop, γ n < (1 / 4) ^ 8 :=
        hγ_tendsto.eventually (gt_mem_nhds (by norm_num))
      have h2 : ∀ᶠ n in atTop,
          (2 * (γ n) ^ (1 / 8 : ℝ) + 6 * Real.sqrt 2 * (γ n) ^ (1 / 4 : ℝ)) / (1 + lam) < δ / 6 := by
        have ht1 : Tendsto (fun n => (γ n) ^ (1 / 8 : ℝ)) atTop (nhds 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] using
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).continuousAt.tendsto.comp hγ_tendsto
        have ht2 : Tendsto (fun n => (γ n) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp hγ_tendsto
        have ht : Tendsto (fun n => (2 * (γ n) ^ (1 / 8 : ℝ) + 6 * Real.sqrt 2 * (γ n) ^ (1 / 4 : ℝ)) / (1 + lam))
            atTop (nhds 0) := by
          have := ((ht1.const_mul 2).add (ht2.const_mul (6 * Real.sqrt 2))).div_const (1 + lam)
          simpa using this
        exact ht.eventually (gt_mem_nhds (by positivity))
      have h3 : ∀ᶠ n in atTop,
          (1 / lam) * Real.exp (2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ))) < δ / 6 := by
        -- γ n < M₀ implies (γ n)^{-1/2} > M₀^{-1/2}
        let K := max 1 (2 * Real.log 2 - Real.log (lam * δ / 6) + 1)
        have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hev := hγ_tendsto.eventually (gt_mem_nhds (show 0 < K ^ (-2 : ℝ) by positivity))
        filter_upwards [hev] with n hn_lt
        have hinv : K < (γ n) ^ (-(1 / 2 : ℝ)) := by
          have h1' : (γ n) ^ (1 / 2 : ℝ) < K⁻¹ := by
            calc (γ n) ^ (1 / 2 : ℝ) < (K ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_lt_rpow (hγ_pos n).le hn_lt (by norm_num)
              _ = K ^ ((-2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hK_pos.le _ _).symm
              _ = K⁻¹ := by norm_num [Real.rpow_neg_one]
          rw [Real.rpow_neg (hγ_pos n).le]
          exact (lt_inv_comm₀ hK_pos (Real.rpow_pos_of_pos (hγ_pos n) _)).mpr h1'
        have hexp : 2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ)) < Real.log (lam * δ / 6) := by
          have hK_ge : 2 * Real.log 2 - Real.log (lam * δ / 6) + 1 ≤ K := le_max_right _ _
          linarith
        have hlt := Real.exp_lt_exp.mpr hexp
        rw [Real.exp_log (by positivity)] at hlt
        calc (1 / lam) * Real.exp (2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ)))
            < (1 / lam) * (lam * δ / 6) := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = δ / 6 := by field_simp [hlam.ne']
      have h4 : ∀ᶠ n in atTop,
          (1 / lam) * Real.exp (Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ))) < δ / 6 := by
        let K := max 1 ((Real.log 2 - Real.log (lam * δ / 6) + 1) / 2)
        have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hev := hγ_tendsto.eventually (gt_mem_nhds (show 0 < K ^ (-(4 / 3 : ℝ)) by positivity))
        filter_upwards [hev] with n hn_lt
        have hinv : K < (γ n) ^ (-(3 / 4 : ℝ)) := by
          have h1' : (γ n) ^ (3 / 4 : ℝ) < K⁻¹ := by
            calc (γ n) ^ (3 / 4 : ℝ) < (K ^ (-(4 / 3 : ℝ))) ^ (3 / 4 : ℝ) :=
                  Real.rpow_lt_rpow (hγ_pos n).le hn_lt (by norm_num)
              _ = K ^ ((-(4 / 3 : ℝ)) * (3 / 4 : ℝ)) := (Real.rpow_mul hK_pos.le _ _).symm
              _ = K⁻¹ := by norm_num [Real.rpow_neg_one]
          rw [Real.rpow_neg (hγ_pos n).le]
          exact (lt_inv_comm₀ hK_pos (Real.rpow_pos_of_pos (hγ_pos n) _)).mpr h1'
        have hexp : Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ)) < Real.log (lam * δ / 6) := by
          have hK_ge : (Real.log 2 - Real.log (lam * δ / 6) + 1) / 2 ≤ K := le_max_right _ _
          linarith
        have hlt := Real.exp_lt_exp.mpr hexp
        rw [Real.exp_log (by positivity)] at hlt
        calc (1 / lam) * Real.exp (Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ)))
            < (1 / lam) * (lam * δ / 6) := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = δ / 6 := by field_simp [hlam.ne']
      filter_upwards [h1, h2, h3, h4] with n h1' h2' h3' h4'
      exact ⟨h1', h2'.le, h3'.le, h4'.le⟩
    filter_upwards [hsmall] with n ⟨hγ_lt, hlin_err, hexp1, hexp2⟩
    let L : ℝ := ((n + 1 : ℕ) : ℝ) * (γ n) ^ (1 / 2 : ℝ)
    let η : ℝ := (γ n) ^ (1 / 8 : ℝ)
    have hL_pos : 0 < L := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (Real.rpow_pos_of_pos (hγ_pos n) _)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (hγ_pos n) _
    have hη_lt : η < 1 / 2 := by
      have h1 : η < ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_lt_rpow (hγ_pos n).le hγ_lt (by norm_num)
      have h2 : ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = 1 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hfin := weighted_collision_prediction_finite (Nat.succ_pos n) hε0 hε1 hlam hL_pos hη_pos
      hη_lt (prot n) (A n) (herr n)
    -- Bound the three error terms in hfin
    have hsqrtL : Real.sqrt (L / ((n + 1 : ℕ) : ℝ)) = (γ n) ^ (1 / 4 : ℝ) := by
      have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'
      rw [show L / ((n + 1 : ℕ) : ℝ) = (γ n) ^ (1 / 2 : ℝ) by dsimp [L]; field_simp [hn'],
        Real.sqrt_eq_rpow, ← Real.rpow_mul (hγ_pos n).le]
      norm_num
    have hcs1_ge : (1 : ℝ) ≤ ((c n + s n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hcs1_eq : ((c n + s n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * γ n := by
      dsimp [γ]
      have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'
      field_simp [hn']
    have ht1_le : ((2 : ℝ) ^ (2 * c n + s n) / lam) * Real.exp (-L) ≤ δ / 6 := by
      have h2pow : (2 : ℝ) ^ (2 * c n + s n) = Real.exp (((2 * c n + s n : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h2cs_le : ((2 * c n + s n : ℕ) : ℝ) ≤ 2 * ((c n + s n + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hL_eq : L = ((c n + s n + 1 : ℕ) : ℝ) * (γ n) ^ (-(1 / 2 : ℝ)) := by
        rw [hcs1_eq, mul_assoc, ← Real.rpow_one_add' (hγ_pos n).le (by norm_num)]
        dsimp [L]; norm_num
      have hexp_neg : 2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ)) ≤ 0 := by
        have hinv_ge : (4 : ℝ) ^ 4 < (γ n) ^ (-(1 / 2 : ℝ)) := by
          have h1' : (γ n) ^ (1 / 2 : ℝ) < ((4 : ℝ) ^ 4)⁻¹ := by
            calc (γ n) ^ (1 / 2 : ℝ) < ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_lt_rpow (hγ_pos n).le hγ_lt (by norm_num)
              _ = ((4 : ℝ) ^ 4)⁻¹ := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [Real.rpow_neg (hγ_pos n).le]
          exact (lt_inv_comm₀ (show (0 : ℝ) < (4 : ℝ) ^ 4 by norm_num) (Real.rpow_pos_of_pos (hγ_pos n) _)).mpr h1'
        have hlog2_le : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        norm_num at hinv_ge
        linarith
      have hmul_le : ((2 * c n + s n : ℕ) : ℝ) * Real.log 2 - L ≤
          2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ)) := by
        rw [hL_eq]
        have h1 : ((2 * c n + s n : ℕ) : ℝ) * Real.log 2 -
            ((c n + s n + 1 : ℕ) : ℝ) * (γ n) ^ (-(1 / 2 : ℝ)) ≤
            ((c n + s n + 1 : ℕ) : ℝ) * (2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ))) := by
          have := mul_le_mul_of_nonneg_right h2cs_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
          linarith
        have h2 : ((c n + s n + 1 : ℕ) : ℝ) * (2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ))) ≤
            1 * (2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonpos_right hcs1_ge hexp_neg
        linarith
      calc ((2 : ℝ) ^ (2 * c n + s n) / lam) * Real.exp (-L)
          = (1 / lam) * Real.exp (((2 * c n + s n : ℕ) : ℝ) * Real.log 2 - L) := by
            rw [h2pow, sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ (1 / lam) * Real.exp (2 * Real.log 2 - (γ n) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) (by positivity)
        _ ≤ δ / 6 := hexp1
    have ht2_le : ((2 : ℝ) ^ (c n) / lam) * Real.exp (-2 * η ^ 2 * ((n + 1 : ℕ) : ℝ)) ≤ δ / 6 := by
      have h2pow : (2 : ℝ) ^ (c n) = Real.exp ((c n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hc_le : (c n : ℝ) ≤ ((c n + s n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hη2_eq : 2 * η ^ 2 * ((n + 1 : ℕ) : ℝ) =
          ((c n + s n + 1 : ℕ) : ℝ) * (2 * (γ n) ^ (-(3 / 4 : ℝ))) := by
        rw [hcs1_eq]
        have hηsq : η ^ 2 = (γ n) ^ (1 / 4 : ℝ) := by
          dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hγ_pos n).le]; norm_num
        rw [hηsq]
        have hmul : γ n * (γ n) ^ (-(3 / 4 : ℝ)) = (γ n) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_one_add' (hγ_pos n).le (by norm_num)]; norm_num
        calc 2 * (γ n) ^ (1 / 4 : ℝ) * ((n + 1 : ℕ) : ℝ)
            = 2 * (γ n * (γ n) ^ (-(3 / 4 : ℝ))) * ((n + 1 : ℕ) : ℝ) := by rw [hmul]
          _ = ((n + 1 : ℕ) : ℝ) * γ n * (2 * (γ n) ^ (-(3 / 4 : ℝ))) := by ring
      have hexp_neg : Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ)) ≤ 0 := by
        have hinv_ge : (4 : ℝ) ^ 6 < (γ n) ^ (-(3 / 4 : ℝ)) := by
          have h1' : (γ n) ^ (3 / 4 : ℝ) < ((4 : ℝ) ^ 6)⁻¹ := by
            calc (γ n) ^ (3 / 4 : ℝ) < ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) :=
                  Real.rpow_lt_rpow (hγ_pos n).le hγ_lt (by norm_num)
              _ = ((4 : ℝ) ^ 6)⁻¹ := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [Real.rpow_neg (hγ_pos n).le]
          exact (lt_inv_comm₀ (show (0 : ℝ) < (4 : ℝ) ^ 6 by norm_num) (Real.rpow_pos_of_pos (hγ_pos n) _)).mpr h1'
        have hlog2_le : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        norm_num at hinv_ge
        linarith
      have hmul_le : (c n : ℝ) * Real.log 2 - 2 * η ^ 2 * ((n + 1 : ℕ) : ℝ) ≤
          Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ)) := by
        rw [hη2_eq]
        have h1 : (c n : ℝ) * Real.log 2 - ((c n + s n + 1 : ℕ) : ℝ) * (2 * (γ n) ^ (-(3 / 4 : ℝ))) ≤
            ((c n + s n + 1 : ℕ) : ℝ) * (Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ))) := by
          have := mul_le_mul_of_nonneg_right hc_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
          linarith
        have h2 : ((c n + s n + 1 : ℕ) : ℝ) * (Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ))) ≤
            1 * (Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonpos_right hcs1_ge hexp_neg
        linarith
      calc ((2 : ℝ) ^ (c n) / lam) * Real.exp (-2 * η ^ 2 * ((n + 1 : ℕ) : ℝ))
          = (1 / lam) * Real.exp ((c n : ℝ) * Real.log 2 - 2 * η ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
            rw [h2pow, sub_eq_add_neg, Real.exp_add]
            have : -(2 * η ^ 2 * ((n + 1 : ℕ) : ℝ)) = -2 * η ^ 2 * ((n + 1 : ℕ) : ℝ) := by ring
            rw [this]; ring
        _ ≤ (1 / lam) * Real.exp (Real.log 2 - 2 * (γ n) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) (by positivity)
        _ ≤ δ / 6 := hexp2
    have hB_lam : B - δ / 2 ≤ B / (1 + lam) := by
      rw [le_div_iff₀ (by linarith)]
      have hlamB : lam * B = δ / 4 := by dsimp [lam]; field_simp [hB_pos.ne']
      nlinarith
    have hreal_lb : B - δ ≤
        (B - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / ((n + 1 : ℕ) : ℝ))) / (1 + lam)
          - ((2 : ℝ) ^ (c n) / lam) * Real.exp (-2 * η ^ 2 * ((n + 1 : ℕ) : ℝ))
          - ((2 : ℝ) ^ (2 * c n + s n) / lam) * Real.exp (-L) := by
      rw [hsqrtL]
      have hsplit : (B - 2 * η - 6 * Real.sqrt 2 * (γ n) ^ (1 / 4 : ℝ)) / (1 + lam) =
          B / (1 + lam) - (2 * η + 6 * Real.sqrt 2 * (γ n) ^ (1 / 4 : ℝ)) / (1 + lam) := by ring
      rw [hsplit]
      linarith
    exact (ENNReal.ofReal_le_ofReal hreal_lb).trans hfin
  -- Deduce `ofReal (1 + (1 - 2ε)^2) ≤ liminf` from `hev_delta`
  have hle_liminf : ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2 - δ) ≤
        Filter.liminf (fun n => expectedRatioENN (prot n) (A n) (Nat.succ_pos n)) atTop := by
    intro δ hδ
    exact Filter.le_liminf_of_le (by isBoundedDefault) (hev_delta δ hδ)
  -- Take δ ↓ 0 in ENNReal
  by_contra hlt
  push_neg at hlt
  set L := Filter.liminf (fun n => expectedRatioENN (prot n) (A n) (Nat.succ_pos n)) atTop
  have hL_ne_top : L ≠ ⊤ := ne_top_of_lt hlt
  have hreal_lt : L.toReal < 1 + (1 - 2 * ε) ^ 2 := by
    have := ENNReal.toReal_strict_mono (ENNReal.ofReal_ne_top) hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set δ := (1 + (1 - 2 * ε) ^ 2 - L.toReal) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hle := hle_liminf δ hδ
  have htoReal := ENNReal.toReal_mono hL_ne_top hle
  have hpos' : 0 ≤ 1 + (1 - 2 * ε) ^ 2 - δ := by
    dsimp [δ]; linarith [ENNReal.toReal_nonneg (a := L)]
  rw [ENNReal.toReal_ofReal hpos'] at htoReal
  dsimp [δ] at htoReal
  linarith

/-- Any protocol with `c = 0` bits of communication has average singleton error exactly `1/2`. -/
theorem avgSingletonError_zero_comm {n : ℕ} (hn : 0 < n) (prot : NOFRandProtocol n 0) :
    prot.avgSingletonError hn = 1 / 2 := by
  let unifZ : ProbDist (Fin n → Bool) := ProbDist.uniform
  have hinner : ∀ (i : Fin n) (xy : (Fin n → Bool) × (Fin n → Bool)) (r : prot.R),
      0 < (muI n i).pmf xy →
      ∑ z : Fin n → Bool, unifZ.pmf z *
        (if prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) ≠ disj3 xy.1 xy.2 z
         then (1 : ℝ) else 0) = 1 / 2 := by
    intro i xy r hsupp
    have htr : ∀ z : Fin n → Bool, (prot.tree r).transcript xy.1 xy.2 z = Fin.elim0 :=
      fun z => Subsingleton.elim _ _
    let d := prot.decide xy.1 xy.2 r Fin.elim0
    have hcond : ∀ z : Fin n → Bool,
        (if prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) ≠ disj3 xy.1 xy.2 z
         then (1 : ℝ) else 0) = if z i = d then 1 else 0 := by
      intro z
      rw [htr z, disj3_of_muI_support i hsupp]
      change (if d ≠ !z i then (1 : ℝ) else 0) = if z i = d then 1 else 0
      cases d <;> cases z i <;> simp
    simp_rw [hcond]
    -- Exactly half of z : Fin n → Bool have z i = d
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z j => if j = i then !z i else z j
        invFun := fun z j => if j = i then !z i else z j
        left_inv := fun z => by ext j; by_cases h : j = i <;> simp [h]
        right_inv := fun z => by ext j; by_cases h : j = i <;> simp [h] }
    have hflip_sum : ∑ z : Fin n → Bool, unifZ.pmf z * (if z i = d then (1 : ℝ) else 0) =
        ∑ z : Fin n → Bool, unifZ.pmf z * (if z i ≠ d then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp flip]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hpmf : unifZ.pmf (flip z) = unifZ.pmf z := rfl
      rw [hpmf]
      dsimp [flip]
      simp only [↓reduceIte]
      cases d <;> cases z i <;> simp
    have htot : (∑ z : Fin n → Bool, unifZ.pmf z * (if z i = d then (1 : ℝ) else 0)) +
        (∑ z : Fin n → Bool, unifZ.pmf z * (if z i ≠ d then (1 : ℝ) else 0)) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans ∑ z : Fin n → Bool, unifZ.pmf z
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : z i = d <;> simp [h]
      · exact unifZ.sum_one
    linarith
  unfold NOFRandProtocol.avgSingletonError nuDist
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ xy : (Fin n → Bool) × (Fin n → Bool),
      (∑ i : Fin n, (muI n i).pmf xy) *
        ∑ r : prot.R, prot.probR.pmf r *
          ∑ z : Fin n → Bool, unifZ.pmf z *
            (if prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) ≠ disj3 xy.1 xy.2 z
             then (1 : ℝ) else 0)) =
      ∑ i : Fin n, ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
        ∑ r : prot.R, prot.probR.pmf r *
          ∑ z : Fin n → Bool, unifZ.pmf z *
            (if prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) ≠ disj3 xy.1 xy.2 z
             then (1 : ℝ) else 0) by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm]
  have hsum_i : ∀ i : Fin n,
      ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy *
        ∑ r : prot.R, prot.probR.pmf r *
          ∑ z : Fin n → Bool, unifZ.pmf z *
            (if prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) ≠ disj3 xy.1 xy.2 z
             then (1 : ℝ) else 0) = 1 / 2 := by
    intro i
    trans ∑ xy : (Fin n → Bool) × (Fin n → Bool), (muI n i).pmf xy * (1 / 2 : ℝ)
    · refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases h0 : (muI n i).pmf xy = 0
      · simp [h0]
      have hpos : 0 < (muI n i).pmf xy := lt_of_le_of_ne ((muI n i).nonneg xy) (Ne.symm h0)
      congr 1
      trans ∑ r : prot.R, prot.probR.pmf r * (1 / 2 : ℝ)
      · exact Finset.sum_congr rfl fun r _ => by rw [hinner i xy r hpos]
      · rw [← Finset.sum_mul, prot.probR.sum_one, one_mul]
    · rw [← Finset.sum_mul, (muI n i).sum_one, one_mul]
  simp_rw [hsum_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn']

set_option maxHeartbeats 400000 in
/-- **Theorem 1(3) (Linear Lower Bound).**
    For any fixed `ε ∈ [0, 1/2)` and `δ > 0`, there exists a constant `κ > 0` (depending only on
    `ε` and `δ`) such that every `n ≥ 1`, every `c`-bit NOF protocol `prot` with error at most `ε`
    on `(ν, Z)`, and every `s`-bit auxiliary estimator `A` with
    `E_{ν, r}[∑_t p_t^2 / q_t] ≤ 1 + (1 - 2ε)^2 - δ` satisfy `c + s ≥ κ * n`. -/
theorem weighted_collision_prediction_linear_lb
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (n c s : ℕ) (hn : 0 < n) (prot : NOFRandProtocol n c) (A : AuxEstimator prot s),
        prot.avgSingletonError hn ≤ ε →
        expectedRatioENN prot A hn ≤ ENNReal.ofReal (1 + (1 - 2 * ε) ^ 2 - δ) →
        κ * (n : ℝ) ≤ ((c + s : ℕ) : ℝ) := by
  -- Direct constructive proof from Theorem 1(1)!
  set B : ℝ := 1 + (1 - 2 * ε) ^ 2
  have hB_pos : 0 < B := by dsimp [B]; positivity
  -- Cap δ at B / 2 so that B - δ' ≥ B / 2 > 0
  set δ' : ℝ := min δ (B / 2)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hB_sub_pos : 0 < B - δ' := by
    have : δ' ≤ B / 2 := min_le_right _ _
    linarith
  let lam : ℝ := δ' / (4 * B)
  have hlam : 0 < lam := by positivity
  -- Choose a small positive threshold γ₀ > 0 such that if γ := (c + s + 1) / n ≤ γ₀
  -- then Theorem 1(1) gives expectedRatioENN > B - δ', contradiction!
  let K₁ : ℝ := max 1 (2 * Real.log 2 - Real.log (lam * δ' / 6) + 1)
  let K₂ : ℝ := max 1 ((Real.log 2 - Real.log (lam * δ' / 6) + 1) / 2)
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let γ_lin : ℝ := min ((δ' / (24 * (1 + lam))) ^ 8) ((δ' / (72 * Real.sqrt 2 * (1 + lam))) ^ 4)
  have hγ_lin : 0 < γ_lin := lt_min (by positivity) (by positivity)
  let γ₀ : ℝ := min ((1 / 4 : ℝ) ^ 8) (min γ_lin (min (K₁ ^ (-2 : ℝ)) (K₂ ^ (-(4 / 3 : ℝ))))) / 2
  have hγ₀_pos : 0 < γ₀ := by
    dsimp [γ₀]
    have : 0 < min ((1 / 4 : ℝ) ^ 8) (min γ_lin (min (K₁ ^ (-2 : ℝ)) (K₂ ^ (-(4 / 3 : ℝ))))) :=
      lt_min (by norm_num) (lt_min hγ_lin (lt_min (by positivity) (by positivity)))
    linarith
  refine ⟨γ₀ / 2, by positivity, ?_⟩
  intro n c s hn prot A herr hratio0
  have hratio : expectedRatioENN prot A hn ≤ ENNReal.ofReal (B - δ') :=
    hratio0.trans (ENNReal.ofReal_le_ofReal (by linarith))
  -- First, c ≥ 1 (otherwise error = 1/2 > ε)
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    have := avgSingletonError_zero_comm hn prot
    linarith
  -- Suppose for contradiction that (c + s : ℝ) < (γ₀ / 2) * n
  by_contra hlt
  push_neg at hlt
  have hcs1_le : ((c + s + 1 : ℕ) : ℝ) ≤ 2 * ((c + s : ℕ) : ℝ) := by
    have h1 : 1 ≤ c + s := by omega
    have h1r : (1 : ℝ) ≤ ((c + s : ℕ) : ℝ) := by exact_mod_cast h1
    have hadd : ((c + s + 1 : ℕ) : ℝ) = ((c + s : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  set γ : ℝ := ((c + s + 1 : ℕ) : ℝ) / (n : ℝ)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hγ_lt : γ < γ₀ := by
    dsimp [γ]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
    linarith
  have hγ_lt_min : γ < min ((1 / 4 : ℝ) ^ 8) (min γ_lin (min (K₁ ^ (-2 : ℝ)) (K₂ ^ (-(4 / 3 : ℝ))))) := by
    have hmin_pos : 0 < min ((1 / 4 : ℝ) ^ 8) (min γ_lin (min (K₁ ^ (-2 : ℝ)) (K₂ ^ (-(4 / 3 : ℝ))))) :=
      lt_min (by norm_num) (lt_min hγ_lin (lt_min (by positivity) (by positivity)))
    have : γ₀ < min ((1 / 4 : ℝ) ^ 8) (min γ_lin (min (K₁ ^ (-2 : ℝ)) (K₂ ^ (-(4 / 3 : ℝ))))) := by
      dsimp [γ₀]; linarith
    exact hγ_lt.trans this
  have hγ_48 : γ < (1 / 4 : ℝ) ^ 8 := lt_of_lt_of_le hγ_lt_min (min_le_left _ _)
  have hγ_r1 : γ < min γ_lin (min (K₁ ^ (-2 : ℝ)) (K₂ ^ (-(4 / 3 : ℝ)))) :=
    lt_of_lt_of_le hγ_lt_min (min_le_right _ _)
  have hγ_lin' : γ < γ_lin := lt_of_lt_of_le hγ_r1 (min_le_left _ _)
  have hγ_r2 : γ < min (K₁ ^ (-2 : ℝ)) (K₂ ^ (-(4 / 3 : ℝ))) := lt_of_lt_of_le hγ_r1 (min_le_right _ _)
  have hγ_K1 : γ < K₁ ^ (-2 : ℝ) := lt_of_lt_of_le hγ_r2 (min_le_left _ _)
  have hγ_K2 : γ < K₂ ^ (-(4 / 3 : ℝ)) := lt_of_lt_of_le hγ_r2 (min_le_right _ _)
  -- Apply Theorem 1(1) with L = n * γ^{1/2}, η = γ^{1/8}
  let L : ℝ := (n : ℝ) * γ ^ (1 / 2 : ℝ)
  let η : ℝ := γ ^ (1 / 8 : ℝ)
  have hL_pos : 0 < L := mul_pos (Nat.cast_pos.mpr hn) (Real.rpow_pos_of_pos hγ_pos _)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hγ_pos _
  have hη_lt : η < 1 / 2 := by
    have h1 : η < ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_lt_rpow hγ_pos.le hγ_48 (by norm_num)
    have h2 : ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hfin := weighted_collision_prediction_finite hn hε0 hε1 hlam hL_pos hη_pos hη_lt prot A herr
  -- Linear error term ≤ δ' / 6
  have hη_bound : 2 * η / (1 + lam) < δ' / 12 := by
    have h1 : γ < (δ' / (24 * (1 + lam))) ^ (8 : ℕ) := lt_of_lt_of_le hγ_lin' (min_le_left _ _)
    have h2 : η < ((δ' / (24 * (1 + lam))) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_lt_rpow hγ_pos.le h1 (by norm_num)
    have h3 : ((δ' / (24 * (1 + lam))) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = δ' / (24 * (1 + lam)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h3] at h2
    have hpos1 : (0 : ℝ) < 1 + lam := by linarith
    rw [div_lt_iff₀ hpos1]
    have hle1 : δ' / (24 * (1 + lam)) ≤ δ' / 24 :=
      div_le_div_of_nonneg_left hδ'.le (by norm_num) (by linarith)
    nlinarith
  have hsqrtL_eq : Real.sqrt (L / (n : ℝ)) = γ ^ (1 / 4 : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [show L / (n : ℝ) = γ ^ (1 / 2 : ℝ) by dsimp [L]; field_simp [hn'],
      Real.sqrt_eq_rpow, ← Real.rpow_mul hγ_pos.le]
    norm_num
  have hL_bound : 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ)) / (1 + lam) < δ' / 12 := by
    rw [hsqrtL_eq]
    have h1 : γ < (δ' / (72 * Real.sqrt 2 * (1 + lam))) ^ (4 : ℕ) :=
      lt_of_lt_of_le hγ_lin' (min_le_right _ _)
    have h2 : γ ^ (1 / 4 : ℝ) < ((δ' / (72 * Real.sqrt 2 * (1 + lam))) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow hγ_pos.le h1 (by norm_num)
    have h3 : ((δ' / (72 * Real.sqrt 2 * (1 + lam))) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) =
        δ' / (72 * Real.sqrt 2 * (1 + lam)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h3] at h2
    have hpos1 : (0 : ℝ) < 1 + lam := by linarith
    rw [div_lt_iff₀ hpos1]
    have hmul : 6 * Real.sqrt 2 * γ ^ (1 / 4 : ℝ) < (δ' / 12) / (1 + lam) := by
      have hpos : 0 < 6 * Real.sqrt 2 := by positivity
      have hlt2 := mul_lt_mul_of_pos_left h2 hpos
      have heq : 6 * Real.sqrt 2 * (δ' / (72 * Real.sqrt 2 * (1 + lam))) = (δ' / 12) / (1 + lam) := by
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2]
        ring
      linarith
    have hle1 : (δ' / 12) / (1 + lam) ≤ δ' / 12 :=
      div_le_self (by positivity) (by linarith)
    nlinarith
  -- Exponential terms < δ' / 6
  have hcs1_ge : (1 : ℝ) ≤ ((c + s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hcs1_eq : ((c + s + 1 : ℕ) : ℝ) = (n : ℝ) * γ := by
    dsimp [γ]; field_simp [(Nat.cast_pos.mpr hn).ne']
  have hexp1 : ((2 : ℝ) ^ (2 * c + s) / lam) * Real.exp (-L) < δ' / 6 := by
    have hinv : K₁ < γ ^ (-(1 / 2 : ℝ)) := by
      have h1' : γ ^ (1 / 2 : ℝ) < K₁⁻¹ := by
        calc γ ^ (1 / 2 : ℝ) < (K₁ ^ (-2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_lt_rpow hγ_pos.le hγ_K1 (by norm_num)
          _ = K₁⁻¹ := by rw [← Real.rpow_mul hK₁.le]; norm_num [Real.rpow_neg_one]
      rw [Real.rpow_neg hγ_pos.le]
      exact (lt_inv_comm₀ hK₁ (Real.rpow_pos_of_pos hγ_pos _)).mpr h1'
    have hlog_lt : 2 * Real.log 2 - γ ^ (-(1 / 2 : ℝ)) < Real.log (lam * δ' / 6) := by
      have : 2 * Real.log 2 - Real.log (lam * δ' / 6) + 1 ≤ K₁ := le_max_right _ _
      linarith
    have h2pow : (2 : ℝ) ^ (2 * c + s) = Real.exp (((2 * c + s : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h2cs_le : ((2 * c + s : ℕ) : ℝ) ≤ 2 * ((c + s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hL_eq : L = ((c + s + 1 : ℕ) : ℝ) * γ ^ (-(1 / 2 : ℝ)) := by
      rw [hcs1_eq, mul_assoc, ← Real.rpow_one_add' hγ_pos.le (by norm_num)]
      dsimp [L]; norm_num
    have hexp_neg : 2 * Real.log 2 - γ ^ (-(1 / 2 : ℝ)) ≤ 0 := by
      have hinv4 : (4 : ℝ) ^ 4 < γ ^ (-(1 / 2 : ℝ)) := by
        have h1' : γ ^ (1 / 2 : ℝ) < ((4 : ℝ) ^ 4)⁻¹ := by
          calc γ ^ (1 / 2 : ℝ) < ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_lt_rpow hγ_pos.le hγ_48 (by norm_num)
            _ = ((4 : ℝ) ^ 4)⁻¹ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [Real.rpow_neg hγ_pos.le]
        exact (lt_inv_comm₀ (show (0 : ℝ) < (4 : ℝ) ^ 4 by norm_num) (Real.rpow_pos_of_pos hγ_pos _)).mpr h1'
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      norm_num at hinv4; linarith
    have hmul_le : ((2 * c + s : ℕ) : ℝ) * Real.log 2 - L ≤ 2 * Real.log 2 - γ ^ (-(1 / 2 : ℝ)) := by
      rw [hL_eq]
      have h1 := mul_le_mul_of_nonneg_right h2cs_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      have h2 := mul_le_mul_of_nonpos_right hcs1_ge hexp_neg
      linarith
    have hlt' := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity)] at hlt'
    calc ((2 : ℝ) ^ (2 * c + s) / lam) * Real.exp (-L)
        = (1 / lam) * Real.exp (((2 * c + s : ℕ) : ℝ) * Real.log 2 - L) := by
          rw [h2pow, sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ (1 / lam) * Real.exp (2 * Real.log 2 - γ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) (by positivity)
      _ < (1 / lam) * (lam * δ' / 6) := mul_lt_mul_of_pos_left hlt' (by positivity)
      _ = δ' / 6 := by field_simp [hlam.ne']
  have hexp2 : ((2 : ℝ) ^ c / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ)) < δ' / 6 := by
    have hinv : K₂ < γ ^ (-(3 / 4 : ℝ)) := by
      have h1' : γ ^ (3 / 4 : ℝ) < K₂⁻¹ := by
        calc γ ^ (3 / 4 : ℝ) < (K₂ ^ (-(4 / 3 : ℝ))) ^ (3 / 4 : ℝ) :=
              Real.rpow_lt_rpow hγ_pos.le hγ_K2 (by norm_num)
          _ = K₂⁻¹ := by rw [← Real.rpow_mul hK₂.le]; norm_num [Real.rpow_neg_one]
      rw [Real.rpow_neg hγ_pos.le]
      exact (lt_inv_comm₀ hK₂ (Real.rpow_pos_of_pos hγ_pos _)).mpr h1'
    have hlog_lt : Real.log 2 - 2 * γ ^ (-(3 / 4 : ℝ)) < Real.log (lam * δ' / 6) := by
      have : (Real.log 2 - Real.log (lam * δ' / 6) + 1) / 2 ≤ K₂ := le_max_right _ _
      linarith
    have h2pow : (2 : ℝ) ^ c = Real.exp ((c : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hc_le : (c : ℝ) ≤ ((c + s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hη2_eq : 2 * η ^ 2 * (n : ℝ) = ((c + s + 1 : ℕ) : ℝ) * (2 * γ ^ (-(3 / 4 : ℝ))) := by
      rw [hcs1_eq]
      have hηsq : η ^ 2 = γ ^ (1 / 4 : ℝ) := by
        dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le]; norm_num
      rw [hηsq]
      have hmul : γ * γ ^ (-(3 / 4 : ℝ)) = γ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_one_add' hγ_pos.le (by norm_num)]; norm_num
      calc 2 * γ ^ (1 / 4 : ℝ) * (n : ℝ)
          = 2 * (γ * γ ^ (-(3 / 4 : ℝ))) * (n : ℝ) := by rw [hmul]
        _ = (n : ℝ) * γ * (2 * γ ^ (-(3 / 4 : ℝ))) := by ring
    have hexp_neg : Real.log 2 - 2 * γ ^ (-(3 / 4 : ℝ)) ≤ 0 := by
      have hinv6 : (4 : ℝ) ^ 6 < γ ^ (-(3 / 4 : ℝ)) := by
        have h1' : γ ^ (3 / 4 : ℝ) < ((4 : ℝ) ^ 6)⁻¹ := by
          calc γ ^ (3 / 4 : ℝ) < ((1 / 4 : ℝ) ^ (8 : ℕ)) ^ (3 / 4 : ℝ) :=
                Real.rpow_lt_rpow hγ_pos.le hγ_48 (by norm_num)
            _ = ((4 : ℝ) ^ 6)⁻¹ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [Real.rpow_neg hγ_pos.le]
        exact (lt_inv_comm₀ (show (0 : ℝ) < (4 : ℝ) ^ 6 by norm_num) (Real.rpow_pos_of_pos hγ_pos _)).mpr h1'
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      norm_num at hinv6; linarith
    have hmul_le : (c : ℝ) * Real.log 2 - 2 * η ^ 2 * (n : ℝ) ≤ Real.log 2 - 2 * γ ^ (-(3 / 4 : ℝ)) := by
      rw [hη2_eq]
      have h1 := mul_le_mul_of_nonneg_right hc_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      have h2 := mul_le_mul_of_nonpos_right hcs1_ge hexp_neg
      linarith
    have hlt' := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity)] at hlt'
    calc ((2 : ℝ) ^ c / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))
        = (1 / lam) * Real.exp ((c : ℝ) * Real.log 2 - 2 * η ^ 2 * (n : ℝ)) := by
          rw [h2pow, sub_eq_add_neg, Real.exp_add]
          have : -(2 * η ^ 2 * (n : ℝ)) = -2 * η ^ 2 * (n : ℝ) := by ring
          rw [this]; ring
      _ ≤ (1 / lam) * Real.exp (Real.log 2 - 2 * γ ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) (by positivity)
      _ < (1 / lam) * (lam * δ' / 6) := mul_lt_mul_of_pos_left hlt' (by positivity)
      _ = δ' / 6 := by field_simp [hlam.ne']
  -- Combine all bounds: RHS of hfin > B - δ' > 0, contradicting hratio!
  have hB_lam : B - δ' / 2 ≤ B / (1 + lam) := by
    rw [le_div_iff₀ (by linarith)]
    have hlamB : lam * B = δ' / 4 := by dsimp [lam]; field_simp [hB_pos.ne']
    nlinarith
  have hstrict :
      B - δ' <
        (B - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam)
          - ((2 : ℝ) ^ c / lam) * Real.exp (-2 * η ^ 2 * (n : ℝ))
          - ((2 : ℝ) ^ (2 * c + s) / lam) * Real.exp (-L) := by
    have hsplit : (B - 2 * η - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ))) / (1 + lam) =
        B / (1 + lam) - 2 * η / (1 + lam) - 6 * Real.sqrt 2 * Real.sqrt (L / (n : ℝ)) / (1 + lam) := by ring
    rw [hsplit]
    linarith
  have hle_enn := hfin.trans hratio
  have hle_r := (ENNReal.ofReal_le_ofReal_iff hB_sub_pos.le).mp hle_enn
  linarith only [hstrict, hle_r]

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

