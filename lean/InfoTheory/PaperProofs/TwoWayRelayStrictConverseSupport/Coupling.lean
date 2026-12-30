import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Mixture

/-! Mutual information of a finite pair with a bilinear coupling. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- First marginal. -/
def margA (P : ι × κ → ℝ) (i : ι) : ℝ := ∑ j, P (i, j)
/-- Second marginal. -/
def margB (P : ι × κ → ℝ) (j : κ) : ℝ := ∑ i, P (i, j)

/-- Mean of a vector-valued function. -/
noncomputable def meanv {M : Type*} [Fintype M] (P : M → ℝ) (a : M → V n) : V n := ∑ m, P m • a m

/-- Variance of a vector-valued function. -/
noncomputable def varv {M : Type*} [Fintype M] (P : M → ℝ) (a : M → V n) : ℝ :=
  ∑ m, P m * nsq (a m - meanv P a)

lemma margA_pos {P : ι × κ → ℝ} (hP : Wts P) (i : ι) : 0 < margA P i := by
  have : Nonempty κ := hP.nonempty.map Prod.snd
  exact Finset.sum_pos (fun j _ => hP.pos _) Finset.univ_nonempty

lemma margB_pos {P : ι × κ → ℝ} (hP : Wts P) (j : κ) : 0 < margB P j := by
  have : Nonempty ι := hP.nonempty.map Prod.fst
  exact Finset.sum_pos (fun i _ => hP.pos _) Finset.univ_nonempty

lemma margA_sum {P : ι × κ → ℝ} (hP : Wts P) : ∑ i, margA P i = 1 := by
  unfold margA; rw [← Fintype.sum_prod_type, hP.sum]

lemma margB_sum {P : ι × κ → ℝ} (hP : Wts P) : ∑ j, margB P j = 1 := by
  unfold margB; rw [← Fintype.sum_prod_type_right, hP.sum]

lemma dot_sum_left {M : Type*} [Fintype M] (c : M → ℝ) (a : M → V n) (z : V n) :
    dot (∑ m, c m • a m) z = ∑ m, c m * dot (a m) z := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

/-- Mutual information of a pair whose joint law has a bilinear coupling. -/
theorem mi_coupling {P : ι × κ → ℝ} (hP : Wts P) (x : ι → V n) (y : κ → V n) (f : ι → ℝ)
    (g : κ → ℝ) (q : ℝ) (hform : ∀ i j, Real.log (P (i, j)) = f i + g j - q * dot (x i) (y j)) :
    ∑ m, P m * (Real.log (P m) - Real.log (margA P m.1) - Real.log (margB P m.2)) ≤
      -q * (∑ m, P m * dot (x m.1) (y m.2) -
        dot (meanv P fun m => x m.1) (meanv P fun m => y m.2)) := by
  have hA := margA_pos hP
  have hB := margB_pos hP
  set L : ι × κ → ℝ := fun m =>
    Real.log (P m) - Real.log (margA P m.1) - Real.log (margB P m.2) with hL
  -- Gibbs' inequality for the product of the marginals
  have h1 : ∑ m : ι × κ, margA P m.1 * margB P m.2 * L m ≤ 0 := by
    have h2 : ∀ m : ι × κ, margA P m.1 * margB P m.2 * L m ≤ P m - margA P m.1 * margB P m.2 := by
      intro m
      have hAB := mul_pos (hA m.1) (hB m.2)
      have e : L m = Real.log (P m / (margA P m.1 * margB P m.2)) := by
        rw [Real.log_div (hP.pos m).ne' hAB.ne', Real.log_mul (hA _).ne' (hB _).ne']
        simp only [hL]; ring
      have h3 := Real.log_le_sub_one_of_pos (div_pos (hP.pos m) hAB)
      rw [e]
      calc _ ≤ margA P m.1 * margB P m.2 * (P m / (margA P m.1 * margB P m.2) - 1) :=
            mul_le_mul_of_nonneg_left h3 hAB.le
        _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hAB.ne', mul_one]
    refine (Finset.sum_le_sum fun m _ => h2 m).trans ?_
    rw [Finset.sum_sub_distrib, hP.sum, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, margB_sum hP, mul_one, margA_sum hP, sub_self, le_refl]
  -- marginal functions integrate equally
  have hmA : ∀ F : ι → ℝ, ∑ m : ι × κ, P m * F m.1 = ∑ m : ι × κ, margA P m.1 * margB P m.2 * F m.1 := by
    intro F
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, margB_sum hP, mul_one]; rfl
  have hmB : ∀ F : κ → ℝ, ∑ m : ι × κ, P m * F m.2 = ∑ m : ι × κ, margA P m.1 * margB P m.2 * F m.2 := by
    intro F
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, margA_sum hP, one_mul]; rfl
  have hLe : ∀ m : ι × κ, L m = (f m.1 - Real.log (margA P m.1)) + (g m.2 - Real.log (margB P m.2)) -
      q * dot (x m.1) (y m.2) := fun m => by
    simp only [hL]; rw [show P m = P (m.1, m.2) from rfl, hform]; ring
  have hdiff : ∑ m, P m * L m - ∑ m : ι × κ, margA P m.1 * margB P m.2 * L m =
      -q * (∑ m, P m * dot (x m.1) (y m.2) -
        ∑ m : ι × κ, margA P m.1 * margB P m.2 * dot (x m.1) (y m.2)) := by
    simp only [hLe, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have k1 := hmA f
    have k2 := hmA fun i => Real.log (margA P i)
    have k3 := hmB g
    have k4 := hmB fun j => Real.log (margB P j)
    have k5 : ∀ w : ι × κ → ℝ, ∑ m, w m * (q * dot (x m.1) (y m.2)) =
        q * ∑ m, w m * dot (x m.1) (y m.2) := fun w => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [k1, k2, k3, k4, k5 P, k5 fun m => margA P m.1 * margB P m.2]
    ring
  have hprod : ∑ m : ι × κ, margA P m.1 * margB P m.2 * dot (x m.1) (y m.2) =
      dot (meanv P fun m => x m.1) (meanv P fun m => y m.2) := by
    unfold meanv
    rw [dot_sum_left]
    simp only [dot_comm _ (∑ m : ι × κ, P m • y m.2), dot_sum_left]
    have e1 := hmA fun i => ∑ m : ι × κ, P m * dot (y m.2) (x i)
    rw [e1]
    have e2 : ∀ i, ∑ m : ι × κ, P m * dot (y m.2) (x i) = ∑ j, margB P j * dot (y j) (x i) := by
      intro i
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only
      rw [← Finset.sum_mul]; rfl
    simp only [e2]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, margB_sum hP, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [dot_comm]; ring
  rw [hprod] at hdiff
  linarith

/-- The covariance of the inputs is controlled by the variances of the two probe signals. -/
theorem neg_cov_le {M : Type*} [Fintype M] {P : M → ℝ} (hP : Wts P) (x y : M → V n) {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) :
    -(∑ m, P m * dot (x m) (y m) - dot (meanv P x) (meanv P y)) ≤
      (varv P (fun m => √γ • (x m - β • y m)) + varv P (fun m => √γ • (y m - β • x m))) /
        (2 * γ * (1 + β) ^ 2) := by
  have hg : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  set X := meanv P x
  set Y := meanv P y
  have m1 : ∀ (b : ℝ) (u w : M → V n), meanv P (fun m => √γ • (u m - b • w m)) =
      √γ • (meanv P u - b • meanv P w) := by
    intro b u w
    unfold meanv
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_sub, smul_smul]; congr 2 <;> ring
  have hcov : ∑ m, P m * dot (x m - X) (y m - Y) =
      ∑ m, P m * dot (x m) (y m) - dot X Y := by
    have e : ∀ m, P m * dot (x m - X) (y m - Y) =
        P m * dot (x m) (y m) - P m * dot (x m) Y - P m * dot (y m) X + P m * dot X Y := by
      intro m
      rw [sub_eq_add_neg (x m), sub_eq_add_neg (y m), dot_add_left, dot_add_right, dot_add_right,
        dot_neg_right, dot_comm (-X), dot_comm (-X), dot_neg_right, dot_neg_right, dot_comm (-Y),
        dot_neg_right]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum]
    rw [← dot_sum_left, ← dot_sum_left]
    change _ - dot X Y - dot Y X + 1 * dot X Y = _
    rw [dot_comm Y X]; ring
  rw [← hcov, le_div_iff₀ (by positivity)]
  unfold varv
  rw [m1, m1, ← Finset.sum_add_distrib, neg_mul, neg_le_iff_add_nonneg, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun m _ => ?_
  have e1 : √γ • (x m - β • y m) - √γ • (X - β • Y) = √γ • ((x m - X) - β • (y m - Y)) := by
    simp only [smul_sub]; abel
  have e2 : √γ • (y m - β • x m) - √γ • (Y - β • X) = √γ • ((y m - Y) - β • (x m - X)) := by
    simp only [smul_sub]; abel
  change 0 ≤ P m * nsq (√γ • (x m - β • y m) - √γ • (X - β • Y)) +
    P m * nsq (√γ • (y m - β • x m) - √γ • (Y - β • X)) + _
  rw [e1, e2, nsq_smul, nsq_smul, hg]
  set u := x m - X
  set w := y m - Y
  have h1 := nsq_nonneg (u + w)
  rw [nsq_add] at h1
  have h2 : nsq (u - β • w) = nsq u - 2 * β * dot u w + β ^ 2 * nsq w := by
    rw [nsq_sub, dot_smul_right, nsq_smul]; ring
  have h3 : nsq (w - β • u) = nsq w - 2 * β * dot u w + β ^ 2 * nsq u := by
    rw [nsq_sub, dot_smul_right, nsq_smul, dot_comm w u]; ring
  rw [h2, h3]
  have h4 : P m * (γ * (nsq u - 2 * β * dot u w + β ^ 2 * nsq w)) +
      P m * (γ * (nsq w - 2 * β * dot u w + β ^ 2 * nsq u)) + P m * dot u w * (2 * γ * (1 + β) ^ 2) =
      P m * (γ * ((1 + β ^ 2) * (nsq u + 2 * dot u w + nsq w))) := by ring
  rw [h4]
  have := hP.pos m
  positivity

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
