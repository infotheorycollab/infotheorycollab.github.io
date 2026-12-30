import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondMin

/-!
# The softmax rule at the critical scale (Theorem 6(1), achievability)
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-! ### Weak limit of the total score -/

theorem score_crit (hk : 1 ≤ k) {β : ℕ → Type} [∀ j, Fintype (β j)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) {τ : ℝ} (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ))
    {Q : ∀ j, DMC (Fin k) (β j)} (hQ : ∀ j, IsEpsLDP (ε j) (Q j)) {p : ℕ → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) atTop (𝓝 p₀.pmf)) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (hG : Tendsto (fun j => ((N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) • GM (Q j) (Real.exp (ε j) - 1)) atTop (𝓝 A)) :
    Tendsto (fun j => pushP (marg_nonneg' (Q j) (p j)) (marg_sum' (Q j) (p j)) (N j)
      fun y => ∑ r, (toLp 2 fun i => (Real.exp (ε j) - 1) * vS (Q j) (Real.exp (ε j) - 1) (y r) i : EuclideanSpace ℝ (Fin k))) atTop
      (𝓝 (gNP (fun l => ∑ i, A l i * p₀.pmf i) A)) := by
  have hs := tendsto_sqrt_natCast hN
  have hδ0 : ∀ j, 0 < Real.exp (ε j) - 1 := fun j => by linarith [Real.one_lt_exp_iff.mpr (hε j)]
  have hδ : Tendsto (fun j => Real.exp (ε j) - 1) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hs).mul hτ
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with j hj
    simp only [Function.comp]; rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
  have hb : Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) atTop (𝓝 (τ ^ 2)) := by
    refine (hτ.pow 2).congr fun j => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h3 : Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 3) atTop (𝓝 0) := by
    have := hb.mul hδ
    rw [mul_zero] at this
    exact this.congr fun j => by ring
  have hGe : ∀ l m, Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2 * GM (Q j) (Real.exp (ε j) - 1) l m) atTop (𝓝 (A l m)) :=
    fun l m => ((continuous_apply_apply l m).tendsto A).comp hG
  have hpi : ∀ i, Tendsto (fun j => (p j).pmf i) atTop (𝓝 (p₀.pmf i)) := fun i => (tendsto_pi_nhds.mp hp) i
  refine tendsto_pushM_dep hN (fun j a => marg_nonneg' (Q j) (p j) a) (fun j => marg_sum' (Q j) (p j))
    (c := fun j a => toLp 2 fun i => (Real.exp (ε j) - 1) * vS (Q j) (Real.exp (ε j) - 1) a i)
    (δ := fun j => Real.exp (ε j) - 1) hδ ?_ ?_ hA ?_
  · exact fun j a i => abs_x_le (hδ0 j) (vS_abs_le hk (hε j) (hQ j) a i)
  · intro l
    simp only [sc_mean hk (hε _)]
    refine (tendsto_finsetSum Finset.univ fun i _ => (hGe l i).mul (hpi i)).congr fun j => ?_
    unfold Gp
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro l m
    have h5 : Tendsto (fun j => (N j : ℝ) * ∑ a, outputMarginal (Q j) (p j).pmf a *
        ((Real.exp (ε j) - 1) * vS (Q j) (Real.exp (ε j) - 1) a l * ((Real.exp (ε j) - 1) * vS (Q j) (Real.exp (ε j) - 1) a m)) -
        (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2 * GM (Q j) (Real.exp (ε j) - 1) l m) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) h3
      have := sc_second hk (hε j) (hQ j) (p j) l m
      rw [Real.norm_eq_abs, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have h6 := h5.add (hGe l m)
    rw [zero_add] at h6
    exact h6.congr fun j => by ring

/-! ### Limiting risk profile -/

/-- Data-dependent part of the softmax loss, `lse z - p · z = -Σ p_j log softmax_j(z)`. -/
noncomputable def smL (p : Fin k → ℝ) (z : Fin k → ℝ) : ℝ := lse z - ∑ i, p i * z i

lemma continuous_smL (hk : 1 ≤ k) (p : Fin k → ℝ) : Continuous (smL p) :=
  (continuous_lse hk).sub (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))

lemma smL_nonneg (hk : 1 ≤ k) (p : ProbDist (Fin k)) (z : Fin k → ℝ) : 0 ≤ smL p.pmf z := by
  have : smL p.pmf z = ∑ i, p.pmf i * Lj i z := by
    unfold smL
    simp only [Lj_eq hk, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
  rw [this]; exact Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (Lj_nonneg hk i z)

/-- Convexity of `lse`, by the variational formula. -/
lemma lse_convex (hk : 1 ≤ k) (p : ProbDist (Fin k)) (z : Fin k → Fin k → ℝ) :
    lse (fun i => ∑ j, p.pmf j * z j i) ≤ ∑ j, p.pmf j * lse (z j) := by
  set w : Fin k → ℝ := fun i => ∑ j, p.pmf j * z j i with hw
  have h1 : ∀ j, Hs w + ∑ i, sm w i * z j i ≤ lse (z j) := by
    intro j
    have h := gibbs (smD hk w).1 (smD hk (z j))
    have e : ∑ i, (smD hk w).1.pmf i * -Real.log ((smD hk (z j)).1.pmf i) = lse (z j) - ∑ i, sm w i * z j i := by
      simp only [smD, log_sm hk, neg_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sm_sum hk, one_mul]
    rw [e] at h
    have h' : Hs w ≤ lse (z j) - ∑ i, sm w i * z j i := h
    linarith
  have h2 : lse w = ∑ j, p.pmf j * (Hs w + ∑ i, sm w i * z j i) := by
    have e1 : ∑ j, p.pmf j * ∑ i, sm w i * z j i = ∑ i, sm w i * w i := by
      simp only [hw, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    rw [e1, Hs_eq hk]; ring
  rw [h2]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (p.nonneg j)

lemma cenP_psd (hk : 1 ≤ k) : (cenP k).PosSemidef := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simp [cenP, eq_comm]
  · have e : star x ⬝ᵥ cenP k *ᵥ x = ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 / k := by
      simp only [dotProduct, Matrix.mulVec, cenP, Matrix.of_apply, star_trivial, Pi.star_apply, sub_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_sub, ← Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [← Finset.sum_mul]; ring
    rw [e, sub_nonneg, div_le_iff₀ hkr]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) x
    simp at this; linarith

lemma cen_split (a : ℝ) : a • cenP k + (a / k) • oneM k = a • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j; simp [cenP, oneM, Matrix.one_apply]; split_ifs <;> ring

/-- Pointwise comparison of the softmax profile with the vertex profiles. -/
lemma smL_le (hk : 1 ≤ k) (p : ProbDist (Fin k)) (a : ℝ) (x : Fin k → ℝ) :
    smL p.pmf (fun l => x l + ∑ i, (a • cenP k) l i * p.pmf i) ≤
      ∑ j, p.pmf j * Lj j (fun l => x l + (a • cenP k) l j) + a * (1 - ∑ i, p.pmf i ^ 2) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have e1 : (fun l => x l + ∑ i, (a • cenP k) l i * p.pmf i) = fun l => ∑ j, p.pmf j * (x l + (a • cenP k) l j) := by
    funext l
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := lse_convex hk p fun j l => x l + (a • cenP k) l j
  have e2 : ∀ l, ∑ i, (a • cenP k) l i * p.pmf i = a * (p.pmf l - 1 / k) := by
    intro l
    simp only [Matrix.smul_apply, cenP, Matrix.of_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, p.sum_one, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_one]
  have e3 : ∑ i, p.pmf i * (x i + ∑ i', (a • cenP k) i i' * p.pmf i') = ∑ i, p.pmf i * x i + a * (∑ i, p.pmf i ^ 2 - 1 / k) := by
    simp only [e2, mul_add, Finset.sum_add_distrib]
    congr 1
    have : ∀ i, p.pmf i * (a * (p.pmf i - 1 / k)) = a * p.pmf i ^ 2 - a * (1 / k) * p.pmf i := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]; ring
  have e4 : ∑ j, p.pmf j * Lj j (fun l => x l + (a • cenP k) l j) =
      ∑ j, p.pmf j * lse (fun l => x l + (a • cenP k) l j) - ∑ i, p.pmf i * x i - a * (1 - 1 / k) := by
    have : ∀ j, p.pmf j * Lj j (fun l => x l + (a • cenP k) l j) =
        p.pmf j * lse (fun l => x l + (a • cenP k) l j) - p.pmf j * x j - a * (1 - 1 / k) * p.pmf j := fun j => by
      rw [Lj_eq hk]; simp [cenP]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one, mul_one]
  unfold smL
  rw [e3, e4, e1]
  linarith

lemma lint_tr {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (m : Fin k → ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) :
    ∫⁻ z, ENNReal.ofReal (F z.ofLp) ∂(gN m A) = ∫⁻ x, ENNReal.ofReal (F fun l => x.ofLp l + m l) ∂(gN 0 A) := by
  have hofL : Continuous fun x : EuclideanSpace ℝ (Fin k) => x.ofLp := PiLp.continuous_ofLp 2 _
  have hF' : Measurable fun z : EuclideanSpace ℝ (Fin k) => ENNReal.ofReal (F z.ofLp) := (hF.comp hofL).measurable.ennreal_ofReal
  have hsh : Measurable fun x : EuclideanSpace ℝ (Fin k) => (toLp 2 (x.ofLp + m) : EuclideanSpace ℝ (Fin k)) :=
    ((PiLp.continuous_toLp 2 _).comp (hofL.add continuous_const)).measurable
  rw [gN_shift hA, lintegral_map hF' hsh]
  rfl

/-- Limiting data term of the softmax risk. -/
theorem lint_smL_le (hk : 1 ≤ k) (p : ProbDist (Fin k)) {a : ℝ} (ha : 0 ≤ a) (j₀ : Fin k) :
    ∫⁻ z, ENNReal.ofReal (smL p.pmf z.ofLp) ∂(gN (fun l => ∑ i, (a • cenP k) l i * p.pmf i) (a • cenP k)) ≤
      ENNReal.ofReal (critVal j₀ a + a * (1 - ∑ i, p.pmf i ^ 2)) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hpsd := (cenP_psd hk).smul ha
  have himp : 0 ≤ 1 - ∑ i, p.pmf i ^ 2 := by
    have : ∑ i, p.pmf i ^ 2 ≤ ∑ i, p.pmf i := Finset.sum_le_sum fun i _ => by
      have := probDist_le_one p i; nlinarith [p.nonneg i]
    rw [p.sum_one] at this; linarith
  have hc0 : 0 ≤ critVal j₀ a := integral_nonneg fun z => Real.log_nonneg (by
    have : 0 ≤ ∑ i ∈ Finset.univ.erase j₀, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j₀)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    linarith)
  rw [lint_tr hpsd _ (continuous_smL hk p.pmf)]
  have hj : ∀ j : Fin k, ∫⁻ x, ENNReal.ofReal (Lj j fun l => x.ofLp l + (a • cenP k) l j) ∂(gN 0 (a • cenP k)) = ENNReal.ofReal (critVal j₀ a) := by
    intro j
    rw [← (crit_values hk ha j₀).2 j]
    have h1 := lintegral_invariant hpsd (div_nonneg ha hkr.le) (fun l => (a • cenP k) l j) (a / k)
      (F := fun z => ENNReal.ofReal (Lj j z)) (continuous_Lj hk j).measurable.ennreal_ofReal (fun z c => by rw [Lj_add_const])
    rw [cen_split] at h1
    have e : (fun i => (a • cenP k) i j + a / k) = fun i => a * (if i = j then 1 else 0) := by
      funext i; simp [cenP]; split_ifs <;> ring
    rw [e] at h1
    rw [h1]
    exact (lint_tr hpsd (fun l => (a • cenP k) l j) (continuous_Lj hk j)).symm
  calc _ ≤ ∫⁻ x, (∑ j, ENNReal.ofReal (p.pmf j) * ENNReal.ofReal (Lj j fun l => x.ofLp l + (a • cenP k) l j) +
          ENNReal.ofReal (a * (1 - ∑ i, p.pmf i ^ 2))) ∂(gN 0 (a • cenP k)) := by
        refine lintegral_mono fun x => ?_
        have h1 := smL_le hk p a x.ofLp
        refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => mul_nonneg (p.nonneg j) (Lj_nonneg hk j _)) (mul_nonneg ha himp),
          ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (p.nonneg j) (Lj_nonneg hk j _)]
        congr 1; exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (p.nonneg j)
    _ = _ := by
        have hm : ∀ j : Fin k, Measurable fun x : EuclideanSpace ℝ (Fin k) => ENNReal.ofReal (Lj j fun l => x.ofLp l + (a • cenP k) l j) :=
          fun j => ((continuous_Lj hk j).comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin k) =>
            fun l => x.ofLp l + (a • cenP k) l j)).measurable.ennreal_ofReal
        rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun j _ => (hm j).const_mul _]
        simp only [lintegral_const_mul _ (hm _), hj, lintegral_const, measure_univ, mul_one]
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => p.nonneg j, p.sum_one, ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_add hc0 (mul_nonneg ha himp)]

/-! ### Tail control -/

noncomputable def DD (z : Fin k → ℝ) : ℝ := ∑ i, Real.exp |z i|

lemma DD_ge (z : Fin k → ℝ) (i : Fin k) : Real.exp |z i| ≤ DD z :=
  Finset.single_le_sum (f := fun i => Real.exp |z i|) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)

lemma abs_le_DD (z : Fin k → ℝ) (i : Fin k) : |z i| ≤ DD z :=
  (by linarith [Real.add_one_le_exp |z i|] : |z i| ≤ Real.exp |z i|).trans (DD_ge z i)

lemma smL_sq (hk : 1 ≤ k) (p : ProbDist (Fin k)) (z : Fin k → ℝ) :
    smL p.pmf z ^ 2 ≤ (2 * Real.log k ^ 2 + 16 * k) * DD z := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hD1 : 1 ≤ DD z := (Real.one_le_exp (abs_nonneg _)).trans (DD_ge z ⟨0, hk⟩)
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  set s := ∑ i, |z i| with hs
  have hzs : ∀ i, |z i| ≤ s := fun i => Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : smL p.pmf z ≤ Real.log k + 2 * s := by
    have a1 : lse z ≤ Real.log k + s := by
      unfold lse
      have : Zs z ≤ k * Real.exp s := by
        calc _ ≤ ∑ _i : Fin k, Real.exp s := Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ((le_abs_self _).trans (hzs i))
          _ = _ := by simp
      refine (Real.log_le_log (Zs_pos hk z) this).trans (le_of_eq ?_)
      rw [Real.log_mul hkr.ne' (Real.exp_pos _).ne', Real.log_exp]
    have a2 : -∑ i, p.pmf i * z i ≤ s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      calc _ ≤ |p.pmf i * z i| := neg_le_abs _
        _ = p.pmf i * |z i| := by rw [abs_mul, abs_of_nonneg (p.nonneg i)]
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (probDist_le_one p i)
    unfold smL; linarith
  have h2 : s ^ 2 ≤ k * ∑ i, |z i| ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) fun i => |z i|
    simpa using this
  have h3 : ∑ i, |z i| ^ 2 ≤ 2 * DD z := by
    unfold DD; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := Real.pow_div_factorial_le_exp _ (abs_nonneg (z i)) 2
    simp only [Nat.factorial] at this; push_cast at this; linarith
  have h4 : smL p.pmf z ^ 2 ≤ (Real.log k + 2 * s) ^ 2 := pow_le_pow_left₀ (smL_nonneg hk p z) h1 2
  have h5 : (Real.log k + 2 * s) ^ 2 ≤ 2 * Real.log k ^ 2 + 8 * s ^ 2 := by nlinarith [sq_nonneg (Real.log k - 2 * s)]
  have h6 : s ^ 2 ≤ k * (2 * DD z) := h2.trans (mul_le_mul_of_nonneg_left h3 hkr.le)
  have h7 : 2 * Real.log k ^ 2 ≤ 2 * Real.log k ^ 2 * DD z := le_mul_of_one_le_right (by positivity) hD1
  linarith

lemma smL_cut (hk : 1 ≤ k) (p p₀ : ProbDist (Fin k)) (z : Fin k → ℝ) {R : ℝ} (hR : 0 < R) :
    smL p.pmf z ≤ min (smL p₀.pmf z) R + ((2 * Real.log k ^ 2 + 16 * k) / R + ∑ i, |p.pmf i - p₀.pmf i|) * DD z := by
  have h1 : smL p.pmf z ≤ smL p₀.pmf z + (∑ i, |p.pmf i - p₀.pmf i|) * DD z := by
    have : smL p.pmf z - smL p₀.pmf z = ∑ i, -((p.pmf i - p₀.pmf i) * z i) := by
      unfold smL; rw [Finset.sum_neg_distrib]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    have h2 : ∑ i, -((p.pmf i - p₀.pmf i) * z i) ≤ (∑ i, |p.pmf i - p₀.pmf i|) * DD z := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_DD z i) (abs_nonneg _)
    linarith
  have h2 : smL p₀.pmf z ≤ min (smL p₀.pmf z) R + (2 * Real.log k ^ 2 + 16 * k) / R * DD z := by
    have h3 : smL p₀.pmf z ^ 2 / R ≤ (2 * Real.log k ^ 2 + 16 * k) / R * DD z := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (smL_sq hk p₀ z) hR.le
    have h0 := smL_nonneg hk p₀ z
    rcases le_total (smL p₀.pmf z) R with h | h
    · rw [min_eq_left h]; have : 0 ≤ smL p₀.pmf z ^ 2 / R := by positivity
      linarith
    · rw [min_eq_right h]
      have : smL p₀.pmf z ≤ smL p₀.pmf z ^ 2 / R := by rw [le_div_iff₀ hR]; nlinarith
      linarith
  linarith

lemma continuous_entropy : Continuous fun p : Fin k → ℝ => shannonEntropyNat p :=
  continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)

lemma scS_eq {α : Type*} [Fintype α] (Q : DMC (Fin k) α) (δ : ℝ) {n : ℕ} (y : Fin n → α) :
    scS Q δ y = (∑ r, (toLp 2 fun i => δ * vS Q δ (y r) i : EuclideanSpace ℝ (Fin k))).ofLp := by
  funext i; simp [scS]

/-- Risk of the softmax rule along a convergent sequence of parameters. -/
theorem soft_risk_limit (hk : 1 ≤ k) {β : ℕ → Type} [∀ j, Fintype (β j)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) {τ : ℝ} (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ))
    {Q : ∀ j, DMC (Fin k) (β j)} (hQ : ∀ j, IsEpsLDP (ε j) (Q j)) {p : ℕ → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) atTop (𝓝 p₀.pmf)) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 * Real.log 2) (j₀ : Fin k)
    (hG : Tendsto (fun j => ((N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) • GM (Q j) (Real.exp (ε j) - 1)) atTop (𝓝 (a • cenP k)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, expRisk (Q j) (N j) (fun y => smD hk (scS (Q j) (Real.exp (ε j) - 1) y)) (p j) ≤ critVal j₀ a + η := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hs := tendsto_sqrt_natCast hN
  have hδ : Tendsto (fun j => Real.exp (ε j) - 1) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hs).mul hτ
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with j hj
    simp only [Function.comp]; rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
  have hb : Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) atTop (𝓝 (τ ^ 2)) := by
    refine (hτ.pow 2).congr fun j => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hweak := score_crit hk hN hε hτ hQ hp ((cenP_psd hk).smul ha0) hG
  set K := 2 * Real.log k ^ 2 + 16 * k with hK
  have hK0 : 0 < K := by positivity
  set M := k * (2 * Real.exp ((τ ^ 2 + 1) * 2)) with hM
  have hM0 : 0 < M := by positivity
  set R := 4 * K * M / η with hR
  have hR0 : 0 < R := by positivity
  -- truncated data term
  let fB : BoundedContinuousFunction (EuclideanSpace ℝ (Fin k)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min (smL p₀.pmf z.ofLp) R)
      (((continuous_smL hk _).comp (PiLp.continuous_ofLp 2 _)).min continuous_const) R fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (smL_nonneg hk p₀ _) hR0.le)]; exact min_le_right _ _
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) fB
  have h1b : ∫ z, fB z ∂(gNP (fun l => ∑ i, (a • cenP k) l i * p₀.pmf i) (a • cenP k) : Measure _) ≤
      critVal j₀ a + a * (1 - ∑ i, p₀.pmf i ^ 2) := by
    have h2 : 0 ≤ critVal j₀ a + a * (1 - ∑ i, p₀.pmf i ^ 2) := by
      have hc0 : 0 ≤ critVal j₀ a := integral_nonneg fun z => Real.log_nonneg (by
        have : 0 ≤ ∑ i ∈ Finset.univ.erase j₀, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j₀)) :=
          Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        linarith)
      have himp : 0 ≤ 1 - ∑ i, p₀.pmf i ^ 2 := by
        have : ∑ i, p₀.pmf i ^ 2 ≤ ∑ i, p₀.pmf i := Finset.sum_le_sum fun i _ => by
          have := probDist_le_one p₀ i; nlinarith [p₀.nonneg i]
        rw [p₀.sum_one] at this; linarith
      positivity
    refine (le_of_eq (integral_eq_lintegral_of_nonneg_ae (f := fun z => fB z)
      (Eventually.of_forall fun z => le_min (smL_nonneg hk p₀ _) hR0.le) fB.continuous.aestronglyMeasurable)).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal h2 ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans (lint_smL_le hk p₀ ha0 j₀))
    exact min_le_left _ _
  have hent : Tendsto (fun j => shannonEntropyNat (p j).pmf) atTop (𝓝 (shannonEntropyNat p₀.pmf)) :=
    (continuous_entropy.tendsto _).comp hp
  have hl1 : Tendsto (fun j => ∑ i, |(p j).pmf i - p₀.pmf i|) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ => (((tendsto_pi_nhds.mp hp) i).sub_const (p₀.pmf i)).abs
    simpa using this
  have hlim := (hent.neg.add h1).add ((hl1.const_add (K / R)).mul_const M)
  have hval : -shannonEntropyNat p₀.pmf + ∫ z, fB z ∂(gNP (fun l => ∑ i, (a • cenP k) l i * p₀.pmf i) (a • cenP k) : Measure _) +
      (K / R + 0) * M < critVal j₀ a + η := by
    have h2 := impurity_absorb p₀ ha
    have h3 : (K / R + 0) * M = η / 4 := by rw [hR]; field_simp; ring
    rw [h3]; linarith
  filter_upwards [hlim.eventually_lt_const hval, hb.eventually_le_const (by linarith : τ ^ 2 < τ ^ 2 + 1),
    hδ.eventually_le_const (by norm_num : (0:ℝ) < 1)] with j hj hbj hδj
  have h0 := fun a => marg_nonneg' (Q j) (p j) a
  have hD : EE (outputMarginal (Q j) (p j).pmf) (N j) (fun y => DD (scS (Q j) (Real.exp (ε j) - 1) y)) ≤ M := by
    unfold DD
    rw [EE_sum]
    calc _ ≤ ∑ _i : Fin k, 2 * Real.exp ((τ ^ 2 + 1) * 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 := S_exp hk (hε j) (hQ j) (p j) (N j) zero_le_one (by linarith) i
          simp only [one_mul] at h2
          refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
          norm_num; linarith
      _ = _ := by simp [hM]
  rw [expRisk_eq_EE]
  simp only [klNat_soft hk]
  have hstep : EE (outputMarginal (Q j) (p j).pmf) (N j) (fun y => -shannonEntropyNat (p j).pmf +
      (lse (scS (Q j) (Real.exp (ε j) - 1) y) - ∑ i, (p j).pmf i * scS (Q j) (Real.exp (ε j) - 1) y i)) ≤
      -shannonEntropyNat (p j).pmf + EE (outputMarginal (Q j) (p j).pmf) (N j) (fun y => min (smL p₀.pmf (scS (Q j) (Real.exp (ε j) - 1) y)) R) +
        (K / R + ∑ i, |(p j).pmf i - p₀.pmf i|) * M := by
    refine (EE_mono h0 (g := fun y => (-shannonEntropyNat (p j).pmf + min (smL p₀.pmf (scS (Q j) (Real.exp (ε j) - 1) y)) R) +
      (K / R + ∑ i, |(p j).pmf i - p₀.pmf i|) * DD (scS (Q j) (Real.exp (ε j) - 1) y)) fun y => ?_).trans ?_
    · have := smL_cut hk (p j) p₀ (scS (Q j) (Real.exp (ε j) - 1) y) hR0
      unfold smL at this ⊢; linarith
    · rw [EE_add, EE_add, EE_const (marg_sum' (Q j) (p j)), EE_const_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hD ?_)
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine hstep.trans ?_
  have e : EE (outputMarginal (Q j) (p j).pmf) (N j) (fun y => min (smL p₀.pmf (scS (Q j) (Real.exp (ε j) - 1) y)) R) =
      ∫ z, fB z ∂(pushM (outputMarginal (Q j) (p j).pmf) (N j) fun y => ∑ r,
        (toLp 2 fun i => (Real.exp (ε j) - 1) * vS (Q j) (Real.exp (ε j) - 1) (y r) i : EuclideanSpace ℝ (Fin k))) := by
    rw [← EE_eq_integral h0]
    simp only [scS_eq]; rfl
  rw [e]; exact hj.le

/-- **Achievability at the critical scale** for every sequence of channels with isotropic limiting scores. -/
theorem crit_upper (hk : 1 ≤ k) {β : ℕ → Type} [∀ j, Fintype (β j)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) {τ : ℝ} (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ))
    {Q : ∀ j, DMC (Fin k) (β j)} (hQ : ∀ j, IsEpsLDP (ε j) (Q j)) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 * Real.log 2) (j₀ : Fin k)
    (hG : Tendsto (fun j => ((N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) • GM (Q j) (Real.exp (ε j) - 1)) atTop (𝓝 (a • cenP k)))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, minimaxRisk (Q j) (N j) ≤ ENNReal.ofReal (critVal j₀ a + η) := by
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.mp hcon)
  have h2 : ∀ n, ∃ p : ProbDist (Fin k), critVal j₀ a + η <
      expRisk (Q (φ n)) (N (φ n)) (fun y => smD hk (scS (Q (φ n)) (Real.exp (ε (φ n)) - 1) y)) p := by
    intro n
    have h3 := (not_le.mp (h1 n)).trans_le (iInf_le _ fun y => smD hk (scS (Q (φ n)) (Real.exp (ε (φ n)) - 1) y))
    obtain ⟨p, hp⟩ := lt_iSup_iff.mp h3
    exact ⟨p, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by
      by_contra h; push Not at h
      have hc0 : 0 ≤ critVal j₀ a := integral_nonneg fun z => Real.log_nonneg (by
        have : 0 ≤ ∑ i ∈ Finset.univ.erase j₀, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j₀)) :=
          Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        linarith)
      linarith)).mp hp⟩
  choose p hp using h2
  have hK : IsCompact {x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := isCompact_stdSimplex ℝ (Fin k)
  obtain ⟨x, hx, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun n => (p n).pmf) fun n => ⟨(p n).nonneg, (p n).sum_one⟩
  have hθ : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have h4 := soft_risk_limit hk (β := fun j => β (φ (ψ j))) (hN.comp hθ) (fun j => hε _) (hτ.comp hθ) (Q := fun j => Q (φ (ψ j)))
    (fun j => hQ _) (p := fun j => p (ψ j)) (p₀ := ⟨x, hx.1, hx.2⟩) hlim ha0 ha j₀ (hG.comp hθ) hη
  obtain ⟨j, hj⟩ := h4.exists
  exact absurd hj (not_le.mpr (hp (ψ j)))

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
