import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ShiftStructure
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianInterpTools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gaussian Interpolation Step for Lemma 1 (`lem:compare`, Step 2)

This module proves Step 2 of Lemma 1 (`gaussian_interp_smooth_diff`): for any `N ≥ 1`, `m ≥ 1`,
`v ∈ [0, 1]`, Hermitian contractions `H_0, ..., H_{m-1}` on `ℂ^N`, and `u : ℝ`, `δ > 0`, `β > 0`,
```
|E[Ψ(gaussQuadForm v H)] - E[Ψ(Re ZField v N H)]|
  ≤ (5 * (5040 / δ² + 8 * β / δ) + 4) * √((log(2 m²) + 1) / N).
```
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Partial Derivatives of `psiCutoff` and `psiGrad` -/

/-- `j`-th partial derivative `∂Ψ / ∂y_j` of `psiCutoff u δ β` at `y`. -/
def psiGrad {m : ℕ} (u δ β : ℝ) (y : Fin m → ℝ) (j : Fin m) : ℝ :=
  smoothCutoff1 ((smoothMax β y - u) / δ) * (softmaxW β y j / δ)

lemma abs_psiGrad_le {m : ℕ} (hm : 0 < m) (u : ℝ) {δ : ℝ} (hδ : 0 < δ) (β : ℝ)
    (y : Fin m → ℝ) (j : Fin m) :
    |psiGrad u δ β y j| ≤ 4 / δ := by
  unfold psiGrad
  rw [abs_mul, abs_div, abs_of_pos hδ, abs_of_nonneg (softmaxW_nonneg hm β y j)]
  have hsw : softmaxW β y j ≤ 1 := by
    calc softmaxW β y j ≤ ∑ k : Fin m, softmaxW β y k :=
          Finset.single_le_sum (fun k _ => softmaxW_nonneg hm β y k) (Finset.mem_univ j)
      _ = 1 := sum_softmaxW hm β y
  calc |smoothCutoff1 ((smoothMax β y - u) / δ)| * (softmaxW β y j / δ)
      ≤ 4 * (1 / δ) :=
        mul_le_mul (abs_smoothCutoff1_le _) (div_le_div_of_nonneg_right hsw hδ.le)
          (div_nonneg (softmaxW_nonneg hm β y j) hδ.le) (by norm_num)
    _ = 4 / δ := by ring

lemma hasDerivAt_psiCutoff_comp {m : ℕ} (hm : 0 < m) (u δ : ℝ) {β : ℝ} (hβ : 0 < β)
    {γ γ' : ℝ → Fin m → ℝ} {t : ℝ}
    (hγ : ∀ j : Fin m, HasDerivAt (fun s => γ s j) (γ' t j) t) :
    HasDerivAt (fun s => psiCutoff u δ β (γ s))
      (∑ j : Fin m, psiGrad u δ β (γ t) j * γ' t j) t := by
  have hsum_exp : HasDerivAt (fun s => ∑ j : Fin m, Real.exp (β * γ s j))
      (∑ j : Fin m, Real.exp (β * γ t j) * (β * γ' t j)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact ((hγ j).const_mul β).exp
  have hlog : HasDerivAt (fun s => smoothMax β (γ s))
      (∑ j : Fin m, softmaxW β (γ t) j * γ' t j) t := by
    unfold smoothMax
    have h1 := (hsum_exp.log (sum_exp_pos hm β (γ t)).ne').const_mul β⁻¹
    refine h1.congr_deriv ?_
    unfold softmaxW
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hβ.ne', (sum_exp_pos hm β (γ t)).ne']
  have hz : HasDerivAt (fun s => (smoothMax β (γ s) - u) / δ)
      ((∑ j : Fin m, softmaxW β (γ t) j * γ' t j) / δ) t :=
    (hlog.sub_const u).div_const δ
  have hcomp := (hasDerivAt_smoothCutoff _).comp t hz
  refine hcomp.congr_deriv ?_
  unfold psiGrad
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma hasDerivAt_psiGrad_comp {m : ℕ} (hm : 0 < m) (u δ : ℝ) {β : ℝ} (hβ : 0 < β)
    (j : Fin m) {γ γ' : ℝ → Fin m → ℝ} {t : ℝ}
    (hγ : ∀ k : Fin m, HasDerivAt (fun s => γ s k) (γ' t k) t) :
    HasDerivAt (fun s => psiGrad u δ β (γ s) j)
      (∑ k : Fin m, psiHess u δ β (γ t) j k * γ' t k) t := by
  have hsum_exp : HasDerivAt (fun s => ∑ k : Fin m, Real.exp (β * γ s k))
      (∑ k : Fin m, Real.exp (β * γ t k) * (β * γ' t k)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact ((hγ k).const_mul β).exp
  have hsm : HasDerivAt (fun s => smoothMax β (γ s))
      (∑ k : Fin m, softmaxW β (γ t) k * γ' t k) t := by
    unfold smoothMax
    have h1 := (hsum_exp.log (sum_exp_pos hm β (γ t)).ne').const_mul β⁻¹
    refine h1.congr_deriv ?_
    unfold softmaxW
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hβ.ne', (sum_exp_pos hm β (γ t)).ne']
  have hf1 : HasDerivAt (fun s => smoothCutoff1 ((smoothMax β (γ s) - u) / δ))
      (smoothCutoff2 ((smoothMax β (γ t) - u) / δ) *
        ((∑ k : Fin m, softmaxW β (γ t) k * γ' t k) / δ)) t :=
    (hasDerivAt_smoothCutoff1 _).comp t ((hsm.sub_const u).div_const δ)
  have hsw : HasDerivAt (fun s => softmaxW β (γ s) j)
      (∑ k : Fin m, smoothMaxHess β (γ t) j k * γ' t k) t := by
    unfold softmaxW
    have hnum : HasDerivAt (fun s => Real.exp (β * γ s j))
        (Real.exp (β * γ t j) * (β * γ' t j)) t := ((hγ j).const_mul β).exp
    have hq := hnum.div hsum_exp (sum_exp_pos hm β (γ t)).ne'
    refine hq.congr_deriv ?_
    have hden_ne : ∑ k : Fin m, Real.exp (β * γ t k) ≠ 0 := (sum_exp_pos hm β (γ t)).ne'
    unfold smoothMaxHess softmaxW
    have hterm : ∀ k : Fin m,
        β * ((if j = k then Real.exp (β * γ t j) / ∑ l, Real.exp (β * γ t l) else 0) -
          Real.exp (β * γ t j) / (∑ l, Real.exp (β * γ t l)) *
            (Real.exp (β * γ t k) / ∑ l, Real.exp (β * γ t l))) * γ' t k =
        (if k = j then β * (Real.exp (β * γ t j) / ∑ l, Real.exp (β * γ t l)) * γ' t j else 0) -
          (Real.exp (β * γ t j) / (∑ l, Real.exp (β * γ t l)) ^ 2) *
            (Real.exp (β * γ t k) * (β * γ' t k)) := by
      intro k; by_cases hjk : j = k
      · subst hjk; simp; ring
      · have hkj : k ≠ j := Ne.symm hjk; simp [hjk, hkj]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum]
    field_simp [hden_ne]
  unfold psiGrad
  refine (hf1.mul (hsw.div_const δ)).congr_deriv ?_
  unfold psiHess
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

lemma psiHess_symm {m : ℕ} (u δ β : ℝ) (y : Fin m → ℝ) (j k : Fin m) :
    psiHess u δ β y j k = psiHess u δ β y k j := by
  unfold psiHess smoothMaxHess
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceIte]
    ring

private lemma continuous_finsetSum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_psiHess {m : ℕ} (hm : 0 < m) (u δ β : ℝ) (j k : Fin m) :
    Continuous (fun y : Fin m → ℝ => psiHess u δ β y j k) := by
  have hsum_cont : Continuous (fun y : Fin m → ℝ => ∑ l : Fin m, Real.exp (β * y l)) :=
    continuous_finsetSum Finset.univ fun l _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply l))
  have hsm_cont : Continuous (fun y : Fin m → ℝ => smoothMax β y) :=
    continuous_const.mul (hsum_cont.log fun y => (sum_exp_pos hm β y).ne')
  have hsw_cont : ∀ l : Fin m, Continuous (fun y : Fin m → ℝ => softmaxW β y l) := fun l =>
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply l))).div hsum_cont
      fun y => (sum_exp_pos hm β y).ne'
  have hf1_cont : Continuous smoothCutoff1 :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff1 x).continuousAt
  have hf2_cont : Continuous smoothCutoff2 :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff2 x).continuousAt
  have hz_cont : Continuous (fun y : Fin m → ℝ => (smoothMax β y - u) / δ) :=
    (hsm_cont.sub continuous_const).div_const δ
  unfold psiHess smoothMaxHess
  refine ((hf2_cont.comp hz_cont).mul (((hsw_cont j).mul (hsw_cont k)).div_const _)).add ?_
  refine (hf1_cont.comp hz_cont).mul ((continuous_const.mul ?_).div_const _)
  have hite : Continuous (fun y : Fin m → ℝ => if j = k then softmaxW β y j else 0) := by
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]; exact hsw_cont k
    · simp only [hjk, ↓reduceIte]; exact continuous_const
  exact hite.sub ((hsw_cont j).mul (hsw_cont k))

/-! ### 1b. Gaussian Integrability and IBP Lemmas -/

private lemma integrable_exp_coord_stdGaussPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (c : ℝ) :
    Integrable (fun x : ι → ℝ => Real.exp (c * x p)) (stdGaussPi ι) := by
  have hmp := (measurePreserving_splitCoordEquiv p).symm
  have hme := (splitCoordEquiv p).symm.measurableEmbedding
  refine (hmp.integrable_comp_emb hme).mp ?_
  have hrew : (fun x : ι → ℝ => Real.exp (c * x p)) ∘ (splitCoordEquiv p).symm =
      fun y : ℝ × ({q : ι // q ≠ p} → ℝ) => Real.exp (c * y.1) * (1 : ℝ) := by
    funext ⟨a, r⟩; simp [splitCoordEquiv]
  rw [hrew]
  exact (integrable_exp_mul_gaussianReal c).mul_prod (integrable_const (1 : ℝ))

private lemma integrable_abs_coord_stdGaussPi {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) :
    Integrable (fun x : ι → ℝ => |x p|) (stdGaussPi ι) := by
  have hdom : Integrable (fun x : ι → ℝ => Real.exp (1 * x p) + Real.exp ((-1) * x p))
      (stdGaussPi ι) :=
    (integrable_exp_coord_stdGaussPi p 1).add (integrable_exp_coord_stdGaussPi p (-1))
  refine hdom.mono' ((continuous_abs.measurable.comp (measurable_pi_apply p)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs, one_mul, neg_one_mul]
  rcases le_or_gt 0 (x p) with hnn | hlt
  · rw [abs_of_nonneg hnn]
    linarith [Real.add_one_le_exp (x p), Real.exp_pos (-x p)]
  · rw [abs_of_neg hlt]
    linarith [Real.add_one_le_exp (-x p), Real.exp_pos (x p)]

private lemma integrable_sq_coord_stdGaussPi {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) :
    Integrable (fun x : ι → ℝ => (x p) ^ 2) (stdGaussPi ι) := by
  have hdom : Integrable (fun x : ι → ℝ => 2 * (Real.exp (1 * x p) + Real.exp ((-1) * x p)))
      (stdGaussPi ι) :=
    ((integrable_exp_coord_stdGaussPi p 1).add (integrable_exp_coord_stdGaussPi p (-1))).const_mul 2
  refine hdom.mono' (((measurable_pi_apply p).pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul, neg_one_mul]
  have h2 : |x p| ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp |x p| :=
    Real.pow_div_factorial_le_exp |x p| (abs_nonneg _) 2
  have hexp : Real.exp |x p| ≤ Real.exp (x p) + Real.exp (-x p) := by
    rcases le_or_gt 0 (x p) with hnn | hlt
    · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (-x p)]
    · rw [abs_of_neg hlt]; linarith [Real.exp_pos (x p)]
  have hsq : |x p| ^ 2 = (x p) ^ 2 := sq_abs _
  rw [hsq] at h2
  norm_num at h2
  linarith

private lemma integrable_abs_mul_coord_stdGaussPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) :
    Integrable (fun x : ι → ℝ => |x p * x q|) (stdGaussPi ι) := by
  have hdom : Integrable (fun x : ι → ℝ => (x p) ^ 2 + (x q) ^ 2) (stdGaussPi ι) :=
    (integrable_sq_coord_stdGaussPi p).add (integrable_sq_coord_stdGaussPi q)
  refine hdom.mono'
    ((continuous_abs.measurable.comp ((measurable_pi_apply p).mul (measurable_pi_apply q))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_mul]
  nlinarith [sq_nonneg (|x p| - |x q|), sq_abs (x p), sq_abs (x q)]

private lemma hasDerivAt_quadForm_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAsym : A.IsHermitian) (hAdiag : ∀ a, A a a = 0)
    (h : ι → ℝ) (p : ι) (s : ℝ) :
    HasDerivAt (fun r => dotProduct (Function.update h p r) (A.mulVec (Function.update h p r)))
      (2 * (A.mulVec (Function.update h p s)) p) s := by
  have hrew : ∀ r : ℝ,
      dotProduct (Function.update h p r) (A.mulVec (Function.update h p r)) =
      2 * (A.mulVec h) p * r +
        ∑ a ∈ Finset.univ.erase p, ∑ b ∈ Finset.univ.erase p, A a b * h a * h b := by
    intro r
    change ∑ a : ι, Function.update h p r a * ∑ b : ι, A a b * Function.update h p r b = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [Function.update_self]
    have h1 : r * ∑ b : ι, A p b * Function.update h p r b = r * (A.mulVec h) p := by
      congr 1; change ∑ b : ι, A p b * Function.update h p r b = ∑ b : ι, A p b * h b
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbp : b = p
      · subst hbp; simp [hAdiag]
      · simp [Function.update_of_ne hbp]
    have h2 : ∑ a ∈ Finset.univ.erase p, Function.update h p r a *
        ∑ b : ι, A a b * Function.update h p r b =
        r * (A.mulVec h) p +
          ∑ a ∈ Finset.univ.erase p, ∑ b ∈ Finset.univ.erase p, A a b * h a * h b := by
      have hterm : ∀ a ∈ Finset.univ.erase p,
          Function.update h p r a * ∑ b : ι, A a b * Function.update h p r b =
          r * (A p a * h a) + ∑ b ∈ Finset.univ.erase p, A a b * h a * h b := by
        intro a ha
        have hap : a ≠ p := (Finset.mem_erase.mp ha).1
        rw [Function.update_of_ne hap, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          Function.update_self, mul_add, Finset.mul_sum]
        have hsym_ap : A a p = A p a := by
          have := congrFun (congrFun hAsym a) p; simpa [Matrix.conjTranspose_apply] using this.symm
        congr 1
        · rw [hsym_ap]; ring
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hbp : b ≠ p := (Finset.mem_erase.mp hb).1
          rw [Function.update_of_ne hbp]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      change ∑ a ∈ Finset.univ.erase p, A p a * h a = ∑ a : ι, A p a * h a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hAdiag p, zero_mul, zero_add]
    rw [h1, h2]; ring
  simp_rw [hrew]
  have hmul_eq : (A.mulVec (Function.update h p s)) p = (A.mulVec h) p := by
    change ∑ b : ι, A p b * Function.update h p s b = ∑ b : ι, A p b * h b
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hbp : b = p
    · subst hbp; simp [hAdiag]
    · simp [Function.update_of_ne hbp]
  rw [hmul_eq]
  simpa using (((hasDerivAt_id s).const_mul (2 * (A.mulVec h) p)).add_const
    (∑ a ∈ Finset.univ.erase p, ∑ b ∈ Finset.univ.erase p, A a b * h a * h b))

/-- Gaussian IBP in `h` for the quadratic-form term in Step 2 of Lemma 1. -/
private lemma ibp_quadForm_term {N m : ℕ} (hm : 0 < m)
    (H : Fin m → Matrix (Fin N) (Fin N) ℂ) (hH_herm : ∀ j, (H j).IsHermitian)
    (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (t : ℝ) (c : Fin m → ℝ) (j : Fin m) :
    let ι := Fin N ⊕ Fin N
    let T : Fin m → Matrix ι ι ℝ := fun k => realBlock N (H k)
    let Xh : (ι → ℝ) → Fin m → ℝ := fun h k => Real.sqrt t * dotProduct h ((T k).mulVec h) + c k
    ∫ h : ι → ℝ, psiGrad u δ β (Xh h) j * dotProduct h ((T j).mulVec h) ∂(stdGaussPi ι) =
      2 * Real.sqrt t * ∑ k : Fin m,
        ∫ h : ι → ℝ, psiHess u δ β (Xh h) j k * dotProduct h ((T j * T k).mulVec h) ∂(stdGaussPi ι) := by
  intro ι T Xh
  have hT_sym : ∀ k, (T k).IsHermitian := fun k => realBlock_isSymmetric (hH_herm k)
  have hT_diag : ∀ k a, T k a a = 0 := fun k a => realBlock_diag_zero N (H k) a
  have hXh_cont : Continuous Xh := by
    refine continuous_pi fun k => (continuous_const.mul ?_).add continuous_const
    change Continuous (fun h : ι → ℝ => ∑ a : ι, h a * ∑ b : ι, T k a b * h b)
    exact continuous_finsetSum Finset.univ fun a _ =>
      (continuous_apply a).mul (continuous_finsetSum Finset.univ fun b _ =>
        continuous_const.mul (continuous_apply b))
  have hgrad_cont : Continuous (fun h : ι → ℝ => psiGrad u δ β (Xh h) j) := by
    have hsum_cont : Continuous (fun y : Fin m → ℝ => ∑ l : Fin m, Real.exp (β * y l)) :=
      continuous_finsetSum Finset.univ fun l _ =>
        Real.continuous_exp.comp (continuous_const.mul (continuous_apply l))
    have hsm_cont : Continuous (fun y : Fin m → ℝ => smoothMax β y) :=
      continuous_const.mul (hsum_cont.log fun y => (sum_exp_pos hm β y).ne')
    have hsw_cont : Continuous (fun y : Fin m → ℝ => softmaxW β y j) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))).div hsum_cont
        fun y => (sum_exp_pos hm β y).ne'
    have hf1_cont : Continuous smoothCutoff1 :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff1 x).continuousAt
    exact (((hf1_cont.comp ((hsm_cont.sub continuous_const).div_const δ)).mul
      (hsw_cont.div_const δ))).comp hXh_cont
  have hhess_cont : ∀ k : Fin m, Continuous (fun h : ι → ℝ => psiHess u δ β (Xh h) j k) :=
    fun k => (continuous_psiHess hm u δ β j k).comp hXh_cont
  have hhess_le : ∀ (h : ι → ℝ) (k : Fin m),
      |psiHess u δ β (Xh h) j k| ≤ 5040 / δ ^ 2 + 8 * β / δ := fun h k => by
    calc |psiHess u δ β (Xh h) j k|
        ≤ ∑ k' : Fin m, |psiHess u δ β (Xh h) j k'| :=
          Finset.single_le_sum (f := fun k' => |psiHess u δ β (Xh h) j k'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ j' : Fin m, ∑ k' : Fin m, |psiHess u δ β (Xh h) j' k'| :=
          Finset.single_le_sum (f := fun j' => ∑ k' : Fin m, |psiHess u δ β (Xh h) j' k'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ 5040 / δ ^ 2 + 8 * β / δ := sum_abs_psiHess_le hm u hδ hβ (Xh h)
  -- Expand dotProduct h ((T j).mulVec h) = ∑ p, ∑ q, T j p q * (h p * h q)
  have hexp : ∀ h : ι → ℝ, psiGrad u δ β (Xh h) j * dotProduct h ((T j).mulVec h) =
      ∑ p : ι, ∑ q : ι, T j p q * (h p * (h q * psiGrad u δ β (Xh h) j)) := by
    intro h
    change psiGrad u δ β (Xh h) j * (∑ p : ι, h p * ∑ q : ι, T j p q * h q) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hexp]
  have hint_pq : ∀ p q : ι,
      Integrable (fun h : ι → ℝ => h p * (h q * psiGrad u δ β (Xh h) j)) (stdGaussPi ι) := by
    intro p q
    have hdom : Integrable (fun h : ι → ℝ => (4 / δ) * |h p * h q|) (stdGaussPi ι) :=
      (integrable_abs_mul_coord_stdGaussPi p q).const_mul (4 / δ)
    refine hdom.mono'
      (((continuous_apply p).mul ((continuous_apply q).mul hgrad_cont)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, ← mul_assoc, abs_mul]
    calc |h p * h q| * |psiGrad u δ β (Xh h) j|
        ≤ |h p * h q| * (4 / δ) :=
          mul_le_mul_of_nonneg_left (abs_psiGrad_le hm u hδ β (Xh h) j) (abs_nonneg _)
      _ = (4 / δ) * |h p * h q| := mul_comm _ _
  rw [integral_finsetSum _ fun p _ =>
        integrable_finsetSum _ fun q _ => (hint_pq p q).const_mul (T j p q)]
  have hterm_ibp : ∀ p : ι,
      ∫ h : ι → ℝ, ∑ q : ι, T j p q * (h p * (h q * psiGrad u δ β (Xh h) j)) ∂(stdGaussPi ι) =
      ∑ q : ι, T j p q *
        ∫ h : ι → ℝ, h q * (∑ k : Fin m, psiHess u δ β (Xh h) j k *
          (Real.sqrt t * (2 * ((T k).mulVec h) p))) ∂(stdGaussPi ι) := by
    intro p
    rw [integral_finsetSum _ fun q _ => (hint_pq p q).const_mul (T j p q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul]
    by_cases hpq : p = q
    · subst hpq; simp [hT_diag j p]
    · congr 1
      have hqp : q ≠ p := Ne.symm hpq
      refine gaussian_ibp_pi p
        (F := fun h => h q * psiGrad u δ β (Xh h) j)
        (F' := fun h => h q * ∑ k : Fin m, psiHess u δ β (Xh h) j k *
          (Real.sqrt t * (2 * ((T k).mulVec h) p))) ?_ ?_ (hint_pq p q) ?_ ?_
      · intro h s
        have hq_const : (fun r => Function.update h p r q * psiGrad u δ β (Xh (Function.update h p r)) j) =
            fun r => h q * psiGrad u δ β (Xh (Function.update h p r)) j := by
          funext r; rw [Function.update_of_ne hqp]
        rw [hq_const, Function.update_of_ne hqp]
        refine HasDerivAt.const_mul (h q) ?_
        refine hasDerivAt_psiGrad_comp hm u δ hβ j
          (γ := fun r => Xh (Function.update h p r))
          (γ' := fun r k => Real.sqrt t * (2 * ((T k).mulVec (Function.update h p r)) p)) fun k => ?_
        exact ((hasDerivAt_quadForm_update (hT_sym k) (hT_diag k) h p s).const_mul (Real.sqrt t)).add_const (c k)
      · intro h
        have hupd : Continuous (fun s : ℝ => Function.update h p s) :=
          continuous_pi fun a => by
            by_cases hap : a = p
            · subst hap; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hap]; exact continuous_const
        have hF'_cont : Continuous (fun x : ι → ℝ =>
            x q * ∑ k : Fin m, psiHess u δ β (Xh x) j k *
              (Real.sqrt t * (2 * ((T k).mulVec x) p))) :=
          (continuous_apply q).mul (continuous_finsetSum Finset.univ fun k _ =>
            (hhess_cont k).mul (continuous_const.mul (continuous_const.mul
              (continuous_finsetSum Finset.univ fun b _ =>
                continuous_const.mul (continuous_apply b)))))
        exact hF'_cont.comp hupd
      · -- Integrability of F'
        have hC : 0 ≤ 5040 / δ ^ 2 + 8 * β / δ := by positivity
        have hterm_int : ∀ k : Fin m, ∀ b : ι,
            Integrable (fun h : ι → ℝ =>
              (5040 / δ ^ 2 + 8 * β / δ) * (Real.sqrt t * (2 * |T k p b|)) * |h q * h b|)
              (stdGaussPi ι) := fun k b =>
          (integrable_abs_mul_coord_stdGaussPi q b).const_mul _
        have hdom : Integrable (fun h : ι → ℝ =>
            ∑ k : Fin m, ∑ b : ι,
              (5040 / δ ^ 2 + 8 * β / δ) * (Real.sqrt t * (2 * |T k p b|)) * |h q * h b|)
            (stdGaussPi ι) :=
          integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hterm_int k b
        have hF'_cont : Continuous (fun x : ι → ℝ =>
            x q * ∑ k : Fin m, psiHess u δ β (Xh x) j k *
              (Real.sqrt t * (2 * ((T k).mulVec x) p))) :=
          (continuous_apply q).mul (continuous_finsetSum Finset.univ fun k _ =>
            (hhess_cont k).mul (continuous_const.mul (continuous_const.mul
              (continuous_finsetSum Finset.univ fun b _ =>
                continuous_const.mul (continuous_apply b)))))
        refine hdom.mono' hF'_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |h q| * |∑ k : Fin m, psiHess u δ β (Xh h) j k * (Real.sqrt t * (2 * ((T k).mulVec h) p))|
            ≤ |h q| * ∑ k : Fin m, |psiHess u δ β (Xh h) j k * (Real.sqrt t * (2 * ((T k).mulVec h) p))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ = ∑ k : Fin m, |h q| * (|psiHess u δ β (Xh h) j k| * (Real.sqrt t * (2 * |((T k).mulVec h) p|))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ ∑ k : Fin m, ∑ b : ι,
                (5040 / δ ^ 2 + 8 * β / δ) * (Real.sqrt t * (2 * |T k p b|)) * |h q * h b| := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hmv : |((T k).mulVec h) p| ≤ ∑ b : ι, |T k p b| * |h b| := by
                change |∑ b : ι, T k p b * h b| ≤ _
                exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact le_refl _)
              have hstep1 : |h q| * (|psiHess u δ β (Xh h) j k| * (Real.sqrt t * (2 * |((T k).mulVec h) p|))) ≤
                  |h q| * ((5040 / δ ^ 2 + 8 * β / δ) * (Real.sqrt t * (2 * ∑ b : ι, |T k p b| * |h b|))) := by
                gcongr
                exact hhess_le h k
              refine hstep1.trans ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun b _ => ?_
              rw [abs_mul]; exact le_of_eq (by ring)
      · -- Polynomial growth of F(update h p s)
        intro h
        refine ⟨(|h q| + 1) * (4 / δ), by positivity, 0, fun s => ?_⟩
        rw [pow_zero, mul_one, Function.update_of_ne hqp, abs_mul]
        exact mul_le_mul (by linarith) (abs_psiGrad_le hm u hδ β _ j) (abs_nonneg _) (by positivity)
  simp_rw [hterm_ibp]
  -- Now recombine the sums over p, q and factor out 2 * √t and ∑ k
  have hint_pk : ∀ (p q : ι) (k : Fin m),
      Integrable (fun h : ι → ℝ =>
        h q * (psiHess u δ β (Xh h) j k * (Real.sqrt t * (2 * ((T k).mulVec h) p))))
        (stdGaussPi ι) := by
    intro p q k
    have hdom : Integrable (fun h : ι → ℝ =>
        ∑ b : ι, (5040 / δ ^ 2 + 8 * β / δ) * (Real.sqrt t * (2 * |T k p b|)) * |h q * h b|)
        (stdGaussPi ι) :=
      integrable_finsetSum _ fun b _ => (integrable_abs_mul_coord_stdGaussPi q b).const_mul _
    have hcont : Continuous (fun h : ι → ℝ =>
        h q * (psiHess u δ β (Xh h) j k * (Real.sqrt t * (2 * ((T k).mulVec h) p)))) := by
      refine (continuous_apply q).mul ((hhess_cont k).mul (continuous_const.mul (continuous_const.mul ?_)))
      change Continuous (fun h : ι → ℝ => ∑ b : ι, T k p b * h b)
      exact continuous_finsetSum Finset.univ fun b _ => continuous_const.mul (continuous_apply b)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmv : |((T k).mulVec h) p| ≤ ∑ b : ι, |T k p b| * |h b| := by
      change |∑ b : ι, T k p b * h b| ≤ _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact le_refl _)
    have h1 : |h q| * (|psiHess u δ β (Xh h) j k| * (Real.sqrt t * (2 * |((T k).mulVec h) p|))) ≤
        |h q| * ((5040 / δ ^ 2 + 8 * β / δ) * (Real.sqrt t * (2 * ∑ b : ι, |T k p b| * |h b|))) := by
      gcongr; exact hhess_le h k
    refine h1.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul]; exact le_of_eq (by ring)
  have hinner2 : ∀ p q : ι,
      T j p q * ∫ h : ι → ℝ, h q * (∑ k : Fin m, psiHess u δ β (Xh h) j k *
        (Real.sqrt t * (2 * ((T k).mulVec h) p))) ∂(stdGaussPi ι) =
      ∑ k : Fin m, ∫ h : ι → ℝ, T j p q * (h q * (psiHess u δ β (Xh h) j k *
        (Real.sqrt t * (2 * ((T k).mulVec h) p)))) ∂(stdGaussPi ι) := by
    intro p q
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun k _ => hint_pk p q k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  simp_rw [hinner2]
  have hswap1 : ∀ p : ι,
      ∑ q : ι, ∑ k : Fin m, ∫ h : ι → ℝ, T j p q * (h q * (psiHess u δ β (Xh h) j k *
        (Real.sqrt t * (2 * ((T k).mulVec h) p)))) ∂(stdGaussPi ι) =
      ∑ k : Fin m, ∑ q : ι, ∫ h : ι → ℝ, T j p q * (h q * (psiHess u δ β (Xh h) j k *
        (Real.sqrt t * (2 * ((T k).mulVec h) p)))) ∂(stdGaussPi ι) := fun _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomb_p : ∀ p : ι,
      ∑ q : ι, ∫ h : ι → ℝ, T j p q * (h q * (psiHess u δ β (Xh h) j k *
        (Real.sqrt t * (2 * ((T k).mulVec h) p)))) ∂(stdGaussPi ι) =
      ∫ h : ι → ℝ, ∑ q : ι, T j p q * (h q * (psiHess u δ β (Xh h) j k *
        (Real.sqrt t * (2 * ((T k).mulVec h) p)))) ∂(stdGaussPi ι) := fun p =>
    (integral_finsetSum _ fun q _ => (hint_pk p q k).const_mul (T j p q)).symm
  simp_rw [hcomb_p]
  rw [← integral_finsetSum _ fun p _ =>
        integrable_finsetSum _ fun q _ => (hint_pk p q k).const_mul (T j p q)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have hdot : dotProduct h ((T j * T k).mulVec h) =
      ∑ p : ι, ((T j).mulVec h) p * ((T k).mulVec h) p := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvm : Matrix.vecMul h (T j) = (T j).mulVec h := by
      have htr : (T j)ᵀ = T j := by simpa [Matrix.IsHermitian] using hT_sym j
      rw [← Matrix.mulVec_transpose, htr]
    rw [hvm]; rfl
  dsimp only
  rw [hdot, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change ∑ q : ι, T j p q * (h q * (psiHess u δ β (Xh h) j k * (Real.sqrt t * (2 * ((T k).mulVec h) p)))) =
    2 * Real.sqrt t * (psiHess u δ β (Xh h) j k * ((∑ q : ι, T j p q * h q) * ((T k).mulVec h) p))
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-! ### 2. Covariance Identity Between `coeffZRe 0` and `realBlock` -/

lemma sum_coeffZRe_zero_eq_two_trace {N : ℕ} (hN : 0 < N)
    {H K : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ∑ idx : GaussIdx N, coeffZRe 0 N H idx * coeffZRe 0 N K idx =
      2 * (realBlock N H * realBlock N K).trace := by
  rw [two_mul_trace_realBlock_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeffZRe, Real.sqrt_zero, zero_mul, zero_div, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  have h2N : (Real.sqrt (2 * (N : ℝ))) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
  have h2N_ne : Real.sqrt (2 * (N : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ p : Fin N × Fin N,
      (if p.1 < p.2 then (H p.2 p.1 + H p.1 p.2).re / Real.sqrt (2 * (N : ℝ)) else 0) *
      (if p.1 < p.2 then (K p.2 p.1 + K p.1 p.2).re / Real.sqrt (2 * (N : ℝ)) else 0) +
      (if p.1 < p.2 then (Complex.I * (H p.2 p.1 - H p.1 p.2)).re / Real.sqrt (2 * (N : ℝ)) else 0) *
      (if p.1 < p.2 then (Complex.I * (K p.2 p.1 - K p.1 p.2)).re / Real.sqrt (2 * (N : ℝ)) else 0) =
      if p.1 < p.2 then (2 / (N : ℝ)) * (H p.1 p.2 * K p.2 p.1).re else 0 := by
    intro ⟨i, j⟩
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hHji : H j i = star (H i j) := by
        have h := congrFun (congrFun hH j) i; simpa [Matrix.conjTranspose_apply] using h.symm
      have hKji : K j i = star (K i j) := by
        have h := congrFun (congrFun hK j) i; simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hHji, hKji]
      simp only [Complex.star_def, Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.sub_im, Complex.conj_im, zero_mul, one_mul, zero_sub]
      field_simp [h2N_ne, hN_ne]
      rw [h2N]; ring
    · simp [hij]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  -- Symmetrize ∑_{i < j} (2/N) Re(H_{ij} K_{ji}) = (1/N) ∑_{i ≠ j} Re(H_{ij} K_{ji})
  have hsym : ∀ i j : Fin N, (H i j * K j i).re = (H j i * K i j).re := by
    intro i j
    have hHji : H j i = star (H i j) := by
      have h := congrFun (congrFun hH j) i; simpa [Matrix.conjTranspose_apply] using h.symm
    have hKji : K j i = star (K i j) := by
      have h := congrFun (congrFun hK j) i; simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hHji, hKji, Complex.star_def, Complex.mul_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.conj_re, Complex.conj_im]
    ring
  have htr_re : ((offDiagMat H * offDiagMat K).trace).re =
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else (H i j * K j i).re := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [offDiagMat]
    · have hji : j ≠ i := Ne.symm hij; simp [offDiagMat, hij, hji]
  rw [htr_re, Finset.mul_sum]
  have hsplit : ∑ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, (if i = j then 0 else (H i j * K j i).re) =
      (∑ i : Fin N, ∑ j : Fin N, if i < j then (N : ℝ)⁻¹ * (H i j * K j i).re else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if j < i then (N : ℝ)⁻¹ * (H i j * K j i).re else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := hlt.ne
      have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp [hne, hlt, hnot]
    · simp
    · have hne : i ≠ j := hgt.ne'
      have hnot : ¬ i < j := not_lt.mpr hgt.le
      simp [hne, hgt, hnot]
  rw [hsplit]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, (if j < i then (N : ℝ)⁻¹ * (H i j * K j i).re else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if i < j then (N : ℝ)⁻¹ * (H i j * K j i).re else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, hsym i j]
    · simp [hij]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]; ring
  · simp [hij]

/-- Gaussian IBP in `ξ` for the linear Gaussian term in Step 2 of Lemma 1. -/
private lemma ibp_gaussLin_term {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (H : Fin m → Matrix (Fin N) (Fin N) ℂ) (hH_herm : ∀ j, (H j).IsHermitian)
    (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (t : ℝ) (a : Fin m → ℝ) (j : Fin m) :
    let Xξ : (GaussIdx N → ℝ) → Fin m → ℝ := fun ξ k => Real.sqrt (1 - t) * (ZField 0 N (H k) ξ).re + a k
    ∫ ξ : GaussIdx N → ℝ, psiGrad u δ β (Xξ ξ) j * (ZField 0 N (H j) ξ).re ∂(gaussMeasure N) =
      Real.sqrt (1 - t) * ∑ k : Fin m,
        (2 * (realBlock N (H j) * realBlock N (H k)).trace) *
          ∫ ξ : GaussIdx N → ℝ, psiHess u δ β (Xξ ξ) j k ∂(gaussMeasure N) := by
  intro Xξ
  have hXξ_cont : Continuous Xξ := by
    refine continuous_pi fun k => (continuous_const.mul ?_).add continuous_const
    simp_rw [ZField_re_eq_sum]
    exact continuous_finsetSum Finset.univ fun idx _ =>
      continuous_const.mul (continuous_apply idx)
  have hgrad_cont : Continuous (fun ξ : GaussIdx N → ℝ => psiGrad u δ β (Xξ ξ) j) := by
    have hsum_cont : Continuous (fun y : Fin m → ℝ => ∑ l : Fin m, Real.exp (β * y l)) :=
      continuous_finsetSum Finset.univ fun l _ =>
        Real.continuous_exp.comp (continuous_const.mul (continuous_apply l))
    have hsm_cont : Continuous (fun y : Fin m → ℝ => smoothMax β y) :=
      continuous_const.mul (hsum_cont.log fun y => (sum_exp_pos hm β y).ne')
    have hsw_cont : Continuous (fun y : Fin m → ℝ => softmaxW β y j) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))).div hsum_cont
        fun y => (sum_exp_pos hm β y).ne'
    have hf1_cont : Continuous smoothCutoff1 :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff1 x).continuousAt
    exact (((hf1_cont.comp ((hsm_cont.sub continuous_const).div_const δ)).mul
      (hsw_cont.div_const δ))).comp hXξ_cont
  have hhess_cont : ∀ k : Fin m, Continuous (fun ξ : GaussIdx N → ℝ => psiHess u δ β (Xξ ξ) j k) :=
    fun k => (continuous_psiHess hm u δ β j k).comp hXξ_cont
  have hhess_le : ∀ (ξ : GaussIdx N → ℝ) (k : Fin m),
      |psiHess u δ β (Xξ ξ) j k| ≤ 5040 / δ ^ 2 + 8 * β / δ := fun ξ k => by
    calc |psiHess u δ β (Xξ ξ) j k|
        ≤ ∑ k' : Fin m, |psiHess u δ β (Xξ ξ) j k'| :=
          Finset.single_le_sum (f := fun k' => |psiHess u δ β (Xξ ξ) j k'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ j' : Fin m, ∑ k' : Fin m, |psiHess u δ β (Xξ ξ) j' k'| :=
          Finset.single_le_sum (f := fun j' => ∑ k' : Fin m, |psiHess u δ β (Xξ ξ) j' k'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ 5040 / δ ^ 2 + 8 * β / δ := sum_abs_psiHess_le hm u hδ hβ (Xξ ξ)
  have hint_idx : ∀ idx : GaussIdx N,
      Integrable (fun ξ : GaussIdx N → ℝ => ξ idx * psiGrad u δ β (Xξ ξ) j) (gaussMeasure N) := by
    intro idx
    have hdom : Integrable (fun ξ : GaussIdx N → ℝ => (4 / δ) * |ξ idx|) (gaussMeasure N) :=
      (integrable_abs_coord_stdGaussPi idx).const_mul (4 / δ)
    refine hdom.mono' (((continuous_apply idx).mul hgrad_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ξ idx| * |psiGrad u δ β (Xξ ξ) j|
        ≤ |ξ idx| * (4 / δ) :=
          mul_le_mul_of_nonneg_left (abs_psiGrad_le hm u hδ β (Xξ ξ) j) (abs_nonneg _)
      _ = (4 / δ) * |ξ idx| := mul_comm _ _
  have hint_hess : ∀ k : Fin m,
      Integrable (fun ξ : GaussIdx N → ℝ => psiHess u δ β (Xξ ξ) j k) (gaussMeasure N) := by
    intro k
    exact (integrable_const (5040 / δ ^ 2 + 8 * β / δ)).mono'
      (hhess_cont k).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs]; exact hhess_le ξ k)
  have hexp : ∀ ξ : GaussIdx N → ℝ,
      psiGrad u δ β (Xξ ξ) j * (ZField 0 N (H j) ξ).re =
      ∑ idx : GaussIdx N, coeffZRe 0 N (H j) idx * (ξ idx * psiGrad u δ β (Xξ ξ) j) := by
    intro ξ; rw [ZField_re_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun idx _ => (hint_idx idx).const_mul (coeffZRe 0 N (H j) idx)]
  have hterm_ibp : ∀ idx : GaussIdx N,
      ∫ ξ : GaussIdx N → ℝ, coeffZRe 0 N (H j) idx * (ξ idx * psiGrad u δ β (Xξ ξ) j) ∂(gaussMeasure N) =
      coeffZRe 0 N (H j) idx * ∑ k : Fin m,
        (Real.sqrt (1 - t) * coeffZRe 0 N (H k) idx) *
          ∫ ξ : GaussIdx N → ℝ, psiHess u δ β (Xξ ξ) j k ∂(gaussMeasure N) := by
    intro idx
    rw [integral_const_mul]
    congr 1
    have hibp : ∫ ξ : GaussIdx N → ℝ, ξ idx * psiGrad u δ β (Xξ ξ) j ∂(gaussMeasure N) =
        ∫ ξ : GaussIdx N → ℝ,
          ∑ k : Fin m, psiHess u δ β (Xξ ξ) j k * (Real.sqrt (1 - t) * coeffZRe 0 N (H k) idx)
          ∂(gaussMeasure N) := by
      refine gaussian_ibp_pi idx
        (F := fun ξ => psiGrad u δ β (Xξ ξ) j)
        (F' := fun ξ => ∑ k : Fin m, psiHess u δ β (Xξ ξ) j k *
          (Real.sqrt (1 - t) * coeffZRe 0 N (H k) idx)) ?_ ?_ (hint_idx idx) ?_ ?_
      · intro ξ s
        refine hasDerivAt_psiGrad_comp hm u δ hβ j
          (γ := fun r => Xξ (Function.update ξ idx r))
          (γ' := fun _ k => Real.sqrt (1 - t) * coeffZRe 0 N (H k) idx) fun k => ?_
        have hlin : (fun r => Xξ (Function.update ξ idx r) k) =
            fun r => Real.sqrt (1 - t) * coeffZRe 0 N (H k) idx * r +
              (Real.sqrt (1 - t) * ∑ idx' ∈ Finset.univ.erase idx,
                coeffZRe 0 N (H k) idx' * ξ idx' + a k) := by
          funext r; dsimp [Xξ]; rw [ZField_re_eq_sum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), Function.update_self]
          have hsum_eq : ∑ idx' ∈ Finset.univ.erase idx,
              coeffZRe 0 N (H k) idx' * Function.update ξ idx r idx' =
              ∑ idx' ∈ Finset.univ.erase idx, coeffZRe 0 N (H k) idx' * ξ idx' := by
            refine Finset.sum_congr rfl fun idx' hidx' => ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hidx').1]
          rw [hsum_eq]; ring
        rw [hlin]
        simpa using (((hasDerivAt_id s).const_mul (Real.sqrt (1 - t) * coeffZRe 0 N (H k) idx)).add_const
          (Real.sqrt (1 - t) * ∑ idx' ∈ Finset.univ.erase idx, coeffZRe 0 N (H k) idx' * ξ idx' + a k))
      · intro ξ
        have hupd : Continuous (fun s : ℝ => Function.update ξ idx s) :=
          continuous_pi fun a' => by
            by_cases ha : a' = idx
            · subst ha; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne ha]; exact continuous_const
        exact (continuous_finsetSum Finset.univ fun k _ =>
          (hhess_cont k).mul continuous_const).comp hupd
      · exact integrable_finsetSum _ fun k _ => (hint_hess k).mul_const _
      · intro ξ
        refine ⟨4 / δ, by positivity, 0, fun s => ?_⟩
        rw [pow_zero, mul_one]; exact abs_psiGrad_le hm u hδ β _ j
    rw [hibp, integral_finsetSum _ fun k _ => (hint_hess k).mul_const _]
    refine Finset.sum_congr rfl fun k _ => by rw [integral_mul_const, mul_comm]
  simp_rw [hterm_ibp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_coeffZRe_zero_eq_two_trace hN (hH_herm j) (hH_herm k)]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => by ring

/-! ### 3. Endpoint Law Identifications -/

/-- Endpoint `t = 1`: `Y(h) + D(d)` under `(stdGaussPi (Fin N ⊕ Fin N)).prod (stdGaussPi (Fin N))`
has the same integral of `f` as `gaussQuadForm v H ω` under `stdGaussPi (Fin N × Fin 3)`. -/
private lemma integral_endpoint_one {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (f : (Fin m → ℝ) → ℝ) :
    ∫ p : ((Fin N ⊕ Fin N) → ℝ) × (Fin N → ℝ),
      f (fun j => dotProduct p.1 ((realBlock N (H j)).mulVec p.1) +
        (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt v * ∑ a : Fin N, (H j a a).re * p.2 a)
      ∂((stdGaussPi (Fin N ⊕ Fin N)).prod (stdGaussPi (Fin N))) =
    ∫ ω : (Fin N × Fin 3) → ℝ, f (gaussQuadForm v H ω) ∂(stdGaussPi (Fin N × Fin 3)) := by
  let e : ((Fin N × Fin 3) → ℝ) ≃ᵐ ((Fin N ⊕ Fin N) → ℝ) × (Fin N → ℝ) :=
    { toFun := fun ω => (fun p => match p with | Sum.inl a => ω (a, 0) | Sum.inr a => ω (a, 1),
                         fun a => ω (a, 2))
      invFun := fun q p =>
        if p.2 = 0 then q.1 (Sum.inl p.1)
        else if p.2 = 1 then q.1 (Sum.inr p.1)
        else q.2 p.1
      left_inv := fun ω => by
        funext ⟨a, r⟩; fin_cases r <;> simp
      right_inv := fun ⟨h, d⟩ => by
        refine Prod.ext (funext fun p => ?_) (funext fun a => ?_)
        · cases p <;> simp
        · simp
      measurable_toFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun p => by
          cases p with
          | inl a => exact measurable_pi_apply (a, (0 : Fin 3))
          | inr a => exact measurable_pi_apply (a, (1 : Fin 3)))
        (measurable_pi_iff.mpr fun a => measurable_pi_apply (a, (2 : Fin 3)))
      measurable_invFun := measurable_pi_iff.mpr fun ⟨a, r⟩ => by
        fin_cases r
        · exact (measurable_pi_apply (Sum.inl a)).comp measurable_fst
        · exact (measurable_pi_apply (Sum.inr a)).comp measurable_fst
        · exact (measurable_pi_apply a).comp measurable_snd }
  have hmp : MeasurePreserving e (stdGaussPi (Fin N × Fin 3))
      ((stdGaussPi (Fin N ⊕ Fin N)).prod (stdGaussPi (Fin N))) := by
    refine ⟨e.measurable, ?_⟩
    have h1 : Measure.map e.symm ((stdGaussPi (Fin N ⊕ Fin N)).prod (stdGaussPi (Fin N))) =
        stdGaussPi (Fin N × Fin 3) := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
      let S₁ : Set ((Fin N ⊕ Fin N) → ℝ) :=
        Set.univ.pi fun p => match p with | Sum.inl a => s (a, 0) | Sum.inr a => s (a, 1)
      let S₂ : Set (Fin N → ℝ) := Set.univ.pi fun a => s (a, 2)
      have hpre : e.symm ⁻¹' Set.univ.pi s = S₁ ×ˢ S₂ := by
        ext ⟨h, d⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          S₁, S₂, e]
        constructor
        · intro H'
          refine ⟨fun p => ?_, fun a => by simpa using H' (a, 2)⟩
          cases p with
          | inl a => simpa using H' (a, 0)
          | inr a => simpa using H' (a, 1)
        · rintro ⟨h1, h2⟩ ⟨a, r⟩
          fin_cases r
          · simpa using h1 (Sum.inl a)
          · simpa using h1 (Sum.inr a)
          · simpa using h2 a
      rw [hpre, Measure.prod_prod]
      unfold stdGaussPi
      rw [Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_prod_type]
      simp only [Fin.prod_univ_three]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [← h1, Measure.map_map e.measurable e.symm.measurable]
    simp
  rw [← hmp.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  congr 1; funext j
  have hq := realBlock_quadForm (H j) (e ω).1
  dsimp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at hq ⊢
  rw [hq]
  unfold gaussQuadForm gaussC
  rw [mul_add, Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Endpoint `t = 0`: `G(ξ) + D(d)` under `(gaussMeasure N).prod (stdGaussPi (Fin N))`
has the same integral of `f` as `fun j => (ZField v N (H j) ξ).re` under `gaussMeasure N`. -/
private lemma integral_endpoint_zero {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (f : (Fin m → ℝ) → ℝ) :
    ∫ p : (GaussIdx N → ℝ) × (Fin N → ℝ),
      f (fun j => (ZField 0 N (H j) p.1).re +
        (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt v * ∑ a : Fin N, (H j a a).re * p.2 a)
      ∂((gaussMeasure N).prod (stdGaussPi (Fin N))) =
    ∫ ξ : GaussIdx N → ℝ, f (fun j => (ZField v N (H j) ξ).re) ∂(gaussMeasure N) := by
  -- Swap the diagonal coordinates of ξ with d via an involution on (GaussIdx N → ℝ) × (Fin N → ℝ)
  let swap : ((GaussIdx N → ℝ) × (Fin N → ℝ)) ≃ᵐ ((GaussIdx N → ℝ) × (Fin N → ℝ)) :=
    { toFun := fun ⟨ξ, d⟩ =>
        (fun idx => match idx with
          | Sum.inr (Sum.inr (Sum.inl a)) => d a
          | _ => ξ idx,
         fun a => ξ (Sum.inr (Sum.inr (Sum.inl a))))
      invFun := fun ⟨ξ, d⟩ =>
        (fun idx => match idx with
          | Sum.inr (Sum.inr (Sum.inl a)) => d a
          | _ => ξ idx,
         fun a => ξ (Sum.inr (Sum.inr (Sum.inl a))))
      left_inv := fun ⟨ξ, d⟩ => by
        refine Prod.ext (funext fun idx => ?_) (funext fun a => by simp)
        rcases idx with p | p | a | a <;> simp
      right_inv := fun ⟨ξ, d⟩ => by
        refine Prod.ext (funext fun idx => ?_) (funext fun a => by simp)
        rcases idx with p | p | a | a <;> simp
      measurable_toFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun idx => by
          rcases idx with p | p | a | a
          · exact (measurable_pi_apply (Sum.inl p)).comp measurable_fst
          · exact (measurable_pi_apply (Sum.inr (Sum.inl p))).comp measurable_fst
          · exact (measurable_pi_apply a).comp measurable_snd
          · exact (measurable_pi_apply (Sum.inr (Sum.inr (Sum.inr a)))).comp measurable_fst)
        (measurable_pi_iff.mpr fun a =>
          (measurable_pi_apply (Sum.inr (Sum.inr (Sum.inl a)))).comp measurable_fst)
      measurable_invFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun idx => by
          rcases idx with p | p | a | a
          · exact (measurable_pi_apply (Sum.inl p)).comp measurable_fst
          · exact (measurable_pi_apply (Sum.inr (Sum.inl p))).comp measurable_fst
          · exact (measurable_pi_apply a).comp measurable_snd
          · exact (measurable_pi_apply (Sum.inr (Sum.inr (Sum.inr a)))).comp measurable_fst)
        (measurable_pi_iff.mpr fun a =>
          (measurable_pi_apply (Sum.inr (Sum.inr (Sum.inl a)))).comp measurable_fst) }
  have hmp : MeasurePreserving swap ((gaussMeasure N).prod (stdGaussPi (Fin N)))
      ((gaussMeasure N).prod (stdGaussPi (Fin N))) := by
    refine ⟨swap.measurable, ?_⟩
    -- Prove equality on product of measurable rectangles via Measure.prod_eq + Measure.pi_eq
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    -- Even simpler: use Measure.pi_eq on the combined index type GaussIdx N ⊕ Fin N
    let eComb : ((GaussIdx N → ℝ) × (Fin N → ℝ)) ≃ᵐ ((GaussIdx N ⊕ Fin N) → ℝ) :=
      { toFun := fun ⟨ξ, d⟩ p => match p with | Sum.inl i => ξ i | Sum.inr a => d a
        invFun := fun z => (fun i => z (Sum.inl i), fun a => z (Sum.inr a))
        left_inv := fun ⟨ξ, d⟩ => rfl
        right_inv := fun z => by funext p; cases p <;> rfl
        measurable_toFun := measurable_pi_iff.mpr fun p => by
          cases p with
          | inl i => exact (measurable_pi_apply i).comp measurable_fst
          | inr a => exact (measurable_pi_apply a).comp measurable_snd
        measurable_invFun := Measurable.prodMk
          (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i))
          (measurable_pi_iff.mpr fun a => measurable_pi_apply (Sum.inr a)) }
    have hcomb_mp : MeasurePreserving eComb ((gaussMeasure N).prod (stdGaussPi (Fin N)))
        (stdGaussPi (GaussIdx N ⊕ Fin N)) := by
      refine ⟨eComb.measurable, ?_⟩
      symm; refine Measure.pi_eq fun u hu => ?_
      rw [Measure.map_apply eComb.measurable (MeasurableSet.univ_pi hu)]
      have hpre : eComb ⁻¹' Set.univ.pi u =
          (Set.univ.pi fun i => u (Sum.inl i)) ×ˢ (Set.univ.pi fun a => u (Sum.inr a)) := by
        ext ⟨ξ, d⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, eComb]
        exact ⟨fun h => ⟨fun i => h (Sum.inl i), fun a => h (Sum.inr a)⟩,
          fun ⟨h1, h2⟩ p => by cases p <;> [exact h1 _; exact h2 _]⟩
      rw [hpre, Measure.prod_prod]
      unfold gaussMeasure stdGaussPi
      rw [Measure.pi_pi, Measure.pi_pi,
        Fintype.prod_sum_type (f := fun p : GaussIdx N ⊕ Fin N => gaussianReal 0 1 (u p))]
    let σ : Equiv.Perm (GaussIdx N ⊕ Fin N) :=
      { toFun := fun p => match p with
          | Sum.inl (Sum.inr (Sum.inr (Sum.inl a))) => Sum.inr a
          | Sum.inr a => Sum.inl (Sum.inr (Sum.inr (Sum.inl a)))
          | x => x
        invFun := fun p => match p with
          | Sum.inl (Sum.inr (Sum.inr (Sum.inl a))) => Sum.inr a
          | Sum.inr a => Sum.inl (Sum.inr (Sum.inr (Sum.inl a)))
          | x => x
        left_inv := fun p => by rcases p with (p | p | a | a) | a <;> rfl
        right_inv := fun p => by rcases p with (p | p | a | a) | a <;> rfl }
    have hσ_mp : MeasurePreserving (fun z : (GaussIdx N ⊕ Fin N) → ℝ => fun p => z (σ p))
        (stdGaussPi (GaussIdx N ⊕ Fin N)) (stdGaussPi (GaussIdx N ⊕ Fin N)) := by
      have hmσ : Measurable (fun z : (GaussIdx N ⊕ Fin N) → ℝ => fun p => z (σ p)) :=
        measurable_pi_iff.mpr fun p => measurable_pi_apply (σ p)
      refine ⟨hmσ, ?_⟩
      symm; refine Measure.pi_eq fun u hu => ?_
      rw [Measure.map_apply hmσ (MeasurableSet.univ_pi hu)]
      have hpre : (fun z : (GaussIdx N ⊕ Fin N) → ℝ => fun p => z (σ p)) ⁻¹' Set.univ.pi u =
          Set.univ.pi (u ∘ σ.symm) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
        exact ⟨fun h p => by simpa using h (σ.symm p), fun h p => by simpa using h (σ p)⟩
      rw [hpre]
      unfold stdGaussPi
      rw [Measure.pi_pi]
      exact Equiv.prod_comp σ.symm (fun p => gaussianReal 0 1 (u p))
    have hswap_eq : (swap : ((GaussIdx N → ℝ) × (Fin N → ℝ)) → _) =
        eComb.symm ∘ (fun z p => z (σ p)) ∘ eComb := by
      funext ⟨ξ, d⟩
      refine Prod.ext (funext fun idx => ?_) (funext fun a => rfl)
      rcases idx with p | p | a | a <;> rfl
    have hmp_all : MeasurePreserving swap ((gaussMeasure N).prod (stdGaussPi (Fin N)))
        ((gaussMeasure N).prod (stdGaussPi (Fin N))) := by
      rw [hswap_eq]
      exact (hcomb_mp.symm.comp hσ_mp).comp hcomb_mp
    rw [hmp_all.map_eq, Measure.prod_prod]
  -- Now apply hmp to rewrite the integrand as f(ZField v N H (swap p).1)
  have hcomp_eq : ∀ p : (GaussIdx N → ℝ) × (Fin N → ℝ),
      (fun j => (ZField 0 N (H j) p.1).re +
        (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt v * ∑ a : Fin N, (H j a a).re * p.2 a) =
      fun j => (ZField v N (H j) (swap p).1).re := by
    rintro ⟨ξ, d⟩; funext j
    rw [ZField_re_eq_sum, ZField_re_eq_sum]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [coeffZRe, Real.sqrt_zero, zero_mul, zero_div, Finset.sum_const_zero,
      add_zero, swap, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    have hdiag : (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt v * ∑ a : Fin N, (H j a a).re * d a =
        ∑ a : Fin N, Real.sqrt v * (H j a a).re / Real.sqrt (N : ℝ) * d a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdiag]; ring
  simp_rw [hcomp_eq]
  have hcomp_int := hmp.integral_comp swap.measurableEmbedding
    (fun q : (GaussIdx N → ℝ) × (Fin N → ℝ) => f (fun j => (ZField v N (H j) q.1).re))
  rw [hcomp_int]
  have hmul : (fun q : (GaussIdx N → ℝ) × (Fin N → ℝ) =>
      f (fun j => (ZField v N (H j) q.1).re)) =
      fun q => f (fun j => (ZField v N (H j) q.1).re) * (1 : ℝ) := by
    funext q; rw [mul_one]
  rw [hmul, integral_prod_mul (μ := gaussMeasure N) (ν := stdGaussPi (Fin N))
    (fun ξ => f (fun j => (ZField v N (H j) ξ).re)) (fun _ => (1 : ℝ)),
    integral_const, probReal_univ, one_smul, mul_one]

/-! ### 4. Main Gaussian Interpolation Theorem (Step 2 of Lemma 1) -/

/-- **Step 2 of Lemma 1 (Gaussian interpolation):**
For any `N ≥ 1`, `m ≥ 1`, `v : ℝ`, Hermitian contractions `H_0, ..., H_{m-1}` on `ℂ^N`,
and `u : ℝ`, `δ > 0`, `β > 0`,
```
|E[Ψ(gaussQuadForm v H)] - E[Ψ(Re ZField v N H)]|
  ≤ (5 * (5040 / δ² + 8 * β / δ) + 4) * √((log(2 m²) + 1) / N).
``` -/
theorem gaussian_interp_smooth_diff {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : ∀ j, (H j).IsHermitian)
    (hH_op : ∀ j (w : Fin N → ℂ), ∑ i : Fin N, ‖((H j).mulVec w) i‖ ^ 2 ≤ ∑ i : Fin N, ‖w i‖ ^ 2)
    (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    |(∫ ω, psiCutoff u δ β (gaussQuadForm v H ω) ∂(stdGaussPi (Fin N × Fin 3))) -
      (∫ ξ, psiCutoff u δ β (fun j => (ZField v N (H j) ξ).re) ∂(gaussMeasure N))| ≤
      (5 * (5040 / δ ^ 2 + 8 * β / δ) + 4) *
        Real.sqrt ((Real.log (2 * ((m : ℝ) ^ 2)) + 1) / (N : ℝ)) := by
  let L0 : ℝ := Real.log (2 * ((m : ℝ) ^ 2)) + 1
  have hm2 : (2 : ℝ) ≤ 2 * ((m : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; nlinarith
  have hL0_pos : 0 < L0 := by
    dsimp [L0]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2))]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Case 1: Small N (N < 16 L0): trivial bound |E Ψ₁ - E Ψ₂| ≤ 1 ≤ 4 √(L0 / N)
  by_cases hN_large : 16 * L0 ≤ (N : ℝ)
  swap
  · push Not at hN_large
    have h4ge1 : 1 ≤ 4 * Real.sqrt (L0 / (N : ℝ)) := by
      have hdiv : 1 / 16 ≤ L0 / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hN_pos]; linarith
      have hsq : 1 / 4 ≤ Real.sqrt (L0 / (N : ℝ)) := by
        calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
              rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (L0 / (N : ℝ)) := Real.sqrt_le_sqrt hdiv
      linarith
    have h1_Icc : ∫ ω, psiCutoff u δ β (gaussQuadForm v H ω) ∂(stdGaussPi (Fin N × Fin 3)) ∈
        Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact integral_nonneg fun ω => (psiCutoff_mem_Icc _ _ _ _).1
      · calc ∫ ω, psiCutoff u δ β (gaussQuadForm v H ω) ∂(stdGaussPi (Fin N × Fin 3))
            ≤ ∫ _ω, (1 : ℝ) ∂(stdGaussPi (Fin N × Fin 3)) := by
              refine integral_mono ?_ (integrable_const 1) fun ω => (psiCutoff_mem_Icc _ _ _ _).2
              have hmeas : Measurable (fun ω : (Fin N × Fin 3) → ℝ =>
                  psiCutoff u δ β (gaussQuadForm v H ω)) := by
                refine (psiCutoff_continuous hm u δ β).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
                unfold gaussQuadForm gaussC
                refine measurable_const.mul ((Complex.measurable_re.comp ?_).add ?_)
                · exact Finset.measurable_sum Finset.univ fun a _ =>
                    Finset.measurable_sum Finset.univ fun b _ => by
                      by_cases hab : a = b
                      · simp [hab]
                      · simp only [hab, ↓reduceIte]
                        have ma0 : Measurable (fun ω : (Fin N × Fin 3) → ℝ => ω (a, 0)) := measurable_pi_apply (a, 0)
                        have ma1 : Measurable (fun ω : (Fin N × Fin 3) → ℝ => ω (a, 1)) := measurable_pi_apply (a, 1)
                        have mb0 : Measurable (fun ω : (Fin N × Fin 3) → ℝ => ω (b, 0)) := measurable_pi_apply (b, 0)
                        have mb1 : Measurable (fun ω : (Fin N × Fin 3) → ℝ => ω (b, 1)) := measurable_pi_apply (b, 1)
                        have hga : Measurable (fun ω : (Fin N × Fin 3) → ℝ =>
                            ((ω (a, 0) / Real.sqrt 2 : ℝ) : ℂ) + ((ω (a, 1) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) :=
                          (Complex.measurable_ofReal.comp (ma0.div_const _)).add
                            ((Complex.measurable_ofReal.comp (ma1.div_const _)).mul measurable_const)
                        have hgb : Measurable (fun ω : (Fin N × Fin 3) → ℝ =>
                            ((ω (b, 0) / Real.sqrt 2 : ℝ) : ℂ) + ((ω (b, 1) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) :=
                          (Complex.measurable_ofReal.comp (mb0.div_const _)).add
                            ((Complex.measurable_ofReal.comp (mb1.div_const _)).mul measurable_const)
                        exact ((Complex.continuous_conj.measurable.comp hga).mul measurable_const).mul hgb
                · exact Finset.measurable_sum Finset.univ fun a _ =>
                    measurable_const.mul (measurable_const.mul (measurable_pi_apply (X := fun _ => ℝ) (a, (2 : Fin 3))))
              exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
                (Filter.Eventually.of_forall fun ω => by
                  have hb := psiCutoff_mem_Icc u δ β (gaussQuadForm v H ω)
                  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    have h2_Icc : ∫ ξ, psiCutoff u δ β (fun j => (ZField v N (H j) ξ).re) ∂(gaussMeasure N) ∈
        Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact integral_nonneg fun ξ => (psiCutoff_mem_Icc _ _ _ _).1
      · calc ∫ ξ, psiCutoff u δ β (fun j => (ZField v N (H j) ξ).re) ∂(gaussMeasure N)
            ≤ ∫ _ξ, (1 : ℝ) ∂(gaussMeasure N) := by
              refine integral_mono ?_ (integrable_const 1) fun ξ => (psiCutoff_mem_Icc _ _ _ _).2
              have hmeas : Measurable (fun ξ : GaussIdx N → ℝ =>
                  psiCutoff u δ β (fun j => (ZField v N (H j) ξ).re)) := by
                refine (psiCutoff_continuous hm u δ β).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
                simp_rw [ZField_re_eq_sum]
                exact Finset.measurable_sum Finset.univ fun idx _ =>
                  measurable_const.mul (measurable_pi_apply idx)
              exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
                (Filter.Eventually.of_forall fun ξ => by
                  have hb := psiCutoff_mem_Icc u δ β (fun j => (ZField v N (H j) ξ).re)
                  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    have hdiff1 : |(∫ ω, psiCutoff u δ β (gaussQuadForm v H ω) ∂(stdGaussPi (Fin N × Fin 3))) -
        (∫ ξ, psiCutoff u δ β (fun j => (ZField v N (H j) ξ).re) ∂(gaussMeasure N))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h1_Icc.1, h1_Icc.2, h2_Icc.1, h2_Icc.2]
    have hnn : 0 ≤ 5 * (5040 / δ ^ 2 + 8 * β / δ) * Real.sqrt (L0 / (N : ℝ)) := by positivity
    linarith
  -- Case 2: Large N (16 L0 ≤ N): Gaussian interpolation with IBP
  let ι := Fin N ⊕ Fin N
  let P_I : Measure ((ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ)) :=
    (stdGaussPi ι).prod ((gaussMeasure N).prod (stdGaussPi (Fin N)))
  let T : Fin m → Matrix ι ι ℝ := fun j => realBlock N (H j)
  let Y : (ι → ℝ) → Fin m → ℝ := fun h j => dotProduct h ((T j).mulVec h)
  let G : (GaussIdx N → ℝ) → Fin m → ℝ := fun ξ j => (ZField 0 N (H j) ξ).re
  let D : (Fin N → ℝ) → Fin m → ℝ := fun d j =>
    (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt v * ∑ a : Fin N, (H j a a).re * d a
  let X : ℝ → (ι → ℝ) → (GaussIdx N → ℝ) → (Fin N → ℝ) → Fin m → ℝ :=
    fun t h ξ d j => Real.sqrt t * Y h j + Real.sqrt (1 - t) * G ξ j + D d j
  let g : ℝ → ℝ := fun t => ∫ p, psiCutoff u δ β (X t p.1 p.2.1 p.2.2) ∂P_I
  -- Endpoints g 1 and g 0 match the two integrals in the goal
  have hg1 : g 1 = ∫ ω, psiCutoff u δ β (gaussQuadForm v H ω) ∂(stdGaussPi (Fin N × Fin 3)) := by
    rw [← integral_endpoint_one v H (psiCutoff u δ β)]
    dsimp [g, P_I]
    have hX1 : ∀ p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ),
        psiCutoff u δ β (X 1 p.1 p.2.1 p.2.2) =
        psiCutoff u δ β (fun j => Y p.1 j + D p.2.2 j) := fun p => by
      congr 1; funext j; simp [X]
    simp_rw [hX1]
    have hmeas1 : Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        psiCutoff u δ β (fun j => Y p.1 j + D p.2.2 j)) := by
      refine (psiCutoff_continuous hm u δ β).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
      have mY : Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => Y p.1 j) := by
        change Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          ∑ a : ι, p.1 a * ∑ b : ι, T j a b * p.1 b)
        exact Finset.measurable_sum Finset.univ fun a _ =>
          ((measurable_pi_apply a).comp measurable_fst).mul
            (Finset.measurable_sum Finset.univ fun b _ =>
              measurable_const.mul ((measurable_pi_apply b).comp measurable_fst))
      have mD : Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => D p.2.2 j) :=
        (continuous_const.mul (continuous_finsetSum Finset.univ fun a _ =>
          continuous_const.mul ((continuous_apply a).comp (continuous_snd.comp continuous_snd)))).measurable
      exact mY.add mD
    have hint1 : Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        psiCutoff u δ β (fun j => Y p.1 j + D p.2.2 j)) P_I :=
      (integrable_const (1 : ℝ)).mono' hmeas1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          have hb := psiCutoff_mem_Icc u δ β (fun j => Y p.1 j + D p.2.2 j)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    rw [integral_prod _ hint1]
    have hinner : ∀ h : ι → ℝ,
        ∫ q : (GaussIdx N → ℝ) × (Fin N → ℝ), psiCutoff u δ β (fun j => Y h j + D q.2 j)
          ∂((gaussMeasure N).prod (stdGaussPi (Fin N))) =
        ∫ d : Fin N → ℝ, psiCutoff u δ β (fun j => Y h j + D d j) ∂(stdGaussPi (Fin N)) := by
      intro h
      have hmul : (fun q : (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiCutoff u δ β (fun j => Y h j + D q.2 j)) =
          fun q => (1 : ℝ) * psiCutoff u δ β (fun j => Y h j + D q.2 j) := by
        funext q; rw [one_mul]
      rw [hmul, integral_prod_mul (μ := gaussMeasure N) (ν := stdGaussPi (Fin N))
        (fun _ => (1 : ℝ)) (fun d => psiCutoff u δ β (fun j => Y h j + D d j)),
        integral_const, probReal_univ, one_smul, one_mul]
    simp_rw [hinner]
    have hint_hd : Integrable (fun p : (ι → ℝ) × (Fin N → ℝ) =>
        psiCutoff u δ β (fun j => Y p.1 j + D p.2 j))
        ((stdGaussPi ι).prod (stdGaussPi (Fin N))) := by
      have hm_hd : Measurable (fun p : (ι → ℝ) × (Fin N → ℝ) =>
          psiCutoff u δ β (fun j => Y p.1 j + D p.2 j)) := by
        refine (psiCutoff_continuous hm u δ β).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
        have mY : Measurable (fun p : (ι → ℝ) × (Fin N → ℝ) => Y p.1 j) := by
          change Measurable (fun p : (ι → ℝ) × (Fin N → ℝ) =>
            ∑ a : ι, p.1 a * ∑ b : ι, T j a b * p.1 b)
          exact Finset.measurable_sum Finset.univ fun a _ =>
            ((measurable_pi_apply a).comp measurable_fst).mul
              (Finset.measurable_sum Finset.univ fun b _ =>
                measurable_const.mul ((measurable_pi_apply b).comp measurable_fst))
        have mD : Measurable (fun p : (ι → ℝ) × (Fin N → ℝ) => D p.2 j) :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ =>
            measurable_const.mul ((measurable_pi_apply a).comp measurable_snd))
        exact mY.add mD
      exact (integrable_const (1 : ℝ)).mono' hm_hd.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          have hb := psiCutoff_mem_Icc u δ β (fun j => Y p.1 j + D p.2 j)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    rw [← integral_prod _ hint_hd]
  have hg0 : g 0 = ∫ ξ, psiCutoff u δ β (fun j => (ZField v N (H j) ξ).re) ∂(gaussMeasure N) := by
    rw [← integral_endpoint_zero v H (psiCutoff u δ β)]
    dsimp [g, P_I]
    have hX0 : ∀ p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ),
        psiCutoff u δ β (X 0 p.1 p.2.1 p.2.2) =
        (1 : ℝ) * psiCutoff u δ β (fun j => G p.2.1 j + D p.2.2 j) := fun p => by
      rw [one_mul]; congr 1; funext j; simp [X]
    simp_rw [hX0]
    rw [integral_prod_mul (μ := stdGaussPi ι) (ν := (gaussMeasure N).prod (stdGaussPi (Fin N)))
      (fun _ => (1 : ℝ)) (fun q => psiCutoff u δ β (fun j => G q.1 j + D q.2 j)),
      integral_const, probReal_univ, one_smul, one_mul]
  -- Continuity of g on [0, 1] by dominated convergence
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hcont_all : Continuous g := by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro t
        have hmeas : Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
            psiCutoff u δ β (X t p.1 p.2.1 p.2.2)) := by
          refine (psiCutoff_continuous hm u δ β).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
          have mY : Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => Y p.1 j) := by
            change Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
              ∑ a : ι, p.1 a * ∑ b : ι, T j a b * p.1 b)
            exact Finset.measurable_sum Finset.univ fun a _ =>
              ((measurable_pi_apply a).comp measurable_fst).mul
                (Finset.measurable_sum Finset.univ fun b _ =>
                  measurable_const.mul ((measurable_pi_apply b).comp measurable_fst))
          have mG : Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => G p.2.1 j) := by
            dsimp [G]; simp_rw [ZField_re_eq_sum]
            exact Finset.measurable_sum Finset.univ fun idx _ =>
              measurable_const.mul ((measurable_pi_apply idx).comp (measurable_fst.comp measurable_snd))
          have mD : Measurable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => D p.2.2 j) :=
            (continuous_const.mul (continuous_finsetSum Finset.univ fun a _ =>
              continuous_const.mul ((continuous_apply a).comp (continuous_snd.comp continuous_snd)))).measurable
          exact ((measurable_const.mul mY).add (measurable_const.mul mG)).add mD
        exact hmeas.aestronglyMeasurable
      · intro t; refine Filter.Eventually.of_forall fun p => ?_
        have hb := psiCutoff_mem_Icc u δ β (X t p.1 p.2.1 p.2.2)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
      · refine Filter.Eventually.of_forall fun p => ?_
        refine (psiCutoff_continuous hm u δ β).comp (continuous_pi fun j => ?_)
        exact ((Real.continuous_sqrt.mul continuous_const).add
          ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)).add
          continuous_const
    exact hcont_all.continuousOn
  -- Derivative bound on (0, 1) via differentiation under the integral + Gaussian IBP
  let M : ℝ := 5 * (5040 / δ ^ 2 + 8 * β / δ) * Real.sqrt (L0 / (N : ℝ))
  have hg_deriv_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ g' : ℝ, HasDerivAt g g' t ∧ |g'| ≤ M := by
    intro t ⟨ht0, ht1⟩
    let r : ℝ := min t (1 - t) / 2
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_le_t : 2 * r ≤ t := by dsimp [r]; linarith [min_le_left t (1 - t)]
    have hr_le_1mt : 2 * r ≤ 1 - t := by dsimp [r]; linarith [min_le_right t (1 - t)]
    -- Integrability of |Y p.1 j| and |G p.2.1 j| on P_I
    have hint_Y_h : ∀ j : Fin m, Integrable (fun h : ι → ℝ => |Y h j|) (stdGaussPi ι) := by
      intro j
      have hdom : Integrable (fun h : ι → ℝ => ∑ a : ι, ∑ b : ι, |T j a b| * |h a * h b|)
          (stdGaussPi ι) :=
        integrable_finsetSum _ fun a _ =>
          integrable_finsetSum _ fun b _ =>
            (integrable_abs_mul_coord_stdGaussPi a b).const_mul _
      have hcont : Continuous (fun h : ι → ℝ => |Y h j|) := by
        refine continuous_abs.comp ?_
        change Continuous (fun h : ι → ℝ => ∑ a : ι, h a * ∑ b : ι, T j a b * h b)
        exact continuous_finsetSum Finset.univ fun a _ =>
          (continuous_apply a).mul (continuous_finsetSum Finset.univ fun b _ =>
            continuous_const.mul (continuous_apply b))
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      change |∑ a : ι, h a * ∑ b : ι, T j a b * h b| ≤ _
      calc |∑ a : ι, h a * ∑ b : ι, T j a b * h b|
          ≤ ∑ a : ι, |h a * ∑ b : ι, T j a b * h b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : ι, ∑ b : ι, |T j a b| * |h a * h b| := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul]
            refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]; exact le_of_eq (by ring)
    have hint_G_ξ : ∀ j : Fin m, Integrable (fun ξ : GaussIdx N → ℝ => |G ξ j|) (gaussMeasure N) := by
      intro j
      have hdom : Integrable (fun ξ : GaussIdx N → ℝ =>
          ∑ idx : GaussIdx N, |coeffZRe 0 N (H j) idx| * |ξ idx|) (gaussMeasure N) :=
        integrable_finsetSum _ fun idx _ => (integrable_abs_coord_stdGaussPi idx).const_mul _
      have hcont : Continuous (fun ξ : GaussIdx N → ℝ => |G ξ j|) := by
        refine continuous_abs.comp ?_
        dsimp [G]; simp_rw [ZField_re_eq_sum]
        exact continuous_finsetSum Finset.univ fun idx _ =>
          continuous_const.mul (continuous_apply idx)
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      dsimp [G]; rw [ZField_re_eq_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact le_refl _)
    have hint_Y_PI : ∀ j : Fin m,
        Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => |Y p.1 j|) P_I := fun j => by
      have h := (hint_Y_h j).mul_prod (integrable_const (1 : ℝ) (μ := (gaussMeasure N).prod (stdGaussPi (Fin N))))
      simpa using h
    have hint_G_PI : ∀ j : Fin m,
        Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => |G p.2.1 j|) P_I := fun j => by
      have h1 : Integrable (fun q : (GaussIdx N → ℝ) × (Fin N → ℝ) => |G q.1 j|)
          ((gaussMeasure N).prod (stdGaussPi (Fin N))) := by
        simpa using (hint_G_ξ j).mul_prod (integrable_const (1 : ℝ) (μ := stdGaussPi (Fin N)))
      simpa using (integrable_const (1 : ℝ) (μ := stdGaussPi ι)).mul_prod h1
    let F_int : ℝ → (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) → ℝ :=
      fun s p => psiCutoff u δ β (X s p.1 p.2.1 p.2.2)
    let F'_int : ℝ → (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) → ℝ :=
      fun s p => ∑ j : Fin m, psiGrad u δ β (X s p.1 p.2.1 p.2.2) j *
        ((2 * Real.sqrt s)⁻¹ * Y p.1 j - (2 * Real.sqrt (1 - s))⁻¹ * G p.2.1 j)
    let bound : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) → ℝ :=
      fun p => (4 / δ) * (2 * Real.sqrt r)⁻¹ * ∑ j : Fin m, (|Y p.1 j| + |G p.2.1 j|)
    have hbound_int : Integrable bound P_I :=
      (integrable_finsetSum _ fun j _ => (hint_Y_PI j).add (hint_G_PI j)).const_mul _
    have hX_cont_p : ∀ s : ℝ, Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        X s p.1 p.2.1 p.2.2) := fun s => by
      refine continuous_pi fun j => ((continuous_const.mul ?_).add (continuous_const.mul ?_)).add ?_
      · change Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          ∑ a : ι, p.1 a * ∑ b : ι, T j a b * p.1 b)
        exact continuous_finsetSum Finset.univ fun a _ =>
          ((continuous_apply a).comp continuous_fst).mul
            (continuous_finsetSum Finset.univ fun b _ =>
              continuous_const.mul ((continuous_apply b).comp continuous_fst))
      · change Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) => (ZField 0 N (H j) p.2.1).re)
        simp_rw [ZField_re_eq_sum]
        exact continuous_finsetSum Finset.univ fun idx _ =>
          continuous_const.mul ((continuous_apply idx).comp (continuous_fst.comp continuous_snd))
      · exact continuous_const.mul (continuous_finsetSum Finset.univ fun a _ =>
          continuous_const.mul ((continuous_apply a).comp (continuous_snd.comp continuous_snd)))
    have hgrad_cont_p : ∀ (s : ℝ) (j : Fin m),
        Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiGrad u δ β (X s p.1 p.2.1 p.2.2) j) := fun s j => by
      have hsum_cont : Continuous (fun y : Fin m → ℝ => ∑ l : Fin m, Real.exp (β * y l)) :=
        continuous_finsetSum Finset.univ fun l _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_apply l))
      have hsm_cont : Continuous (fun y : Fin m → ℝ => smoothMax β y) :=
        continuous_const.mul (hsum_cont.log fun y => (sum_exp_pos hm β y).ne')
      have hsw_cont : Continuous (fun y : Fin m → ℝ => softmaxW β y j) :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))).div hsum_cont
          fun y => (sum_exp_pos hm β y).ne'
      have hf1_cont : Continuous smoothCutoff1 :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff1 x).continuousAt
      exact (((hf1_cont.comp ((hsm_cont.sub continuous_const).div_const δ)).mul
        (hsw_cont.div_const δ))).comp (hX_cont_p s)
    have hY_cont_p : ∀ j : Fin m, Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        Y p.1 j) := fun j => by
      change Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        ∑ a : ι, p.1 a * ∑ b : ι, T j a b * p.1 b)
      exact continuous_finsetSum Finset.univ fun a _ =>
        ((continuous_apply a).comp continuous_fst).mul
          (continuous_finsetSum Finset.univ fun b _ =>
            continuous_const.mul ((continuous_apply b).comp continuous_fst))
    have hG_cont_p : ∀ j : Fin m, Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        G p.2.1 j) := fun j => by
      dsimp [G]; simp_rw [ZField_re_eq_sum]
      exact continuous_finsetSum Finset.univ fun idx _ =>
        continuous_const.mul ((continuous_apply idx).comp (continuous_fst.comp continuous_snd))
    -- Differentiate under the integral at t
    have hderiv_g : HasDerivAt g (∫ p, F'_int t p ∂P_I) t := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr_pos)
        (F := F_int) (F' := F'_int) (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
      · exact Filter.Eventually.of_forall fun s =>
          ((psiCutoff_continuous hm u δ β).comp (hX_cont_p s)).aestronglyMeasurable
      · exact (integrable_const (1 : ℝ)).mono'
          ((psiCutoff_continuous hm u δ β).comp (hX_cont_p t)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            have hb := psiCutoff_mem_Icc u δ β (X t p.1 p.2.1 p.2.2)
            rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
      · exact (continuous_finsetSum Finset.univ fun j _ =>
          (hgrad_cont_p t j).mul ((continuous_const.mul (hY_cont_p j)).sub
            (continuous_const.mul (hG_cont_p j)))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun p s hs => ?_
        have hst : |s - t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hs_ge : r ≤ s := by linarith [(abs_lt.mp hst).1]
        have h1ms_ge : r ≤ 1 - s := by linarith [(abs_lt.mp hst).2]
        have hs_pos : 0 < s := hr_pos.trans_le hs_ge
        have h1ms_pos : 0 < 1 - s := hr_pos.trans_le h1ms_ge
        have hinv1 : (2 * Real.sqrt s)⁻¹ ≤ (2 * Real.sqrt r)⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs_ge) (by norm_num))
        have hinv2 : (2 * Real.sqrt (1 - s))⁻¹ ≤ (2 * Real.sqrt r)⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1ms_ge) (by norm_num))
        rw [Real.norm_eq_abs]
        dsimp [F'_int, bound]
        calc |∑ j : Fin m, psiGrad u δ β (X s p.1 p.2.1 p.2.2) j *
                ((2 * Real.sqrt s)⁻¹ * Y p.1 j - (2 * Real.sqrt (1 - s))⁻¹ * G p.2.1 j)|
            ≤ ∑ j : Fin m, |psiGrad u δ β (X s p.1 p.2.1 p.2.2) j *
                ((2 * Real.sqrt s)⁻¹ * Y p.1 j - (2 * Real.sqrt (1 - s))⁻¹ * G p.2.1 j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, (4 / δ) * ((2 * Real.sqrt r)⁻¹ * (|Y p.1 j| + |G p.2.1 j|)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              refine mul_le_mul (abs_psiGrad_le hm u hδ β _ j) ?_ (abs_nonneg _) (by positivity)
              calc |(2 * Real.sqrt s)⁻¹ * Y p.1 j - (2 * Real.sqrt (1 - s))⁻¹ * G p.2.1 j|
                  ≤ |(2 * Real.sqrt s)⁻¹ * Y p.1 j| + |(2 * Real.sqrt (1 - s))⁻¹ * G p.2.1 j| :=
                    abs_sub _ _
                _ = (2 * Real.sqrt s)⁻¹ * |Y p.1 j| + (2 * Real.sqrt (1 - s))⁻¹ * |G p.2.1 j| := by
                    rw [abs_mul, abs_mul,
                      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.sqrt s)),
                      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.sqrt (1 - s)))]
                _ ≤ (2 * Real.sqrt r)⁻¹ * |Y p.1 j| + (2 * Real.sqrt r)⁻¹ * |G p.2.1 j| :=
                    add_le_add (mul_le_mul_of_nonneg_right hinv1 (abs_nonneg _))
                      (mul_le_mul_of_nonneg_right hinv2 (abs_nonneg _))
                _ = (2 * Real.sqrt r)⁻¹ * (|Y p.1 j| + |G p.2.1 j|) := by ring
          _ = (4 / δ) * (2 * Real.sqrt r)⁻¹ * ∑ j : Fin m, (|Y p.1 j| + |G p.2.1 j|) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      · refine Filter.Eventually.of_forall fun p s hs => ?_
        have hst : |s - t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hs_pos : 0 < s := by linarith [(abs_lt.mp hst).1]
        have h1ms_pos : 0 < 1 - s := by linarith [(abs_lt.mp hst).2]
        refine hasDerivAt_psiCutoff_comp hm u δ hβ
          (γ := fun s' => X s' p.1 p.2.1 p.2.2)
          (γ' := fun s' j => (2 * Real.sqrt s')⁻¹ * Y p.1 j - (2 * Real.sqrt (1 - s'))⁻¹ * G p.2.1 j)
          fun j => ?_
        have h1 : HasDerivAt (fun s' => Real.sqrt s' * Y p.1 j) ((2 * Real.sqrt s)⁻¹ * Y p.1 j) s :=
          ((Real.hasDerivAt_sqrt hs_pos.ne').mul_const (Y p.1 j)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun s' => Real.sqrt (1 - s') * G p.2.1 j)
            (-((2 * Real.sqrt (1 - s))⁻¹ * G p.2.1 j)) s := by
          have hsub : HasDerivAt (fun s' : ℝ => 1 - s') (-1) s := by
            simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
          have hsq := (Real.hasDerivAt_sqrt h1ms_pos.ne').comp s hsub
          refine (hsq.mul_const (G p.2.1 j)).congr_deriv ?_; ring
        refine ((h1.add h2).add_const (D p.2.2 j)).congr_deriv ?_; ring
    refine ⟨∫ p, F'_int t p ∂P_I, hderiv_g, ?_⟩
    -- Now rewrite ∫ F'_int t ∂P_I via Fubini + ibp_quadForm_term + ibp_gaussLin_term
    have hint_pY : ∀ j : Fin m,
        Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * Y p.1 j) P_I := fun j =>
      ((hint_Y_PI j).const_mul (4 / δ)).mono'
        ((hgrad_cont_p t j).mul (hY_cont_p j)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_psiGrad_le hm u hδ β _ j) (abs_nonneg _))
    have hint_pG : ∀ j : Fin m,
        Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * G p.2.1 j) P_I := fun j =>
      ((hint_G_PI j).const_mul (4 / δ)).mono'
        ((hgrad_cont_p t j).mul (hG_cont_p j)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_psiGrad_le hm u hδ β _ j) (abs_nonneg _))
    have hhess_le_PI : ∀ (p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ)) (j k : Fin m),
        |psiHess u δ β (X t p.1 p.2.1 p.2.2) j k| ≤ 5040 / δ ^ 2 + 8 * β / δ := fun p j k => by
      calc |psiHess u δ β (X t p.1 p.2.1 p.2.2) j k|
          ≤ ∑ k' : Fin m, |psiHess u δ β (X t p.1 p.2.1 p.2.2) j k'| :=
            Finset.single_le_sum (f := fun k' => |psiHess u δ β (X t p.1 p.2.1 p.2.2) j k'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        _ ≤ ∑ j' : Fin m, ∑ k' : Fin m, |psiHess u δ β (X t p.1 p.2.1 p.2.2) j' k'| :=
            Finset.single_le_sum (f := fun j' => ∑ k' : Fin m, |psiHess u δ β (X t p.1 p.2.1 p.2.2) j' k'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ 5040 / δ ^ 2 + 8 * β / δ := sum_abs_psiHess_le hm u hδ hβ _
    have hint_hess_quad : ∀ (j k : Fin m),
        Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * dotProduct p.1 ((T j * T k).mulVec p.1)) P_I := by
      intro j k
      have hq_int : Integrable (fun h : ι → ℝ => |dotProduct h ((T j * T k).mulVec h)|) (stdGaussPi ι) := by
        have hdom : Integrable (fun h : ι → ℝ => ∑ a : ι, ∑ b : ι, |(T j * T k) a b| * |h a * h b|)
            (stdGaussPi ι) :=
          integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
            (integrable_abs_mul_coord_stdGaussPi a b).const_mul _
        have hcont : Continuous (fun h : ι → ℝ => |dotProduct h ((T j * T k).mulVec h)|) := by
          refine continuous_abs.comp ?_
          change Continuous (fun h : ι → ℝ => ∑ a : ι, h a * ∑ b : ι, (T j * T k) a b * h b)
          exact continuous_finsetSum Finset.univ fun a _ =>
            (continuous_apply a).mul (continuous_finsetSum Finset.univ fun b _ =>
              continuous_const.mul (continuous_apply b))
        refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        change |∑ a : ι, h a * ∑ b : ι, (T j * T k) a b * h b| ≤ _
        calc |∑ a : ι, h a * ∑ b : ι, (T j * T k) a b * h b|
            ≤ ∑ a : ι, |h a * ∑ b : ι, (T j * T k) a b * h b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : ι, ∑ b : ι, |(T j * T k) a b| * |h a * h b| := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul]
              refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun b _ => ?_
              rw [abs_mul, abs_mul]; exact le_of_eq (by ring)
      have hq_PI : Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          |dotProduct p.1 ((T j * T k).mulVec p.1)|) P_I := by
        simpa using hq_int.mul_prod (integrable_const (1 : ℝ) (μ := (gaussMeasure N).prod (stdGaussPi (Fin N))))
      have hcont : Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * dotProduct p.1 ((T j * T k).mulVec p.1)) := by
        refine ((continuous_psiHess hm u δ β j k).comp (hX_cont_p t)).mul ?_
        change Continuous (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          ∑ a : ι, p.1 a * ∑ b : ι, (T j * T k) a b * p.1 b)
        exact continuous_finsetSum Finset.univ fun a _ =>
          ((continuous_apply a).comp continuous_fst).mul
            (continuous_finsetSum Finset.univ fun b _ =>
              continuous_const.mul ((continuous_apply b).comp continuous_fst))
      exact (hq_PI.const_mul (5040 / δ ^ 2 + 8 * β / δ)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hhess_le_PI p j k) (abs_nonneg _))
    have hint_hess_tr : ∀ (j k : Fin m),
        Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * (T j * T k).trace) P_I := fun j k =>
      (integrable_const ((5040 / δ ^ 2 + 8 * β / δ) * |(T j * T k).trace|)).mono'
        (((continuous_psiHess hm u δ β j k).comp (hX_cont_p t)).mul continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hhess_le_PI p j k) (abs_nonneg _))
    -- Term 1 via Fubini + ibp_quadForm_term
    have hterm1 : ∀ j : Fin m,
        (2 * Real.sqrt t)⁻¹ * ∫ p, psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * Y p.1 j ∂P_I =
        ∑ k : Fin m, ∫ p, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
          dotProduct p.1 ((T j * T k).mulVec p.1) ∂P_I := by
      intro j
      rw [integral_prod_symm _ (hint_pY j)]
      have hinner : ∀ q : (GaussIdx N → ℝ) × (Fin N → ℝ),
          ∫ h : ι → ℝ, psiGrad u δ β (X t h q.1 q.2) j * Y h j ∂(stdGaussPi ι) =
          2 * Real.sqrt t * ∑ k : Fin m,
            ∫ h : ι → ℝ, psiHess u δ β (X t h q.1 q.2) j k *
              dotProduct h ((T j * T k).mulVec h) ∂(stdGaussPi ι) := fun q => by
        have hXeq : ∀ h : ι → ℝ, X t h q.1 q.2 =
            fun k => Real.sqrt t * dotProduct h ((T k).mulVec h) + (Real.sqrt (1 - t) * G q.1 k + D q.2 k) :=
          fun h => funext fun k => by dsimp [X, Y]; ring
        simp_rw [hXeq]
        exact ibp_quadForm_term hm H hH_herm u hδ hβ t
          (fun k => Real.sqrt (1 - t) * G q.1 k + D q.2 k) j
      simp_rw [hinner]
      rw [integral_const_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity : 2 * Real.sqrt t ≠ 0), one_mul]
      rw [integral_finsetSum _ fun k _ => (hint_hess_quad j k).integral_prod_right]
      refine Finset.sum_congr rfl fun k _ => (integral_prod_symm _ (hint_hess_quad j k)).symm
    -- Term 2 via Fubini + ibp_gaussLin_term
    have hterm2 : ∀ j : Fin m,
        (2 * Real.sqrt (1 - t))⁻¹ * ∫ p, psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * G p.2.1 j ∂P_I =
        ∑ k : Fin m, ∫ p, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * (T j * T k).trace ∂P_I := by
      intro j
      rw [integral_prod _ (hint_pG j)]
      have hinner_h : ∀ h : ι → ℝ,
          Integrable (fun q : (GaussIdx N → ℝ) × (Fin N → ℝ) =>
            psiGrad u δ β (X t h q.1 q.2) j * G q.1 j)
            ((gaussMeasure N).prod (stdGaussPi (Fin N))) →
          ∫ q : (GaussIdx N → ℝ) × (Fin N → ℝ),
            psiGrad u δ β (X t h q.1 q.2) j * G q.1 j ∂((gaussMeasure N).prod (stdGaussPi (Fin N))) =
          2 * Real.sqrt (1 - t) * ∑ k : Fin m,
            ∫ q : (GaussIdx N → ℝ) × (Fin N → ℝ),
              psiHess u δ β (X t h q.1 q.2) j k * (T j * T k).trace
              ∂((gaussMeasure N).prod (stdGaussPi (Fin N))) := by
        intro h hh_int
        rw [integral_prod_symm _ hh_int]
        have hinner_d : ∀ d : Fin N → ℝ,
            ∫ ξ : GaussIdx N → ℝ, psiGrad u δ β (X t h ξ d) j * G ξ j ∂(gaussMeasure N) =
            2 * Real.sqrt (1 - t) * ∑ k : Fin m,
              ∫ ξ : GaussIdx N → ℝ, psiHess u δ β (X t h ξ d) j k * (T j * T k).trace
                ∂(gaussMeasure N) := fun d => by
          have hXeq : ∀ ξ : GaussIdx N → ℝ, X t h ξ d =
              fun k => Real.sqrt (1 - t) * (ZField 0 N (H k) ξ).re + (Real.sqrt t * Y h k + D d k) :=
            fun ξ => funext fun k => by dsimp [X, G]; ring
          simp_rw [hXeq]
          rw [ibp_gaussLin_term hN hm H hH_herm u hδ hβ t (fun k => Real.sqrt t * Y h k + D d k) j]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_mul_const]; ring
        simp_rw [hinner_d]
        rw [integral_const_mul]
        congr 1
        have hq_hess : ∀ k : Fin m,
            Integrable (fun q : (GaussIdx N → ℝ) × (Fin N → ℝ) =>
              psiHess u δ β (X t h q.1 q.2) j k * (T j * T k).trace)
              ((gaussMeasure N).prod (stdGaussPi (Fin N))) := fun k => by
          have hcont_q : Continuous (fun q : (GaussIdx N → ℝ) × (Fin N → ℝ) =>
              psiHess u δ β (X t h q.1 q.2) j k * (T j * T k).trace) :=
            (((continuous_psiHess hm u δ β j k).comp
              ((hX_cont_p t).comp (continuous_const.prodMk continuous_id))).mul continuous_const)
          exact (integrable_const ((5040 / δ ^ 2 + 8 * β / δ) * |(T j * T k).trace|)).mono'
            hcont_q.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hhess_le_PI (h, q) j k) (abs_nonneg _))
        rw [integral_finsetSum _ fun k _ => (hq_hess k).integral_prod_right]
        refine Finset.sum_congr rfl fun k _ => (integral_prod_symm _ (hq_hess k)).symm
      have hae : ∀ᵐ h ∂(stdGaussPi ι),
          ∫ q : (GaussIdx N → ℝ) × (Fin N → ℝ),
            psiGrad u δ β (X t h q.1 q.2) j * G q.1 j ∂((gaussMeasure N).prod (stdGaussPi (Fin N))) =
          2 * Real.sqrt (1 - t) * ∑ k : Fin m,
            ∫ q : (GaussIdx N → ℝ) × (Fin N → ℝ),
              psiHess u δ β (X t h q.1 q.2) j k * (T j * T k).trace
              ∂((gaussMeasure N).prod (stdGaussPi (Fin N))) := by
        filter_upwards [(hint_pG j).prod_right_ae] with h hh
        exact hinner_h h hh
      rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity : 2 * Real.sqrt (1 - t) ≠ 0), one_mul]
      rw [integral_finsetSum _ fun k _ => (hint_hess_tr j k).integral_prod_left]
      refine Finset.sum_congr rfl fun k _ => (integral_prod _ (hint_hess_tr j k)).symm
    -- Combine into ∫ p, ∑ j, ∑ k, psiHess (X t) j k * (hᵀ (S j k) h - tr(S j k)) ∂P_I
    let S : Fin m → Fin m → Matrix ι ι ℝ := fun j k => (1 / 2 : ℝ) • (T j * T k + T k * T j)
    have hS_quad : ∀ (h : ι → ℝ) (j k : Fin m),
        dotProduct h ((T j * T k).mulVec h) = dotProduct h ((S j k).mulVec h) := by
      intro h j k
      have hT_tr_j : (T j)ᵀ = T j := by simpa [Matrix.IsHermitian] using realBlock_isSymmetric (hH_herm j)
      have hT_tr_k : (T k)ᵀ = T k := by simpa [Matrix.IsHermitian] using realBlock_isSymmetric (hH_herm k)
      have hrev : dotProduct h ((T k * T j).mulVec h) = dotProduct h ((T j * T k).mulVec h) := by
        have htr : (T k * T j) = (T j * T k)ᵀ := by
          rw [Matrix.transpose_mul, hT_tr_j, hT_tr_k]
        rw [htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      dsimp [S]
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hrev, smul_eq_mul]
      ring
    have hS_tr : ∀ j k : Fin m, (T j * T k).trace = (S j k).trace := by
      intro j k
      dsimp [S]
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm (T k) (T j), smul_eq_mul]
      ring
    have hg'_eq : ∫ p, F'_int t p ∂P_I =
        ∫ p, ∑ j : Fin m, ∑ k : Fin m,
          psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace) ∂P_I := by
      have hF'_rew : ∀ p, F'_int t p =
          ∑ j : Fin m, ((2 * Real.sqrt t)⁻¹ * (psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * Y p.1 j) -
            (2 * Real.sqrt (1 - t))⁻¹ * (psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * G p.2.1 j)) := by
        intro p; dsimp [F'_int]; refine Finset.sum_congr rfl fun j _ => by ring
      have hsub_int : ∀ j : Fin m,
          Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
            (2 * Real.sqrt t)⁻¹ * (psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * Y p.1 j) -
              (2 * Real.sqrt (1 - t))⁻¹ * (psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * G p.2.1 j)) P_I :=
        fun j => ((hint_pY j).const_mul _).sub ((hint_pG j).const_mul _)
      simp_rw [hF'_rew]
      rw [integral_finsetSum _ fun j _ => hsub_int j]
      have hterm_eq : ∀ j : Fin m,
          ∫ p, ((2 * Real.sqrt t)⁻¹ * (psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * Y p.1 j) -
            (2 * Real.sqrt (1 - t))⁻¹ * (psiGrad u δ β (X t p.1 p.2.1 p.2.2) j * G p.2.1 j)) ∂P_I =
          ∑ k : Fin m, ∫ p, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace) ∂P_I := by
        intro j
        rw [integral_sub ((hint_pY j).const_mul _) ((hint_pG j).const_mul _),
          integral_const_mul, integral_const_mul, hterm1 j, hterm2 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← integral_sub (hint_hess_quad j k) (hint_hess_tr j k)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only; rw [hS_quad p.1 j k, hS_tr j k]; ring
      simp_rw [hterm_eq]
      have hsum_inner : ∀ j : Fin m,
          ∑ k : Fin m, ∫ p, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace) ∂P_I =
          ∫ p, ∑ k : Fin m, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace) ∂P_I := fun j => by
        rw [← integral_finsetSum _ fun k _ => ?_]
        have hrew : (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
            psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
              (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)) =
            fun p => psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * dotProduct p.1 ((T j * T k).mulVec p.1) -
              psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * (T j * T k).trace := by
          funext p; rw [hS_quad p.1 j k, hS_tr j k]; ring
        rw [hrew]; exact (hint_hess_quad j k).sub (hint_hess_tr j k)
      simp_rw [hsum_inner]
      rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_]
      have hrew : (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)) =
          fun p => psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * dotProduct p.1 ((T j * T k).mulVec p.1) -
            psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * (T j * T k).trace := by
        funext p; rw [hS_quad p.1 j k, hS_tr j k]; ring
      rw [hrew]; exact (hint_hess_quad j k).sub (hint_hess_tr j k)
    rw [hg'_eq]
    -- Pointwise bound by (5040/δ² + 8β/δ) * sup_{j, k} |hᵀ S_{jk} h - tr S_{jk}|
    have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
    let Zsup : (ι → ℝ) → ℝ := fun h =>
      Finset.univ.sup' hne (fun jk : Fin m × Fin m =>
        |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|)
    have hZsup_ge : ∀ (h : ι → ℝ) (j k : Fin m),
        |dotProduct h ((S j k).mulVec h) - (S j k).trace| ≤ Zsup h := fun h j k =>
      Finset.le_sup' (f := fun jk : Fin m × Fin m =>
        |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|) (Finset.mem_univ (j, k))
    have hZsup_int_h : Integrable Zsup (stdGaussPi ι) := by
      have hterm_cont : ∀ jk : Fin m × Fin m, Continuous (fun h : ι → ℝ =>
          |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|) := by
        rintro ⟨j, k⟩
        refine continuous_abs.comp (Continuous.sub ?_ continuous_const)
        change Continuous (fun h : ι → ℝ => ∑ p : ι, h p * ∑ q : ι, S j k p q * h q)
        exact continuous_finsetSum Finset.univ fun p _ =>
          (continuous_apply p).mul (continuous_finsetSum Finset.univ fun q _ =>
            continuous_const.mul (continuous_apply q))
      have hterm_int : ∀ jk : Fin m × Fin m, Integrable (fun h : ι → ℝ =>
          |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|) (stdGaussPi ι) := by
        rintro ⟨j, k⟩
        have hdom : Integrable (fun h : ι → ℝ =>
            (∑ p : ι, ∑ q : ι, |S j k p q| * |h p * h q|) + |(S j k).trace|) (stdGaussPi ι) :=
          (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (integrable_abs_mul_coord_stdGaussPi p q).const_mul _).add (integrable_const _)
        refine hdom.mono' (hterm_cont (j, k)).aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ (le_refl _))
        change |∑ p : ι, h p * ∑ q : ι, S j k p q * h q| ≤ _
        calc |∑ p : ι, h p * ∑ q : ι, S j k p q * h q|
            ≤ ∑ p : ι, |h p * ∑ q : ι, S j k p q * h q| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : ι, ∑ q : ι, |S j k p q| * |h p * h q| := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [abs_mul]
              refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_mul]; exact le_of_eq (by ring)
      have hdom : Integrable (fun h : ι → ℝ =>
          ∑ jk : Fin m × Fin m, |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|) (stdGaussPi ι) :=
        integrable_finsetSum _ fun jk _ => hterm_int jk
      have hZ_cont : Continuous Zsup := by
        have : ∀ (s : Finset (Fin m × Fin m)) (hs : s.Nonempty),
            Continuous (fun h : ι → ℝ =>
              s.sup' hs (fun jk => |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|)) := by
          intro s hs
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hterm_cont a
          | cons a s ha hs ih =>
            have heq : (fun h : ι → ℝ => (Finset.cons a s ha).sup' (Finset.cons_nonempty _)
                (fun jk => |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|)) =
                fun h => max (|dotProduct h ((S a.1 a.2).mulVec h) - (S a.1 a.2).trace|)
                  (s.sup' hs (fun jk => |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|)) := by
              funext h; exact Finset.sup'_cons hs _
            rw [heq]; exact (hterm_cont a).max ih
        exact this Finset.univ hne
      refine hdom.mono' hZ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
      have hnn : 0 ≤ Zsup h := (abs_nonneg _).trans (hZsup_ge h ⟨0, hm⟩ ⟨0, hm⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine Finset.sup'_le hne _ fun jk _ =>
        Finset.single_le_sum (f := fun a : Fin m × Fin m =>
          |dotProduct h ((S a.1 a.2).mulVec h) - (S a.1 a.2).trace|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ jk)
    have hZsup_int_PI : Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        (5040 / δ ^ 2 + 8 * β / δ) * Zsup p.1) P_I := by
      have h := (hZsup_int_h.const_mul (5040 / δ ^ 2 + 8 * β / δ)).mul_prod
        (integrable_const (1 : ℝ) (μ := (gaussMeasure N).prod (stdGaussPi (Fin N))))
      simpa using h
    have hpt : ∀ p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ),
        |∑ j : Fin m, ∑ k : Fin m, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
          (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)| ≤
        (5040 / δ ^ 2 + 8 * β / δ) * Zsup p.1 := by
      intro p
      have hZnn : 0 ≤ Zsup p.1 := (abs_nonneg _).trans (hZsup_ge p.1 ⟨0, hm⟩ ⟨0, hm⟩)
      calc |∑ j : Fin m, ∑ k : Fin m, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
              (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)|
          ≤ ∑ j : Fin m, ∑ k : Fin m, |psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
              (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ j : Fin m, ∑ k : Fin m, |psiHess u δ β (X t p.1 p.2.1 p.2.2) j k| * Zsup p.1 := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZsup_ge p.1 j k) (abs_nonneg _)
        _ = (∑ j : Fin m, ∑ k : Fin m, |psiHess u δ β (X t p.1 p.2.1 p.2.2) j k|) * Zsup p.1 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ ≤ (5040 / δ ^ 2 + 8 * β / δ) * Zsup p.1 :=
            mul_le_mul_of_nonneg_right (sum_abs_psiHess_le hm u hδ hβ _) hZnn
    have hint_lhs : Integrable (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
        ∑ j : Fin m, ∑ k : Fin m, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
          (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)) P_I := by
      refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
      have hrew : (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
          psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)) =
          fun p => psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * dotProduct p.1 ((T j * T k).mulVec p.1) -
            psiHess u δ β (X t p.1 p.2.1 p.2.2) j k * (T j * T k).trace := by
        funext p; rw [hS_quad p.1 j k, hS_tr j k]; ring
      rw [hrew]; exact (hint_hess_quad j k).sub (hint_hess_tr j k)
    have hS_op : ∀ j k : Fin m, ∀ w : ι → ℝ,
        ∑ p : ι, ((S j k).mulVec w p) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * ∑ p : ι, (w p) ^ 2 := fun j k w =>
      symProd_opNorm_le (r := (N : ℝ)⁻¹) (by positivity)
        (realBlock_opNorm_le hN (hH_op j)) (realBlock_opNorm_le hN (hH_op k)) w
    have hmax_le := expect_max_quadForm_le hN hm S
      (fun j k => symProd_isHermitian (realBlock_isSymmetric (hH_herm j))
        (realBlock_isSymmetric (hH_herm k)))
      hS_op hN_large
    calc |∫ p, ∑ j : Fin m, ∑ k : Fin m, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace) ∂P_I|
        ≤ ∫ p, |∑ j : Fin m, ∑ k : Fin m, psiHess u δ β (X t p.1 p.2.1 p.2.2) j k *
            (dotProduct p.1 ((S j k).mulVec p.1) - (S j k).trace)| ∂P_I :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, (5040 / δ ^ 2 + 8 * β / δ) * Zsup p.1 ∂P_I :=
          integral_mono hint_lhs.abs hZsup_int_PI hpt
      _ = (5040 / δ ^ 2 + 8 * β / δ) * ∫ h : ι → ℝ, Zsup h ∂(stdGaussPi ι) := by
          have hmul : (fun p : (ι → ℝ) × (GaussIdx N → ℝ) × (Fin N → ℝ) =>
              (5040 / δ ^ 2 + 8 * β / δ) * Zsup p.1) =
              fun p => ((5040 / δ ^ 2 + 8 * β / δ) * Zsup p.1) * (1 : ℝ) := by
            funext p; rw [mul_one]
          rw [hmul, integral_prod_mul (μ := stdGaussPi ι)
            (ν := (gaussMeasure N).prod (stdGaussPi (Fin N)))
            (fun h => (5040 / δ ^ 2 + 8 * β / δ) * Zsup h) (fun _ => (1 : ℝ)),
            integral_const, probReal_univ, one_smul, mul_one, integral_const_mul]
      _ ≤ (5040 / δ ^ 2 + 8 * β / δ) * (5 * Real.sqrt (L0 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = M := by dsimp [M]; ring
  -- Mean Value Theorem on [ε, 1 - ε] gives |g (1 - ε) - g ε| ≤ M for all ε ∈ (0, 1/2),
  -- then continuity at 0 and 1 gives |g 1 - g 0| ≤ M
  have hdiff_le : |g 1 - g 0| ≤ M := by
    by_contra hlt
    push Not at hlt
    let η : ℝ := (|g 1 - g 0| - M) / 3
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hcont0 := hg_cont 0 ⟨le_refl 0, by norm_num⟩
    have hcont1 := hg_cont 1 ⟨by norm_num, le_refl 1⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont0 hcont1
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hcont0 η hη_pos
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hcont1 η hη_pos
    let ε : ℝ := min (1 / 4) (min (r₀ / 2) (r₁ / 2))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_lt : ε < 1 - ε := by
      have : ε ≤ 1 / 4 := min_le_left _ _
      linarith
    have h0_close : |g ε - g 0| < η := by
      have hmem : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε_pos.le, by have := min_le_left (1 / 4 : ℝ) (min (r₀ / 2) (r₁ / 2)); linarith⟩
      have hd : dist ε 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
      simpa [Real.dist_eq] using hr₀ hmem hd
    have h1_close : |g (1 - ε) - g 1| < η := by
      have hmem : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by have := min_le_left (1 / 4 : ℝ) (min (r₀ / 2) (r₁ / 2)); linarith, by linarith⟩
      have hd : dist (1 - ε) 1 < r₁ := by
        rw [Real.dist_eq, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
      simpa [Real.dist_eq] using hr₁ hmem hd
    -- Apply MVT on [ε, 1 - ε]
    have hdiff_on : DifferentiableOn ℝ g (Set.Ioo ε (1 - ε)) := fun t ht =>
      let ⟨_, hd, _⟩ := hg_deriv_bound t ⟨hε_pos.trans ht.1, ht.2.trans (by linarith)⟩
      hd.differentiableAt.differentiableWithinAt
    have hcont_sub : ContinuousOn g (Set.Icc ε (1 - ε)) :=
      hg_cont.mono fun t ht => ⟨hε_pos.le.trans ht.1, ht.2.trans (by linarith)⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hε_lt hcont_sub hdiff_on
    obtain ⟨g', hdg', hg'_le⟩ := hg_deriv_bound c ⟨hε_pos.trans hc.1, hc.2.trans (by linarith)⟩
    rw [hdg'.deriv] at hslope
    have hsub_le : |g (1 - ε) - g ε| ≤ M := by
      have heq : g (1 - ε) - g ε = g' * (1 - ε - ε) := by
        have hne : 1 - ε - ε ≠ 0 := by linarith
        field_simp [hne] at hslope
        linarith
      rw [heq, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε - ε)]
      have hlen : 1 - ε - ε ≤ 1 := by linarith
      calc |g'| * (1 - ε - ε) ≤ M * 1 :=
            mul_le_mul hg'_le hlen (by linarith) (by dsimp [M]; positivity)
        _ = M := mul_one M
    have htri : |g 1 - g 0| ≤ |g 1 - g (1 - ε)| + |g (1 - ε) - g ε| + |g ε - g 0| := by
      have : g 1 - g 0 = (g 1 - g (1 - ε)) + (g (1 - ε) - g ε) + (g ε - g 0) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    rw [abs_sub_comm (g 1) (g (1 - ε))] at htri
    dsimp [η] at h0_close h1_close
    linarith
  rw [← hg1, ← hg0]
  have hnn : 0 ≤ 4 * Real.sqrt (L0 / (N : ℝ)) := by positivity
  dsimp [M] at hdiff_le
  linarith

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
