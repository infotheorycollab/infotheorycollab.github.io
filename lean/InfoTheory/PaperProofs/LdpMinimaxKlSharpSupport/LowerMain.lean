import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LowerFinite
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Varying-design converse: Gaussian lower bound for `√n R_n(Q_n)`
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

section LogLimits
variable {N : ℕ → ℕ}

lemma tendsto_sqrt_natCast (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => Real.sqrt (N j)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)

lemma tendsto_inv_sqrt (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (Real.sqrt (N j))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_sqrt_natCast hN)

lemma tendsto_log_remainder (hN : Tendsto N atTop atTop) (u : ℝ) :
    Tendsto (fun j => (N j : ℝ) * (Real.log (1 + (Real.sqrt (N j))⁻¹ * u) -
      (Real.sqrt (N j))⁻¹ * u)) atTop (𝓝 (-(u ^ 2 / 2))) := by
  have hs := tendsto_inv_sqrt hN
  have hx : Tendsto (fun j => |(Real.sqrt (N j))⁻¹ * u|) atTop (𝓝 0) := by
    have := (hs.mul_const u).abs; simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun j => 2 * u ^ 2 * |(Real.sqrt (N j))⁻¹ * u|) atTop (𝓝 0) := by
    have := hx.const_mul (2 * u ^ 2); simpa using this
  refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hb
  filter_upwards [hx.eventually_le_const (by norm_num : (0:ℝ) < 1 / 2), hN.eventually_gt_atTop 0]
    with j hj hNj
  set x := (Real.sqrt (N j))⁻¹ * u with hxdef
  have hNr : (0:ℝ) < N j := by exact_mod_cast hNj
  have hNx : (N j : ℝ) * x ^ 2 = u ^ 2 := by
    rw [hxdef, mul_pow, inv_pow, Real.sq_sqrt hNr.le, ← mul_assoc, mul_inv_cancel₀ hNr.ne', one_mul]
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  have h2 : (∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x) =
      Real.log (1 + x) - x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ]; ring
  rw [h2, abs_neg] at h1
  have h3 : |x| ^ (2 + 1) / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have h0 : (0:ℝ) ≤ |x| ^ 3 := by positivity
    have := mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 / 2 - |x|)
    norm_num
    nlinarith
  rw [Real.norm_eq_abs]
  have h4 : (N j : ℝ) * (Real.log (1 + x) - x) - -(u ^ 2 / 2) =
      N j * (Real.log (1 + x) - x + x ^ 2 / 2) := by rw [← hNx]; ring
  rw [h4, abs_mul, abs_of_pos hNr]
  calc (N j : ℝ) * |Real.log (1 + x) - x + x ^ 2 / 2| ≤ N j * (2 * |x| ^ 3) := by
        gcongr; exact h1.trans h3
    _ = 2 * (N j * x ^ 2) * |x| := by rw [← sq_abs x]; ring
    _ = _ := by rw [hNx]

lemma tendsto_log_first (hN : Tendsto N atTop atTop) (u : ℝ) :
    Tendsto (fun j => Real.sqrt (N j) * Real.log (1 + (Real.sqrt (N j))⁻¹ * u)) atTop (𝓝 u) := by
  have h := ((tendsto_inv_sqrt hN).mul (tendsto_log_remainder hN u)).add_const u
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with j hNj
  have hq : 0 < Real.sqrt (N j) := Real.sqrt_pos.mpr (by exact_mod_cast hNj)
  have h1 : (Real.sqrt (N j))⁻¹ * (N j : ℝ) = Real.sqrt (N j) := by
    nth_rewrite 2 [← Real.mul_self_sqrt (Nat.cast_nonneg (N j))]
    rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  rw [← mul_assoc, h1, mul_sub, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]; ring

end LogLimits

variable {k : ℕ} {α : Type*} [Fintype α] {ℓ : α → Fin k → ℝ}

/-- `bᵀ M(p,Q) b'` in terms of scores. -/
lemma infoM_scores {a : α → ℝ} {Q : DMC (Fin k) α} (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q)
    (p : ProbDist (Fin k)) (b b' : Fin k → ℝ) :
    b ⬝ᵥ infoM Q p.pmf *ᵥ b' =
      ∑ y, outputMarginal Q p.pmf y * (score ℓ p.pmf b y * score ℓ p.pmf b' y) := by
  have h1 : ∀ y, outputMarginal Q p.pmf y * (score ℓ p.pmf b y * score ℓ p.pmf b' y) =
      outputMarginal Q b y * outputMarginal Q b' y / outputMarginal Q p.pmf y := by
    intro y
    have hp := (lp_pos hℓ p y).ne'
    rw [hQ.marg, hQ.marg, hQ.marg, score, score]
    rcases eq_or_ne (a y) 0 with h | h
    · simp [h]
    · field_simp
  rw [Finset.sum_congr rfl fun y _ => h1 y]
  simp only [dotProduct, mulVec, infoM]
  generalize outputMarginal Q p.pmf = D
  simp only [Finset.mul_sum, Finset.sum_mul, outputMarginal, Finset.sum_div]
  calc _ = ∑ i, ∑ y, ∑ i', b i * (Q.trans i y * Q.trans i' y / D y * b' i') :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ y, ∑ i, ∑ i', b i * (Q.trans i y * Q.trans i' y / D y * b' i') := Finset.sum_comm
    _ = ∑ y, ∑ i', ∑ i, b i * (Q.trans i y * Q.trans i' y / D y * b' i') :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun i _ => by ring

/-- Rows `Rᵀ b_l`. -/
def rowB {M : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (b : Fin M → Fin k → ℝ) :
    Matrix (Fin M) (Fin k) ℝ := fun l => Rᵀ *ᵥ b l

/-- Limiting mean of the log-likelihood vector. -/
noncomputable def meanB {M : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (b : Fin M → Fin k → ℝ) :
    Fin M → ℝ := fun l => -(rowB R b l ⬝ᵥ rowB R b l / 2)

/-- Single-letter log-likelihood increments. -/
noncomputable def incr {M : ℕ} (ℓ : α → Fin k → ℝ) (p : Fin k → ℝ) (b : Fin M → Fin k → ℝ) (s : ℝ)
    (y : α) : EuclideanSpace ℝ (Fin M) := toLp 2 fun l => Real.log (1 + s * score ℓ p (b l) y)

lemma marg_nonneg' (Q : DMC (Fin k) α) (p₀ : ProbDist (Fin k)) (y : α) :
    0 ≤ outputMarginal Q p₀.pmf y := outputMarginal_nonneg _ p₀.nonneg _

lemma marg_sum' (Q : DMC (Fin k) α) (p₀ : ProbDist (Fin k)) :
    ∑ y, outputMarginal Q p₀.pmf y = 1 := by rw [sum_outputMarginal]; exact p₀.sum_one

/-- The log-likelihood vectors of the local alternatives converge weakly to the Gaussian limit. -/
theorem loglik_weak (hℓ : ∀ y x, 0 < ℓ y x) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {as : ℕ → α → ℝ} {a : α → ℝ} {Qs : ℕ → DMC (Fin k) α} {Q : DMC (Fin k) α}
    (hQs : ∀ j, PatChan ℓ (as j) (Qs j)) (hQ : PatChan ℓ a Q)
    (has : ∀ y, Tendsto (fun j => as j y) atTop (𝓝 (a y)))
    (p₀ : ProbDist (Fin k)) {R : Matrix (Fin k) (Fin k) ℝ} (hR : R * Rᵀ = infoM Q p₀.pmf)
    {M : ℕ} (b : Fin M → Fin k → ℝ) (hb0 : ∀ l, ∑ i, b l i = 0) :
    Tendsto (fun j => pushP (marg_nonneg' (Qs j) p₀) (marg_sum' (Qs j) p₀) (N j)
      fun y => ∑ r, incr ℓ p₀.pmf b (Real.sqrt (N j))⁻¹ (y r)) atTop
      (𝓝 (gNP (meanB R b) (rowB R b * (rowB R b)ᵀ))) := by
  have hq : ∀ y, Tendsto (fun j => outputMarginal (Qs j) p₀.pmf y) atTop
      (𝓝 (outputMarginal Q p₀.pmf y)) := by
    intro y; simp only [(hQs _).marg, hQ.marg]; exact (has y).mul_const _
  have hSe : ∀ l l', (rowB R b * (rowB R b)ᵀ) l l' = ∑ y, outputMarginal Q p₀.pmf y *
      (score ℓ p₀.pmf (b l) y * score ℓ p₀.pmf (b l') y) := by
    intro l l'
    rw [← infoM_scores hℓ hQ p₀ (b l) (b l'), ← hR, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
    rfl
  have hS : (rowB R b * (rowB R b)ᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose (rowB R b)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine tendsto_pushM_gaussian hN (fun j => marg_nonneg' (Qs j) p₀) (fun j => marg_sum' (Qs j) p₀)
    hq (v := fun y l => score ℓ p₀.pmf (b l) y) (fun y l => tendsto_log_first hN _) ?_ hS hSe
  intro l
  have h1 : Tendsto (fun j => ∑ y, outputMarginal (Qs j) p₀.pmf y * ((N j : ℝ) *
      (Real.log (1 + (Real.sqrt (N j))⁻¹ * score ℓ p₀.pmf (b l) y) -
        (Real.sqrt (N j))⁻¹ * score ℓ p₀.pmf (b l) y))) atTop
      (𝓝 (∑ y, outputMarginal Q p₀.pmf y * (-(score ℓ p₀.pmf (b l) y ^ 2 / 2)))) :=
    tendsto_finsetSum _ fun y _ => (hq y).mul (tendsto_log_remainder hN _)
  have h2 : ∑ y, outputMarginal Q p₀.pmf y * (-(score ℓ p₀.pmf (b l) y ^ 2 / 2)) = meanB R b l := by
    have : rowB R b l ⬝ᵥ rowB R b l = ∑ y, outputMarginal Q p₀.pmf y *
      (score ℓ p₀.pmf (b l) y * score ℓ p₀.pmf (b l) y) := hSe l l
    rw [meanB, this, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2] at h1
  refine h1.congr fun j => ?_
  have h3 : ∑ y, outputMarginal (Qs j) p₀.pmf y * score ℓ p₀.pmf (b l) y = 0 := by
    have : ∀ y, outputMarginal (Qs j) p₀.pmf y * score ℓ p₀.pmf (b l) y =
        outputMarginal (Qs j) (b l) y := by
      intro y
      rw [score, (hQs j).marg, (hQs j).marg]
      have := (lp_pos hℓ p₀ y).ne'
      field_simp
    rw [Finset.sum_congr rfl fun y _ => this y, sum_outputMarginal]; exact hb0 l
  have h4 : ∑ y, outputMarginal (Qs j) p₀.pmf y * ((N j : ℝ) *
      (Real.log (1 + (Real.sqrt (N j))⁻¹ * score ℓ p₀.pmf (b l) y) -
        (Real.sqrt (N j))⁻¹ * score ℓ p₀.pmf (b l) y)) =
      (N j : ℝ) * ∑ y, outputMarginal (Qs j) p₀.pmf y *
        Real.log (1 + (Real.sqrt (N j))⁻¹ * score ℓ p₀.pmf (b l) y) -
      (N j : ℝ) * (Real.sqrt (N j))⁻¹ * ∑ y, outputMarginal (Qs j) p₀.pmf y *
        score ℓ p₀.pmf (b l) y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h4, h3, mul_zero, sub_zero]
  rfl

/-- Gaussian side: the integrated functional under the limit law dominates the Bayes risk. -/
theorem gauss_side {ι : Type*} [Fintype ι] {M : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin M → Fin k → ℝ) {h : Fin M → ι → ℝ} (hh : ∀ l i, 0 ≤ h l i) (w : Fin M → ℝ≥0)
    (hw : ∑ l, w l = 1) :
    bayes (fun l => gN (Rᵀ *ᵥ b l) 1) h w ≤
      ∫⁻ x, ENNReal.ofReal (gF (fun l => (w l : ℝ)) h x.ofLp)
        ∂(gN (meanB R b) (rowB R b * (rowB R b)ᵀ)) := by
  have hwR : ∑ l, (w l : ℝ) = 1 := by rw [← NNReal.coe_sum, hw]; rfl
  have hw0 : ∀ l, 0 ≤ (w l : ℝ) := fun l => (w l).coe_nonneg
  refine (bayes_le_gF (fun l => Rᵀ *ᵥ b l) hh w hw).trans (le_of_eq ?_)
  have h1 := gN_map (PosSemidef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef) (rowB R b) 0
    (meanB R b)
  rw [mulVec_zero, zero_add, Matrix.mul_one] at h1
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin k) =>
      (toLp 2 (rowB R b *ᵥ x.ofLp + meanB R b) : EuclideanSpace ℝ (Fin M)) := by fun_prop
  have hf : Continuous fun x : EuclideanSpace ℝ (Fin M) => gF (fun l => (w l : ℝ)) h x.ofLp :=
    (continuous_gF hw0 hwR).comp (PiLp.continuous_ofLp 2 _)
  rw [← h1, lintegral_map hf.measurable.ennreal_ofReal hcont.measurable]
  refine lintegral_congr fun z => ?_
  congr 2

/-- **Varying-design converse, finite-prior form.** If `Q_j → Q` along a fixed positive pattern and
`N_j → ∞`, then `liminf √N_j R_{N_j}(Q_j)` is at least the Bayes risk of any finite prior on the
tangent cone at `p₀` in the limiting Gaussian experiment `Z ~ N(Rᵀ b, I)`, `R Rᵀ = M(p₀,Q)`. -/
theorem lower_bayes (hℓ : ∀ y x, 0 < ℓ y x) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {as : ℕ → α → ℝ} {a : α → ℝ} {Qs : ℕ → DMC (Fin k) α} {Q : DMC (Fin k) α}
    (hQs : ∀ j, PatChan ℓ (as j) (Qs j)) (hQ : PatChan ℓ a Q)
    (has : ∀ y, Tendsto (fun j => as j y) atTop (𝓝 (a y)))
    (p₀ : ProbDist (Fin k)) {R : Matrix (Fin k) (Fin k) ℝ} (hR : R * Rᵀ = infoM Q p₀.pmf)
    {M : ℕ} (b : Fin M → Fin k → ℝ) (hb0 : ∀ l, ∑ i, b l i = 0)
    (hb : ∀ l, ∀ i ∈ zeroSet p₀.pmf, 0 ≤ b l i) (w : Fin M → ℝ≥0) (hw : ∑ l, w l = 1) :
    bayes (fun l => gN (Rᵀ *ᵥ b l) 1) (fun l (i : zeroSet p₀.pmf) => b l i) w ≤
      liminf (fun j => ENNReal.ofReal (Real.sqrt (N j)) * minimaxRisk (Qs j) (N j)) atTop := by
  have hwR : ∑ l, (w l : ℝ) = 1 := by rw [← NNReal.coe_sum, hw]; rfl
  have hw0 : ∀ l, 0 ≤ (w l : ℝ) := fun l => (w l).coe_nonneg
  have hh : ∀ l (i : zeroSet p₀.pmf), 0 ≤ b l i := fun l i => hb l i i.2
  have hf : Continuous fun x : EuclideanSpace ℝ (Fin M) =>
      gF (fun l => (w l : ℝ)) (fun l (i : zeroSet p₀.pmf) => b l i) x.ofLp :=
    (continuous_gF hw0 hwR).comp (PiLp.continuous_ofLp 2 _)
  have hlim := lintegral_le_liminf_of_tendsto (loglik_weak hℓ hN hQs hQ has p₀ hR b hb0) hf
    fun x => gF_nonneg hw0 hwR hh _
  rw [coe_gNP] at hlim
  refine (gauss_side R b hh w hw).trans (hlim.trans (liminf_le_liminf ?_))
  -- finite-sample side
  have hs := tendsto_inv_sqrt hN
  have e1 : ∀ᶠ j in atTop, ∀ l i, 0 ≤ p₀.pmf i + b l i * (Real.sqrt (N j))⁻¹ := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun i => ?_
    rcases (p₀.nonneg i).eq_or_lt with h0 | h0
    · refine Eventually.of_forall fun j => ?_
      rw [← h0, zero_add]
      exact mul_nonneg (hb l i (mem_zeroSet.mpr h0.symm)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · have : Tendsto (fun j => p₀.pmf i + b l i * (Real.sqrt (N j))⁻¹) atTop (𝓝 (p₀.pmf i)) := by
        have := (hs.const_mul (b l i)).const_add (p₀.pmf i); simpa using this
      exact (this.eventually_const_lt h0).mono fun _ hx => hx.le
  have e2 : ∀ᶠ j in atTop, ∀ l y, 0 < 1 + (Real.sqrt (N j))⁻¹ * score ℓ p₀.pmf (b l) y := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun y => ?_
    have : Tendsto (fun j => 1 + (Real.sqrt (N j))⁻¹ * score ℓ p₀.pmf (b l) y) atTop (𝓝 1) := by
      have := (hs.mul_const (score ℓ p₀.pmf (b l) y)).const_add 1; simpa using this
    exact this.eventually_const_lt one_pos
  filter_upwards [e1, e2, hN.eventually_gt_atTop 0] with j h1 h2 h3
  have key := finite_lower hℓ (hQs j) h3 p₀ b hb0 hb w hw h1 h2
  refine le_trans (le_of_eq ?_) key
  rw [coe_pushP, lintegral_pushM]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 3
  funext l
  simp [incr, WithLp.ofLp_sum, Finset.sum_apply]

/-- Converse in minimax form: supremum over all finite priors on the tangent cone. -/
theorem lower_mmx (hℓ : ∀ y x, 0 < ℓ y x) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {as : ℕ → α → ℝ} {a : α → ℝ} {Qs : ℕ → DMC (Fin k) α} {Q : DMC (Fin k) α}
    (hQs : ∀ j, PatChan ℓ (as j) (Qs j)) (hQ : PatChan ℓ a Q)
    (has : ∀ y, Tendsto (fun j => as j y) atTop (𝓝 (a y)))
    (p₀ : ProbDist (Fin k)) {R : Matrix (Fin k) (Fin k) ℝ} (hR : R * Rᵀ = infoM Q p₀.pmf) :
    mmx (fun b : {b : Fin k → ℝ // ∑ i, b i = 0 ∧ ∀ i ∈ zeroSet p₀.pmf, 0 ≤ b i} =>
      gN (Rᵀ *ᵥ b.1) 1) (fun b (i : zeroSet p₀.pmf) => b.1 i) ≤
      liminf (fun j => ENNReal.ofReal (Real.sqrt (N j)) * minimaxRisk (Qs j) (N j)) atTop := by
  rw [mmx_eq_iSup_bayes ⟨0, by simp, fun _ _ => le_rfl⟩
    (fun b => by
      have := gN_ac (PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef) (Rᵀ *ᵥ b.1)
      simpa using this) fun b i => b.2.2 i i.2]
  exact iSup_le fun M => iSup_le fun θ => iSup_le fun w => iSup_le fun hw =>
    lower_bayes hℓ hN hQs hQ has p₀ hR (fun l => (θ l).1) (fun l => (θ l).2.1)
      (fun l => (θ l).2.2) w hw

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
