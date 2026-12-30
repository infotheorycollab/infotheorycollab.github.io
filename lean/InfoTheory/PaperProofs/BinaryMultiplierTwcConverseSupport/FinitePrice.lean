import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.HwClosedFormAndDual

/-!
# Proposition 2: Pointwise Suboptimality of the Zero-Residual Kernel at Every Finite Price

Proves Proposition 2 (`prop:finite_price`) of `paper/binary-multiplier-twc-converse/main.tex`:
At every strictly positive product input distribution `Bern(α) × Bern(β)` with `α, β ∈ (0, 1)`
and every finite dependence price `ν ≥ 0`, there exists a binary kernel `K_ε` with strictly
positive residual dependence `I(X₁; X₂ | Y, B) > 0` that strictly lowers the pointwise
Lagrangian cost `L_ν(K) = I(X₁; B | X₂, Y) + I(X₂; B | X₁, Y) + ν I(X₁; X₂ | Y, B)`
relative to the Hekstra–Willems kernel `K_HW`.
-/

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BinaryMultiplierTwoWayChannel

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

/-- Joint distribution of `(X₁, X₂, Y, B)` induced by input law `q` and kernel `K`. -/
noncomputable def pointwiseJoint {B : Type*} [Fintype B] (q : ProbDist (Bool × Bool))
    (K : Bool → Bool → Bool → ProbDist B) : ProbDist (Bool × Bool × Bool × B) where
  pmf := fun t =>
    if t.2.2.1 = bmcOutput t.1 t.2.1 then
      q.pmf (t.1, t.2.1) * (K t.1 t.2.1 t.2.2.1).pmf t.2.2.2
    else 0
  nonneg := fun t => by
    split_ifs
    · exact mul_nonneg (q.nonneg _) ((K _ _ _).nonneg _)
    · exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ x₁ x₂ : Bool,
        ∑ y : Bool, ∑ b : B,
          (if y = bmcOutput x₁ x₂ then q.pmf (x₁, x₂) * (K x₁ x₂ y).pmf b else 0) =
        q.pmf (x₁, x₂) := by
      intro x₁ x₂
      rw [Finset.sum_eq_single (bmcOutput x₁ x₂)]
      · simp only [↓reduceIte, ← Finset.mul_sum, (K x₁ x₂ (bmcOutput x₁ x₂)).sum_one, mul_one]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type]
    exact q.sum_one

/-- Pointwise residual dependence `I(X₁; X₂ | Y, B)` under input law `q` and kernel `K`. -/
noncomputable def pointwiseResidualDep {B : Type*} [Fintype B] (q : ProbDist (Bool × Bool))
    (K : Bool → Bool → Bool → ProbDist B) : ℝ :=
  condMutualInfo ((pointwiseJoint q K).map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2))))

/-- Pointwise Lagrangian cost `L_ν(K) = I(X₁; B | X₂, Y) + I(X₂; B | X₁, Y) + ν I(X₁; X₂ | Y, B)`. -/
noncomputable def pointwiseLagrangian {B : Type*} [Fintype B] (q : ProbDist (Bool × Bool))
    (K : Bool → Bool → Bool → ProbDist B) (ν : ℝ) : ℝ :=
  condMutualInfo ((pointwiseJoint q K).map (fun t => (t.1, t.2.2.2, (t.2.1, t.2.2.1)))) +
  condMutualInfo ((pointwiseJoint q K).map (fun t => (t.2.1, t.2.2.2, (t.1, t.2.2.1)))) +
  ν * pointwiseResidualDep q K

/-- Perturbed binary kernel `K_ε` for `x = α(1-β)/m`, `y = (1-α)β/m`, `s = x + y`, `ε ∈ (0, min x y)`. -/
noncomputable def perturbedBinaryKernel (x y ε : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hε0 : 0 < ε) (hεx : ε < x) (hεy : ε < y) :
    Bool → Bool → Bool → ProbDist Bool :=
  let s := x + y
  have hs2 : 0 < s - 2 * ε := by linarith
  let π₀ := (x - ε) / (s - 2 * ε)
  have hπ0_pos : 0 < π₀ := div_pos (by linarith) hs2
  have hπ0_lt1 : π₀ < 1 := by
    rw [div_lt_one hs2]; linarith
  let q10 := 1 - π₀ * (s - ε) / x
  let q01 := 1 - π₀ * ε / y
  let q00 := 1 - π₀
  have hq10_0 : 0 ≤ q10 := by
    dsimp only [q10, π₀, s]
    rw [sub_nonneg, div_le_one hx]
    have hmul : (x - ε) * (x + y - ε) ≤ x * (x + y - 2 * ε) := by nlinarith
    calc (x - ε) / (x + y - 2 * ε) * (x + y - ε)
        = ((x - ε) * (x + y - ε)) / (x + y - 2 * ε) := by ring
      _ ≤ (x * (x + y - 2 * ε)) / (x + y - 2 * ε) := div_le_div_of_nonneg_right hmul hs2.le
      _ = x := mul_div_cancel_right₀ x hs2.ne'
  have hq10_1 : q10 ≤ 1 := by
    dsimp only [q10]; linarith [div_nonneg (mul_nonneg hπ0_pos.le (show 0 ≤ s - ε by linarith)) hx.le]
  have hq01_0 : 0 ≤ q01 := by
    dsimp only [q01, π₀, s]
    rw [sub_nonneg, div_le_one hy]
    have hmul : (x - ε) * ε ≤ y * (x + y - 2 * ε) := by nlinarith
    calc (x - ε) / (x + y - 2 * ε) * ε
        = ((x - ε) * ε) / (x + y - 2 * ε) := by ring
      _ ≤ (y * (x + y - 2 * ε)) / (x + y - 2 * ε) := div_le_div_of_nonneg_right hmul hs2.le
      _ = y := mul_div_cancel_right₀ y hs2.ne'
  have hq01_1 : q01 ≤ 1 := by
    dsimp only [q01]; linarith [div_nonneg (mul_nonneg hπ0_pos.le hε0.le) hy.le]
  fun x₁ x₂ _y =>
    match x₁, x₂ with
    | true, true   => ProbDist.bernoulli 0 le_rfl zero_le_one
    | true, false  => ProbDist.bernoulli q10 hq10_0 hq10_1
    | false, true  => ProbDist.bernoulli q01 hq01_0 hq01_1
    | false, false => ProbDist.bernoulli q00 (by linarith) (by linarith)

/-- Auxiliary limit: `((1 - t) / t) * log₂(1 - t) → -1 / ln 2` as `t → 0⁺`. -/
lemma tendsto_one_sub_div_mul_log2 :
    Tendsto (fun t : ℝ => (1 - t) * log2 (1 - t) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-1 / Real.log 2)) := by
  have hd : HasDerivAt (fun t : ℝ => (1 - t) * log2 (1 - t)) (-1 / Real.log 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ => log2 (1 - t)) (-1 / Real.log 2) 0 := by
      unfold log2
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - 0)⁻¹ * -1) 0 :=
        (Real.hasDerivAt_log (by norm_num)).comp (0 : ℝ) h1
      convert hlog.div_const (Real.log 2) using 1
      ring
    have hmul := h1.mul h2
    convert hmul using 1
    simp [log2]
  have hslope := hd.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [log2, div_eq_inv_mul]

/-- Key limit: `((1 + ν) * h(ε) - (2 + ν) * s * h(ε / s)) / ε → -∞` as `ε → 0⁺` for `s > 0`. -/
lemma tendsto_delta_entropy_div_eps {s ν : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => ((1 + ν) * binaryEntropy ε - (2 + ν) * s * binaryEntropy (ε / s)) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev : (fun ε : ℝ => ((1 + ν) * binaryEntropy ε - (2 + ν) * s * binaryEntropy (ε / s)) / ε)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ => Real.log ε / Real.log 2 +
        (-(2 + ν) * log2 s - (1 + ν) * ((1 - ε) * log2 (1 - ε) / ε) +
          (2 + ν) * ((1 - ε / s) * log2 (1 - ε / s) / (ε / s))) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hs)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεs : ε < s := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hεs0 : 0 < ε / s := div_pos hε0 hs
    have hεs1 : ε / s < 1 := (div_lt_one hs).mpr hεs
    unfold binaryEntropy negPLogP
    simp only [not_le.mpr hε0, not_le.mpr (sub_pos.mpr hε1),
      not_le.mpr hεs0, not_le.mpr (sub_pos.mpr hεs1), ↓reduceIte]
    have hlogdiv : log2 (ε / s) = log2 ε - log2 s := log2_div_pos hε0 hs
    rw [hlogdiv]
    unfold log2
    field_simp [hε0.ne', hs.ne', hl2.ne']
    ring
  rw [tendsto_congr' hev]
  have hlog : Tendsto (fun ε : ℝ => Real.log ε / Real.log 2) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    Real.tendsto_log_nhdsGT_zero.atBot_div_const hl2
  have hconst_lim : Tendsto (fun ε : ℝ =>
      -(2 + ν) * log2 s - (1 + ν) * ((1 - ε) * log2 (1 - ε) / ε) +
        (2 + ν) * ((1 - ε / s) * log2 (1 - ε / s) / (ε / s)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(2 + ν) * log2 s - (1 + ν) * (-1 / Real.log 2) + (2 + ν) * (-1 / Real.log 2))) := by
    have hscale : Tendsto (fun ε : ℝ => ε / s) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun ε : ℝ => ε / s) (nhds 0) (nhds (0 / s)) :=
          (continuous_id.div_const s).continuousAt
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact div_pos hε hs
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_sub_div_mul_log2)).add
      (tendsto_const_nhds.mul (tendsto_one_sub_div_mul_log2.comp hscale))
  exact Filter.Tendsto.atBot_add hlog hconst_lim

/-- Strict positivity of residual dependence `I(X₁; X₂ | Y, B) > 0` for `perturbedBinaryKernel`. -/
lemma perturbedBinaryKernel_residualDep_pos {α β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε)
    (hεx : ε < α * (1 - β) / (1 - α * β))
    (hεy : ε < (1 - α) * β / (1 - α * β)) :
    let q := (ProbDist.bernoulli α hα0.le hα1.le).prod (ProbDist.bernoulli β hβ0.le hβ1.le)
    let m := 1 - α * β
    have hm : 0 < m := by nlinarith
    have hx : 0 < α * (1 - β) / m := div_pos (mul_pos hα0 (sub_pos.mpr hβ1)) hm
    have hy : 0 < (1 - α) * β / m := div_pos (mul_pos (sub_pos.mpr hα1) hβ0) hm
    0 < pointwiseResidualDep q (perturbedBinaryKernel _ _ ε hx hy hε0 hεx hεy) := by
  intro q m hm hx hy
  set x := α * (1 - β) / m
  set y := (1 - α) * β / m
  set s := x + y
  set K_eps := perturbedBinaryKernel x y ε hx hy hε0 hεx hεy
  have hnonneg : 0 ≤ pointwiseResidualDep q K_eps := condMutualInfo_nonneg _
  refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
  intro hzero
  set J := (pointwiseJoint q K_eps).map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
  have hiff := (condMutualInfo_eq_zero_iff J).mp hzero
  have hspec := congrArg (fun d => d.pmf (true, true, (false, false))) hiff
  have hLHS : J.pmf (true, true, (false, false)) = 0 := by
    simp [J, ProbDist.map, pointwiseJoint, bmcOutput, Fintype.sum_prod_type, Fintype.sum_bool]
  have hs2 : 0 < s - 2 * ε := by linarith
  set π₀ := (x - ε) / (s - 2 * ε)
  have hπ0 : 0 < π₀ := div_pos (by linarith) hs2
  have hxz : (J.map (fun t => (t.1, t.2.2))).pmf (true, (false, false)) = m * π₀ * (s - ε) := by
    simp only [J, ProbDist.map, pointwiseJoint, Fintype.sum_prod_type, Fintype.sum_bool,
      bmcOutput, Prod.mk.injEq, Bool.and_true, Bool.and_false,
      and_self, and_true, true_and, and_false, false_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add]
    simp only [q, ProbDist.prod, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true,
      K_eps, perturbedBinaryKernel]
    have h1 : α * (1 - β) = m * x := by dsimp only [x]; field_simp [hm.ne']
    rw [h1]
    dsimp only [π₀, s]
    field_simp [hx.ne', hs2.ne']; ring
  have hyz : (J.map (fun t => (t.2.1, t.2.2))).pmf (true, (false, false)) = m * π₀ * ε := by
    simp only [J, ProbDist.map, pointwiseJoint, Fintype.sum_prod_type, Fintype.sum_bool,
      bmcOutput, Prod.mk.injEq, Bool.and_true, Bool.and_false,
      and_self, and_true, true_and, and_false, false_and,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add]
    simp only [q, ProbDist.prod, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true,
      K_eps, perturbedBinaryKernel]
    have h1 : (1 - α) * β = m * y := by dsimp only [y]; field_simp [hm.ne']
    rw [h1]
    dsimp only [π₀, s]
    field_simp [hy.ne', hs2.ne']; ring
  have hsε : 0 < s - ε := by linarith
  have hRHS_pos : 0 < (J.map (fun t => (t.1, t.2.2))).pmf (true, (false, false)) *
      (J.map (fun t => (t.2.1, t.2.2))).pmf (true, (false, false)) := by
    rw [hxz, hyz]; positivity
  have hz_pos : 0 < (J.map (fun t => t.2.2)).pmf (false, false) := by
    have hle : (J.map (fun t => (t.2.1, t.2.2))).pmf (true, (false, false)) ≤
        (J.map (fun t => t.2.2)).pmf (false, false) := by
      simp only [ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq,
        and_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_false, add_zero, zero_add]
      linarith [J.nonneg (false, false, (false, false)), J.nonneg (true, false, (false, false))]
    have hpos : 0 < m * π₀ * ε := by positivity
    linarith
  rw [hLHS] at hspec
  simp only [condIndepDist] at hspec
  split_ifs at hspec with hc
  · linarith
  · have hdiv : 0 < (J.map (fun t => (t.1, t.2.2))).pmf (true, (false, false)) *
        (J.map (fun t => (t.2.1, t.2.2))).pmf (true, (false, false)) /
        (J.map (fun t => t.2.2)).pmf (false, false) := div_pos hRHS_pos hz_pos
    linarith

/-- Helper posterior functional `Ψ_ν(a, b, c)` for the unnormalized `(Y=0, B=b)` slice `(a, b, c)`. -/
noncomputable def sliceLagrangian (ν a b c : ℝ) : ℝ :=
  (1 + ν) * (negPLogP a + negPLogP (b + c) + negPLogP b + negPLogP (a + c)) -
  (2 + ν) * (negPLogP a + negPLogP b + negPLogP c) -
  ν * negPLogP (a + b + c)

/-- Scaling identity: for `w ≥ 0` and `a, b, c ≥ 0` with `a + b + c = 1`,
`sliceLagrangian ν (w * a) (w * b) (w * c) = w * sliceLagrangian ν a b c`. -/
lemma sliceLagrangian_mul {ν w a b c : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    sliceLagrangian ν (w * a) (w * b) (w * c) = w * sliceLagrangian ν a b c := by
  unfold sliceLagrangian
  have hbc : w * b + w * c = w * (b + c) := by ring
  have hac : w * a + w * c = w * (a + c) := by ring
  have habc : w * a + w * b + w * c = w * (a + b + c) := by ring
  rw [hbc, hac, habc, hsum, mul_one]
  rw [negPLogP_mul_nonneg hw ha, negPLogP_mul_nonneg hw hb, negPLogP_mul_nonneg hw hc,
    negPLogP_mul_nonneg hw (add_nonneg hb hc), negPLogP_mul_nonneg hw (add_nonneg ha hc)]
  have h1 : negPLogP (1 : ℝ) = 0 := by simp [negPLogP, log2]
  rw [h1]
  linear_combination ν * negPLogP w * hsum

/-- For any two binary kernels `K₁, K₂` that both map `(true, true, true) ↦ bernoulli 0`,
the difference `L_ν(K₁) - L_ν(K₂)` equals the difference of their `sliceLagrangian` sums. -/
lemma pointwiseLagrangian_sub_eq (q : ProbDist (Bool × Bool)) (ν : ℝ)
    (K₁ K₂ : Bool → Bool → Bool → ProbDist Bool)
    (h1 : K₁ true true true = ProbDist.bernoulli 0 le_rfl zero_le_one)
    (h2 : K₂ true true true = ProbDist.bernoulli 0 le_rfl zero_le_one) :
    pointwiseLagrangian q K₁ ν - pointwiseLagrangian q K₂ ν =
      (sliceLagrangian ν
          (q.pmf (true, false) * (K₁ true false false).pmf false)
          (q.pmf (false, true) * (K₁ false true false).pmf false)
          (q.pmf (false, false) * (K₁ false false false).pmf false) +
       sliceLagrangian ν
          (q.pmf (true, false) * (K₁ true false false).pmf true)
          (q.pmf (false, true) * (K₁ false true false).pmf true)
          (q.pmf (false, false) * (K₁ false false false).pmf true)) -
      (sliceLagrangian ν
          (q.pmf (true, false) * (K₂ true false false).pmf false)
          (q.pmf (false, true) * (K₂ false true false).pmf false)
          (q.pmf (false, false) * (K₂ false false false).pmf false) +
       sliceLagrangian ν
          (q.pmf (true, false) * (K₂ true false false).pmf true)
          (q.pmf (false, true) * (K₂ false true false).pmf true)
          (q.pmf (false, false) * (K₂ false false false).pmf true)) := by
  -- Use `p_true + p_false = 1` for each `K_i x₁ x₂ false`
  have hk_sum : ∀ (K : Bool → Bool → Bool → ProbDist Bool) (x₁ x₂ : Bool),
      q.pmf (x₁, x₂) * (K x₁ x₂ false).pmf true + q.pmf (x₁, x₂) * (K x₁ x₂ false).pmf false =
        q.pmf (x₁, x₂) := by
    intro K x₁ x₂
    have hs := (K x₁ x₂ false).sum_one
    simp only [Fintype.sum_bool] at hs
    calc _ = q.pmf (x₁, x₂) * ((K x₁ x₂ false).pmf true + (K x₁ x₂ false).pmf false) := by ring
      _ = q.pmf (x₁, x₂) := by rw [hs, mul_one]
  unfold pointwiseLagrangian pointwiseResidualDep condMutualInfo shannonEntropy sliceLagrangian
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.map, pointwiseJoint,
    bmcOutput, Prod.mk.injEq, Bool.and_true, Bool.and_false,
    and_self, and_true, true_and, and_false, false_and,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    h1, h2, ProbDist.bernoulli, sub_zero, sub_self,
    add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, negPLogP_zero]
  simp only [hk_sum]
  -- Reorder additions inside the 4 `negPLogP` sums of `sliceLagrangian`
  have hc1 : ∀ a b c : ℝ, a + (b + c) = a + b + c := fun _ _ _ => (add_assoc _ _ _).symm
  have hc2 : ∀ a b c : ℝ, b + (a + c) = a + b + c := fun _ _ _ => by ring
  have hc3 : ∀ a b : ℝ, a + b = b + a := add_comm
  simp only [hc1]
  ring

/-- Exact Lagrangian difference between `perturbedBinaryKernel` and `K_HW`:
`L_ν(K_ε) - L_ν(K_HW) = m * Δ(ε)`. -/
lemma perturbedBinaryKernel_lagrangian_diff {α β ν ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε)
    (hεx : ε < α * (1 - β) / (1 - α * β))
    (hεy : ε < (1 - α) * β / (1 - α * β)) :
    let q := (ProbDist.bernoulli α hα0.le hα1.le).prod (ProbDist.bernoulli β hβ0.le hβ1.le)
    let m := 1 - α * β
    have hm : 0 < m := by nlinarith
    have hx : 0 < α * (1 - β) / m := div_pos (mul_pos hα0 (sub_pos.mpr hβ1)) hm
    have hy : 0 < (1 - α) * β / m := div_pos (mul_pos (sub_pos.mpr hα1) hβ0) hm
    let s := α * (1 - β) / m + (1 - α) * β / m
    pointwiseLagrangian q (perturbedBinaryKernel _ _ ε hx hy hε0 hεx hεy) ν -
      pointwiseLagrangian q (hwParallelChannel.kernel q) ν =
      m * ((1 + ν) * (binaryEntropy (s - ε) - binaryEntropy s) +
           (1 + ν) * binaryEntropy ε - (2 + ν) * s * binaryEntropy (ε / s)) := by
  intro q m hm hx hy s
  set x := α * (1 - β) / m
  set y := (1 - α) * β / m
  set z := (1 - α) * (1 - β) / m
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hz : 0 < z := div_pos (mul_pos h1α h1β) hm
  have hs0 : 0 < s := add_pos hx hy
  have hs_eq : x + y = s := rfl
  have hxyz : x + y + z = 1 := by
    dsimp only [x, y, z, m]; rw [← add_div, ← add_div, div_eq_iff hm.ne']; ring
  have hs2 : 0 < s - 2 * ε := by linarith
  set π₀ := (x - ε) / (s - 2 * ε)
  set π₁ := (y - ε) / (s - 2 * ε)
  have hπ0 : 0 < π₀ := div_pos (by linarith) hs2
  have hπ1 : 0 < π₁ := div_pos (by linarith) hs2
  have hπsum : π₀ + π₁ = 1 := by
    dsimp only [π₀, π₁]; rw [← add_div, div_eq_iff hs2.ne']; linarith
  have hqfst : q.fst.pmf true = α := by rw [probDist_prod_fst]; simp [ProbDist.bernoulli]
  have hqsnd : q.snd.pmf true = β := by rw [probDist_prod_snd]; simp [ProbDist.bernoulli]
  have hpHW : hwCrossover α β = x / s := by
    unfold hwCrossover; dsimp only [s, x, y]
    have hden : (1 - α) * β + α * (1 - β) ≠ 0 := by positivity
    field_simp [hm.ne', hden]; ring
  set K_eps := perturbedBinaryKernel x y ε hx hy hε0 hεx hεy
  set K_HW : Bool → Bool → Bool → ProbDist Bool := hwParallelChannel.kernel q
  change pointwiseLagrangian q K_eps ν - pointwiseLagrangian q K_HW ν = _
  rw [pointwiseLagrangian_sub_eq q ν K_eps K_HW rfl (by
    simp [K_HW, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hwKernelFor])]
  have hq10 : q.pmf (true, false) = m * x := by
    simp only [q, ProbDist.prod, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true]
    dsimp only [x]; field_simp [hm.ne']
  have hq01 : q.pmf (false, true) = m * y := by
    simp only [q, ProbDist.prod, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true]
    dsimp only [y]; field_simp [hm.ne']
  have hq00 : q.pmf (false, false) = m * z := by
    simp only [q, ProbDist.prod, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true]
    dsimp only [z]; field_simp [hm.ne']
  -- Evaluate the 12 slice entries cleanly
  have e1 : q.pmf (true, false) * (K_eps true false false).pmf false = (m * π₀) * (s - ε) := by
    rw [hq10]; simp only [K_eps, perturbedBinaryKernel, ProbDist.bernoulli, Bool.false_eq_true,
      ↓reduceIte, sub_sub_cancel, hs_eq]
    rw [mul_assoc, mul_div_cancel₀ _ hx.ne', ← mul_assoc]
  have e2 : q.pmf (false, true) * (K_eps false true false).pmf false = (m * π₀) * ε := by
    rw [hq01]; simp only [K_eps, perturbedBinaryKernel, ProbDist.bernoulli, Bool.false_eq_true,
      ↓reduceIte, sub_sub_cancel, hs_eq]
    rw [mul_assoc, mul_div_cancel₀ _ hy.ne', ← mul_assoc]
  have e3 : q.pmf (false, false) * (K_eps false false false).pmf false = (m * π₀) * z := by
    rw [hq00]; simp only [K_eps, perturbedBinaryKernel, ProbDist.bernoulli, Bool.false_eq_true,
      ↓reduceIte, sub_sub_cancel, hs_eq]; dsimp only [π₀]; ring
  have e4 : q.pmf (true, false) * (K_eps true false false).pmf true = (m * π₁) * ε := by
    rw [hq10]; simp only [K_eps, perturbedBinaryKernel, ProbDist.bernoulli, ↓reduceIte, hs_eq]
    have hkey : x - π₀ * (s - ε) = π₁ * ε := by
      dsimp only [π₀, π₁]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_eq_iff_eq_add, ← add_div, eq_div_iff hs2.ne',
        ← hs_eq]; ring
    change m * x * (1 - π₀ * (s - ε) / x) = (m * π₁) * ε
    calc m * x * (1 - π₀ * (s - ε) / x)
        = m * x - m * (x * (π₀ * (s - ε) / x)) := by ring
      _ = m * (x - π₀ * (s - ε)) := by rw [mul_div_cancel₀ _ hx.ne']; ring
      _ = (m * π₁) * ε := by rw [hkey]; ring
  have e5 : q.pmf (false, true) * (K_eps false true false).pmf true = (m * π₁) * (s - ε) := by
    rw [hq01]; simp only [K_eps, perturbedBinaryKernel, ProbDist.bernoulli, ↓reduceIte, hs_eq]
    have hkey : y - π₀ * ε = π₁ * (s - ε) := by
      dsimp only [π₀, π₁]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_eq_iff_eq_add, ← add_div, eq_div_iff hs2.ne',
        ← hs_eq]; ring
    change m * y * (1 - π₀ * ε / y) = (m * π₁) * (s - ε)
    calc m * y * (1 - π₀ * ε / y)
        = m * y - m * (y * (π₀ * ε / y)) := by ring
      _ = m * (y - π₀ * ε) := by rw [mul_div_cancel₀ _ hy.ne']; ring
      _ = (m * π₁) * (s - ε) := by rw [hkey]; ring
  have e6 : q.pmf (false, false) * (K_eps false false false).pmf true = (m * π₁) * z := by
    rw [hq00]; simp only [K_eps, perturbedBinaryKernel, ProbDist.bernoulli, ↓reduceIte, hs_eq]
    change m * z * (1 - π₀) = (m * π₁) * z
    rw [show 1 - π₀ = π₁ by linarith]; ring
  have e7 : q.pmf (true, false) * (K_HW true false false).pmf false = (m * (x / s)) * s := by
    rw [hq10]; simp only [K_HW, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hqfst, hqsnd,
      hwKernelFor, ProbDist.bernoulli, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
    field_simp [hs0.ne']
  have e8 : q.pmf (false, true) * (K_HW false true false).pmf false = (m * (x / s)) * 0 := by
    simp [K_HW, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hwKernelFor, ProbDist.bernoulli]
  have e9 : q.pmf (false, false) * (K_HW false false false).pmf false = (m * (x / s)) * z := by
    rw [hq00]; simp only [K_HW, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hqfst, hqsnd,
      hwKernelFor, ProbDist.bernoulli, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel, hpHW]; ring
  have e10 : q.pmf (true, false) * (K_HW true false false).pmf true = (m * (y / s)) * 0 := by
    simp [K_HW, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hwKernelFor, ProbDist.bernoulli]
  have e11 : q.pmf (false, true) * (K_HW false true false).pmf true = (m * (y / s)) * s := by
    rw [hq01]; simp only [K_HW, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hqfst, hqsnd,
      hwKernelFor, ProbDist.bernoulli, ↓reduceIte, mul_one]
    field_simp [hs0.ne']
  have e12 : q.pmf (false, false) * (K_HW false false false).pmf true = (m * (y / s)) * z := by
    rw [hq00]; simp only [K_HW, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hqfst, hqsnd,
      hwKernelFor, ProbDist.bernoulli, ↓reduceIte, hpHW]
    have h1x : 1 - x / s = y / s := by
      rw [sub_eq_iff_eq_add, ← add_div, add_comm, hs_eq, div_self hs0.ne']
    rw [h1x]; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  have h1s_eps : 0 ≤ s - ε := by linarith
  rw [sliceLagrangian_mul (mul_nonneg hm.le hπ0.le) h1s_eps hε0.le hz.le (by linarith),
    sliceLagrangian_mul (mul_nonneg hm.le hπ1.le) hε0.le h1s_eps hz.le (by linarith),
    sliceLagrangian_mul (mul_nonneg hm.le (div_nonneg hx.le hs0.le)) hs0.le le_rfl hz.le (by linarith),
    sliceLagrangian_mul (mul_nonneg hm.le (div_nonneg hy.le hs0.le)) le_rfl hs0.le hz.le (by linarith)]
  have hsymm : ∀ a b c : ℝ, sliceLagrangian ν a b c = sliceLagrangian ν b a c := by
    intro a b c; unfold sliceLagrangian; rw [show b + a + c = a + b + c by ring]; ring
  rw [hsymm ε (s - ε) z, hsymm 0 s z]
  have hxy_s : x / s + y / s = 1 := by rw [← add_div, hs_eq, div_self hs0.ne']
  have hcomb : (m * π₀ * sliceLagrangian ν (s - ε) ε z + m * π₁ * sliceLagrangian ν (s - ε) ε z) -
      (m * (x / s) * sliceLagrangian ν s 0 z + m * (y / s) * sliceLagrangian ν s 0 z) =
      m * (sliceLagrangian ν (s - ε) ε z - sliceLagrangian ν s 0 z) := by
    have h1 : m * π₀ + m * π₁ = m := by linear_combination m * hπsum
    have h2 : m * (x / s) + m * (y / s) = m := by linear_combination m * hxy_s
    linear_combination h1 * sliceLagrangian ν (s - ε) ε z - h2 * sliceLagrangian ν s 0 z
  rw [hcomb]
  congr 1
  unfold sliceLagrangian binaryEntropy
  have hgroup : negPLogP (s - ε) + negPLogP ε = negPLogP s + s * binaryEntropy (ε / s) := by
    have h := negPLogP_add_negPLogP_eq_mul_binaryEntropy hε0.le h1s_eps
    rw [show ε + (s - ε) = s by ring] at h; linarith
  unfold binaryEntropy at hgroup
  have hz1 : ε + z = 1 - (s - ε) := by linarith
  have hz2 : s - ε + z = 1 - ε := by linarith
  have hz3 : 0 + z = 1 - s := by linarith
  have hz4 : s + z = 1 := by linarith
  have hz5 : s - ε + ε + z = 1 := by linarith
  have hz6 : s + 0 + z = 1 := by linarith
  rw [hz1, hz2, hz3, hz4, hz5, hz6, negPLogP_zero]
  have h1 : negPLogP (1 : ℝ) = 0 := by simp [negPLogP, log2]
  rw [h1]
  linear_combination -(2 + ν) * hgroup

/-- **Proposition 2 (`prop:finite_price`)**: Pointwise suboptimality of `F_HW` at every strictly
positive product input law `Bern(α) × Bern(β)` (`α, β ∈ (0, 1)`) and every finite price `ν ≥ 0`. -/
theorem hw_kernel_finite_price_suboptimal {α β ν : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hν : 0 ≤ ν) :
    let q := (ProbDist.bernoulli α hα0.le hα1.le).prod (ProbDist.bernoulli β hβ0.le hβ1.le)
    let K_HW := hwParallelChannel.kernel q
    ∃ K_eps : Bool → Bool → Bool → ProbDist Bool,
      0 < pointwiseResidualDep q K_eps ∧
      pointwiseLagrangian q K_eps ν < pointwiseLagrangian q K_HW ν := by
  intro q K_HW
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hm : 0 < 1 - α * β := by nlinarith
  set m := 1 - α * β
  set x := α * (1 - β) / m
  set y := (1 - α) * β / m
  set z := (1 - α) * (1 - β) / m
  set s := x + y
  have hx : 0 < x := div_pos (mul_pos hα0 h1β) hm
  have hy : 0 < y := div_pos (mul_pos h1α hβ0) hm
  have hz : 0 < z := div_pos (mul_pos h1α h1β) hm
  have hs0 : 0 < s := add_pos hx hy
  have hxyz : x + y + z = 1 := by
    dsimp only [x, y, z, m]; rw [← add_div, ← add_div, div_eq_iff hm.ne']; ring
  have hs1 : s < 1 := by linarith
  let Δ : ℝ → ℝ := fun ε =>
    (1 + ν) * (binaryEntropy (s - ε) - binaryEntropy s) +
    (1 + ν) * binaryEntropy ε - (2 + ν) * s * binaryEntropy (ε / s)
  have hΔ_lim : Tendsto (fun ε : ℝ => Δ ε / ε) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have hsplit : (fun ε : ℝ => Δ ε / ε) =
        fun ε => (1 + ν) * ((binaryEntropy (s - ε) - binaryEntropy s) / ε) +
          ((1 + ν) * binaryEntropy ε - (2 + ν) * s * binaryEntropy (ε / s)) / ε := by
      funext ε; dsimp only [Δ]; ring
    rw [hsplit]
    have hderiv : Tendsto (fun ε : ℝ => (1 + ν) * ((binaryEntropy (s - ε) - binaryEntropy s) / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + ν) * (-binaryEntropyDeriv s))) := by
      have hd : HasDerivAt (fun ε : ℝ => binaryEntropy (s - ε)) (-binaryEntropyDeriv s) 0 := by
        have hlin : HasDerivAt (fun ε : ℝ => s - ε) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub s
        have hc := HasDerivAt.comp (0 : ℝ) (by simpa using hasDerivAt_binaryEntropy hs0 hs1) hlin
        simpa [Function.comp_def] using hc
      have hslope := hd.tendsto_slope_zero_right
      have hslope' : Tendsto (fun ε : ℝ => (binaryEntropy (s - ε) - binaryEntropy s) / ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-binaryEntropyDeriv s)) := by
        refine hslope.congr fun ε => ?_
        simp [div_eq_inv_mul]
      exact tendsto_const_nhds.mul hslope'
    exact Filter.Tendsto.add_atBot hderiv (tendsto_delta_entropy_div_eps hs0)
  have hev_neg : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), Δ ε / ε < 0 :=
    hΔ_lim.eventually (Iio_mem_atBot 0)
  have hpair := hev_neg.and (Ioo_mem_nhdsGT (lt_min hx hy))
  obtain ⟨ε, hΔε_div, hε0, hεmin⟩ := hpair.exists
  have hεx : ε < x := lt_of_lt_of_le hεmin (min_le_left _ _)
  have hεy : ε < y := lt_of_lt_of_le hεmin (min_le_right _ _)
  have hΔε : Δ ε < 0 := by
    have := mul_neg_of_neg_of_pos hΔε_div hε0
    rwa [div_mul_cancel₀ _ hε0.ne'] at this
  refine ⟨perturbedBinaryKernel x y ε hx hy hε0 hεx hεy,
    perturbedBinaryKernel_residualDep_pos hα0 hα1 hβ0 hβ1 hε0 hεx hεy, ?_⟩
  have hdiff := perturbedBinaryKernel_lagrangian_diff (ν := ν) hα0 hα1 hβ0 hβ1 hε0 hεx hεy
  have hneg : m * Δ ε < 0 := mul_neg_of_pos_of_neg hm hΔε
  linarith

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
