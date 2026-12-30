import InfoTheory.PaperProofs.WatermarkPackingSupport.Theorem1

/-!
# Corollary 1: Operational Capacity Threshold for Prescribed Keys

Proves Corollary 1 (`cor:rate`) of *Exact-Cover Watermarking With a Prescribed Key Law*:
For any sequence of prescribed-key models `(M_n)` with `ln H_n = O(n)`, the supremum of
achievable rates `liminf_n n⁻¹ log₂ J_n` at vanishing worst-case error equals
`sup {R ≥ 0 : V_n(2^{nR}) → 1}`, and the same threshold holds under vanishing maximum
per-message total variation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace InfoTheory.PaperProofs.WatermarkPacking

namespace WatermarkModel

/-- Upper bound `V(B) ≤ |T| / B` for any `B > 0`. -/
lemma V_le_cardT_div (M : WatermarkModel) {B : ℝ} (hB : 0 < B) :
    M.V B ≤ (Fintype.card M.T : ℝ) / B := by
  have hne : (Set.range (fun π : M.Packing B => π.obj)).Nonempty :=
    ⟨(M.trivialPacking hB).obj, M.trivialPacking hB, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨π, rfl⟩
  obtain ⟨W, hW⟩ := M.𝒲_nonempty
  refine le_trans (π.obj_le_channelObj hW) ?_
  have hk_le : ∀ k : M.K,
      M.p k * ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S ≤
        M.p k * ((Fintype.card M.T : ℝ) / B) := by
    intro k
    refine mul_le_mul_of_nonneg_left ?_ (M.p_nonneg k)
    calc ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S
        = ∑ S : Finset M.T, ∑ y : M.Y, ∑ t : M.T,
            if t ∈ S then π.x k S y * W.prob y t else 0 := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => ?_
          unfold Channel.probSet
          rw [Finset.mul_sum, ← Finset.sum_filter]
          simp
      _ ≤ ∑ S : Finset M.T, ∑ y : M.Y, ∑ t : M.T,
            if t ∈ S then π.x k S y else 0 := by
          refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · exact mul_le_of_le_one_right (π.x_nonneg k S y)
              (by rw [← W.sum_one y]; exact Finset.single_le_sum (fun t' _ => W.nonneg y t') (Finset.mem_univ t))
          · exact le_rfl
      _ = ∑ t : M.T, ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), π.a k S := by
          trans ∑ S : Finset M.T, ∑ t : M.T, ∑ y : M.Y, if t ∈ S then π.x k S y else 0
          · refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs
          · exact π.x_sum_y k S
          · simp
      _ ≤ ∑ _t : M.T, B⁻¹ := Finset.sum_le_sum fun t _ => π.a_budget k t
      _ = (Fintype.card M.T : ℝ) / B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  calc π.channelObj W
      ≤ ∑' k : M.K, M.p k * ((Fintype.card M.T : ℝ) / B) :=
        (π.summable_channelObj W).tsum_le_tsum hk_le (M.p_summable.mul_right _)
    _ = (∑' k : M.K, M.p k) * ((Fintype.card M.T : ℝ) / B) := tsum_mul_right
    _ = (Fintype.card M.T : ℝ) / B := by rw [M.p_sum.tsum_eq, one_mul]

lemma V_le_alphabetH_div (M : WatermarkModel) {B : ℝ} (hB : 0 < B) :
    M.V B ≤ (M.alphabetH : ℝ) / B := by
  refine le_trans (M.V_le_cardT_div hB) ?_
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hB)
  unfold alphabetH
  have hY : (1 : ℝ) ≤ (Fintype.card M.Y : ℝ) := Nat.one_le_cast.mpr M.cardY_pos
  push_cast
  nlinarith

/-- One-message exact-cover code with zero error. -/
noncomputable def oneMessageCode (M : WatermarkModel) : M.Code 1 where
  Q _ _ y := M.P y
  Q_nonneg _ _ y := M.P_nonneg y
  Q_sum _ _ := M.P_sum
  dec _ _ _ := 1
  dec_nonneg _ _ _ := zero_le_one
  dec_sum _ _ := le_of_eq (by simp)

lemma oneMessageCode_isExact (M : WatermarkModel) : M.oneMessageCode.IsExact := by
  intro m y
  unfold Code.marginal oneMessageCode
  simp only [tsum_mul_right, M.p_sum.tsum_eq, one_mul]

lemma oneMessageCode_zeroError (M : WatermarkModel) : M.oneMessageCode.HasErrorAtMost 0 := by
  intro m W _
  unfold Code.success oneMessageCode
  simp only [mul_one, W.sum_one, M.P_sum, tsum_mul_right, M.p_sum.tsum_eq, sub_zero, le_refl]

end WatermarkModel

/-- At most exponential alphabet growth: `ln H_n = O(n)`. -/
def HasExpAlphabetGrowth (M : ℕ → WatermarkModel) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in Filter.atTop, Real.log ((M n).alphabetH : ℝ) ≤ C * (n : ℝ)

/-- Rate `R ≥ 0` is achievable with exact cover and vanishing worst-case error. -/
def IsExactAchievableRate (M : ℕ → WatermarkModel) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (J : ℕ → ℕ) (_ : ∀ n, 0 < J n) (C : ∀ n, (M n).Code (J n)) (e : ℕ → ℝ),
    (∀ n, (C n).IsExact) ∧
    (∀ n, (C n).HasErrorAtMost (e n)) ∧
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ R' < R, ∀ᶠ (n : ℕ) in Filter.atTop, R' ≤ (n : ℝ)⁻¹ * Real.logb 2 (J n : ℝ)

/-- Rate `R ≥ 0` is achievable with vanishing maximum per-message total variation and
vanishing worst-case error, even allowing encoder mass outside `supp(P_n)` on an arbitrary
extended finite alphabet `Yext_n ⊇ Y_n`. -/
def IsTVAchievableRate (M : ℕ → WatermarkModel) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (J : ℕ → ℕ) (_ : ∀ n, 0 < J n)
    (Yext : ℕ → Type) (hF : ∀ n, Fintype (Yext n)) (hD : ∀ n, DecidableEq (Yext n))
    (ι : ∀ n, (M n).Y ↪ Yext n)
    (C : ∀ n, @(M n).ExtCode (Yext n) (hF n) (hD n) (J n)) (e δ : ℕ → ℝ),
    (∀ n, @WatermarkModel.ExtCode.HasTVAtMost (M n) (Yext n) (hF n) (hD n) (J n) (C n) (ι n) (δ n)) ∧
    Filter.Tendsto δ Filter.atTop (nhds 0) ∧
    (∀ n, @WatermarkModel.ExtCode.HasErrorAtMost (M n) (Yext n) (hF n) (hD n) (J n) (C n) (ι n) (e n)) ∧
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ R' < R, ∀ᶠ (n : ℕ) in Filter.atTop, R' ≤ (n : ℝ)⁻¹ * Real.logb 2 (J n : ℝ)

/-- Set of rates where `V_n(2^{nR}) → 1`. -/
def PackingRateSet (M : ℕ → WatermarkModel) : Set ℝ :=
  {R : ℝ | 0 ≤ R ∧ Filter.Tendsto (fun n : ℕ => (M n).V ((2 : ℝ) ^ ((n : ℝ) * R)))
    Filter.atTop (nhds 1)}

/-- Exact-cover operational capacity `sup {R | IsExactAchievableRate M R}`. -/
noncomputable def exactCapacity (M : ℕ → WatermarkModel) : ℝ :=
  sSup {R : ℝ | IsExactAchievableRate M R}

/-- Vanishing-TV operational capacity `sup {R | IsTVAchievableRate M R}`. -/
noncomputable def tvCapacity (M : ℕ → WatermarkModel) : ℝ :=
  sSup {R : ℝ | IsTVAchievableRate M R}

/-- Fractional packing threshold `sup {R ≥ 0 : V_n(2^{nR}) → 1}`. -/
noncomputable def packingThreshold (M : ℕ → WatermarkModel) : ℝ :=
  sSup (PackingRateSet M)

/-- Rate 0 is always achievable via the one-message code. -/
lemma zero_isExactAchievableRate (M : ℕ → WatermarkModel) : IsExactAchievableRate M 0 := by
  refine ⟨le_rfl, fun _ => 1, fun _ => Nat.one_pos, fun n => (M n).oneMessageCode, fun _ => 0,
    fun n => (M n).oneMessageCode_isExact, fun n => (M n).oneMessageCode_zeroError,
    tendsto_const_nhds, fun R' hR' => Filter.Eventually.of_forall fun n => ?_⟩
  simp only [Nat.cast_one, Real.logb_one, mul_zero]
  exact le_of_lt hR'

/-- Rate 0 is always in `PackingRateSet M` (since `V_n(1) = 1` via the one-message code). -/
lemma zero_mem_packingRateSet (M : ℕ → WatermarkModel) : (0 : ℝ) ∈ PackingRateSet M := by
  refine ⟨le_rfl, ?_⟩
  have h1 : ∀ n : ℕ, (M n).V ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))) = 1 := fun n => by
    simp only [mul_zero, Real.rpow_zero]
    refine le_antisymm ((M n).V_le_one zero_lt_one) ?_
    have := (M n).theorem1_converse Nat.one_pos (M n).oneMessageCode
      (M n).oneMessageCode_isExact (M n).oneMessageCode_zeroError
    simpa using this
  simp_rw [h1]
  exact tendsto_const_nhds

/-- Exact-cover and vanishing-TV achievability (even allowing encoder mass outside
`supp(P_n)`) coincide at every rate `R` via maximal coupling (Lemma 3). -/
theorem isExactAchievableRate_iff_isTVAchievableRate (M : ℕ → WatermarkModel) (R : ℝ) :
    IsExactAchievableRate M R ↔ IsTVAchievableRate M R := by
  constructor
  · rintro ⟨hR0, J, hJ, C, e, hEx, hErr, hTend, hRate⟩
    refine ⟨hR0, J, hJ, fun n => (M n).Y, fun n => inferInstance, fun n => inferInstance,
      fun n => Function.Embedding.refl (M n).Y, fun n => (C n).toExtCode, e, fun _ => 0,
      ?_, tendsto_const_nhds, ?_, hTend, hRate⟩
    · intro n m
      unfold WatermarkModel.ExtCode.tvDistTo
      have hmarg : ∀ y : (M n).Y,
          (C n).toExtCode.marginal m y = extendPMF (Function.Embedding.refl (M n).Y) (M n).P y := by
        intro y
        have h := extendPMF_apply (Function.Embedding.refl (M n).Y) (M n).P y
        simp only [Function.Embedding.refl_apply] at h
        rw [h]
        exact hEx n m y
      simp [hmarg]
    · intro n m Wext hWext
      exact hErr n m Wext hWext
  · rintro ⟨hR0, J, hJ, Yext, hF, hD, ι, C, e, δ, hTV, hδTend, hErr, heTend, hRate⟩
    refine ⟨hR0, J, hJ,
      fun n => @WatermarkModel.ExtCode.repairExt (M n) (Yext n) (hF n) (hD n) (J n) (C n) (ι n),
      fun n => e n + δ n,
      fun n => @WatermarkModel.ExtCode.repairExt_isExact (M n) (Yext n) (hF n) (hD n) (J n) (C n) (ι n),
      fun n => @WatermarkModel.ExtCode.repairExt_hasErrorAtMost (M n) (Yext n) (hF n) (hD n) (J n) (C n) (ι n)
        (e n) (δ n) (hErr n) (hTV n),
      by simpa using heTend.add hδTend, hRate⟩

lemma exactCapacity_eq_tvCapacity (M : ℕ → WatermarkModel) :
    exactCapacity M = tvCapacity M := by
  unfold exactCapacity tvCapacity
  congr 1; ext R
  exact isExactAchievableRate_iff_isTVAchievableRate M R

/-- Under `ln H_n = O(n)`, `PackingRateSet M` is bounded above. -/
lemma packingRateSet_bddAbove {M : ℕ → WatermarkModel} (hGrowth : HasExpAlphabetGrowth M) :
    BddAbove (PackingRateSet M) := by
  rcases hGrowth with ⟨C, hC⟩
  let C' := max C 0
  refine ⟨C' / Real.log 2, fun R hR => ?_⟩
  by_contra hgt
  push Not at hgt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < R * Real.log 2 - C' := by
    have := (div_lt_iff₀ hlog2).mp hgt
    linarith
  -- Show V_n(2^{nR}) ≤ exp(-(R log 2 - C') n) → 0, contradicting V_n(2^{nR}) → 1
  have hbound : ∀ᶠ n in Filter.atTop,
      (M n).V ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ Real.exp (-(R * Real.log 2 - C') * (n : ℝ)) := by
    filter_upwards [hC] with n hn
    have hBpos : 0 < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
    refine le_trans ((M n).V_le_alphabetH_div hBpos) ?_
    have hHle : ((M n).alphabetH : ℝ) ≤ Real.exp (C' * (n : ℝ)) := by
      have hHpos : (0 : ℝ) < ((M n).alphabetH : ℝ) := Nat.cast_pos.mpr (M n).alphabetH_pos
      rw [← Real.exp_log hHpos]
      refine Real.exp_le_exp.mpr (le_trans hn ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n)
    have h2eq : (2 : ℝ) ^ ((n : ℝ) * R) = Real.exp ((n : ℝ) * R * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [h2eq]
    calc ((M n).alphabetH : ℝ) / Real.exp ((n : ℝ) * R * Real.log 2)
        ≤ Real.exp (C' * (n : ℝ)) / Real.exp ((n : ℝ) * R * Real.log 2) :=
          div_le_div_of_nonneg_right hHle (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(R * Real.log 2 - C') * (n : ℝ)) := by
          rw [← Real.exp_sub]; congr 1; ring
  have htend0 : Filter.Tendsto (fun n : ℕ => Real.exp (-(R * Real.log 2 - C') * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n : ℕ => -(R * Real.log 2 - C') * (n : ℝ))
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap) tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hmul
  have hlim_le : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hR.2 htend0 hbound
  linarith

/-- Converse direction: every strictly smaller rate below an achievable rate lies in
`PackingRateSet M`. -/
lemma mem_packingRateSet_of_lt_achievable {M : ℕ → WatermarkModel} {R R' : ℝ}
    (hAch : IsExactAchievableRate M R) (hR'0 : 0 ≤ R') (hR'lt : R' < R) :
    R' ∈ PackingRateSet M := by
  rcases hAch with ⟨_, J, hJ, C, e, hEx, hErr, heTend, hRate⟩
  refine ⟨hR'0, ?_⟩
  have hge : ∀ᶠ n in Filter.atTop, 1 - e n ≤ (M n).V ((2 : ℝ) ^ ((n : ℝ) * R')) := by
    filter_upwards [hRate R' hR'lt, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h2le : (2 : ℝ) ^ ((n : ℝ) * R') ≤ (J n : ℝ) := by
      have hlog : (n : ℝ) * R' ≤ Real.logb 2 (J n : ℝ) := by
        rwa [← le_div_iff₀' hn_pos, div_eq_inv_mul]
      have hJpos : (0 : ℝ) < (J n : ℝ) := Nat.cast_pos.mpr (hJ n)
      calc (2 : ℝ) ^ ((n : ℝ) * R')
          ≤ (2 : ℝ) ^ (Real.logb 2 (J n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
        _ = (J n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hJpos
    have hBpos : 0 < (2 : ℝ) ^ ((n : ℝ) * R') := Real.rpow_pos_of_pos (by norm_num) _
    exact le_trans ((M n).theorem1_converse (hJ n) (C n) (hEx n) (hErr n))
      ((M n).V_antitone hBpos h2le)
  have hle : ∀ᶠ n in Filter.atTop, (M n).V ((2 : ℝ) ^ ((n : ℝ) * R')) ≤ 1 :=
    Filter.Eventually.of_forall fun n => (M n).V_le_one (Real.rpow_pos_of_pos (by norm_num) _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub heTend)
    tendsto_const_nhds hge hle

/-- Achievability direction under `ln H_n = O(n)`: every rate strictly below a member of
`PackingRateSet M` is exact-achievable. -/
lemma isExactAchievableRate_of_lt_packing {M : ℕ → WatermarkModel}
    (hGrowth : HasExpAlphabetGrowth M) {R R₀ : ℝ}
    (hR₀ : R₀ ∈ PackingRateSet M) (hR0 : 0 ≤ R) (hRlt : R < R₀) :
    IsExactAchievableRate M R := by
  rcases hGrowth with ⟨C, hC⟩
  let C' := max C 0
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 5)
  have hη0 : ∀ n, 0 < η n := fun n => by dsimp [η]; positivity
  have hη1 : ∀ n, η n < 1 / 4 := fun n => by
    dsimp [η]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let J : ℕ → ℕ := fun n => max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hJ : ∀ n, 0 < J n := fun n => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  let B : ℕ → ℝ := fun n => (2 : ℝ) ^ ((n : ℝ) * R₀)
  -- Show J_n * D_n ≤ η_n * B_n eventually
  have hcond_ev : ∀ᶠ n in Filter.atTop,
      (J n : ℝ) * ((M n).roundingD (J n) (η n) : ℝ) ≤ η n * B n := by
    have hgap : 0 < (R₀ - R) * Real.log 2 := mul_pos (sub_pos.mpr hRlt) (Real.log_pos (by norm_num))
    -- Polynomial upper bound on D_n / η_n vs exponential growth of B_n / J_n
    -- For n ≥ 1, J n ≤ 2^{nR} (since 1 ≤ 2^{nR}), so B_n / J_n ≥ 2^{n(R₀ - R)}.
    -- Meanwhile D_n / η_n ≤ (n+5) * (100 * (n+5)^2 * (ln 8 + n R ln 2 + C' n) + 1) ≤ A * (n+5)^4.
    let A : ℝ := 100 * (Real.log 8 + R * Real.log 2 + C' + 1) + 1
    have hApos : 0 < A := by
      have : 0 < Real.log 8 := Real.log_pos (by norm_num)
      have : 0 ≤ R * Real.log 2 := mul_nonneg hR0 (le_of_lt (Real.log_pos (by norm_num)))
      have : 0 ≤ C' := le_max_right C 0
      dsimp [A]; linarith
    -- A * (n+5)^4 * exp(-hgap * n) → 0
    have hpoly_exp : Filter.Tendsto
        (fun n : ℕ => A * ((n : ℝ) + 5) ^ 4 * Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun x : ℝ => x ^ 4 * Real.exp (-((R₀ - R) * Real.log 2) * x))
          Filter.atTop (nhds 0) := by
        have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
        have hcomp := hbase.comp (Filter.Tendsto.const_mul_atTop hgap Filter.tendsto_id)
        have hscale : Filter.Tendsto
            (fun x : ℝ => ((R₀ - R) * Real.log 2)⁻¹ ^ 4 *
              ((((R₀ - R) * Real.log 2) * x) ^ 4 * Real.exp (-(((R₀ - R) * Real.log 2) * x))))
            Filter.atTop (nhds 0) := by
          simpa using hcomp.const_mul (((R₀ - R) * Real.log 2)⁻¹ ^ 4)
        refine hscale.congr fun x => ?_
        have hne : (R₀ - R) * Real.log 2 ≠ 0 := ne_of_gt hgap
        rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        congr 2; ring
      have h2 : Filter.Tendsto
          (fun n : ℕ => ((n : ℝ) + 5) ^ 4 * Real.exp (-((R₀ - R) * Real.log 2) * ((n : ℝ) + 5)))
          Filter.atTop (nhds 0) :=
        h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h3 := h2.const_mul (A * Real.exp (((R₀ - R) * Real.log 2) * 5))
      simp only [mul_zero] at h3
      refine h3.congr fun n => ?_
      calc A * Real.exp (((R₀ - R) * Real.log 2) * 5) *
            (((n : ℝ) + 5) ^ 4 * Real.exp (-((R₀ - R) * Real.log 2) * ((n : ℝ) + 5)))
          = A * ((n : ℝ) + 5) ^ 4 *
              (Real.exp (((R₀ - R) * Real.log 2) * 5) *
                Real.exp (-((R₀ - R) * Real.log 2) * ((n : ℝ) + 5))) := by ring
        _ = A * ((n : ℝ) + 5) ^ 4 * Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ)) := by
              rw [← Real.exp_add]; congr 2; ring
    have hev1 : ∀ᶠ (n : ℕ) in Filter.atTop,
        A * ((n : ℝ) + 5) ^ 4 * Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ)) ≤ 1 :=
      hpoly_exp.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hC, hev1, Filter.eventually_ge_atTop 1] with n hn hpe hn1
    have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR0)
    have hJle : (J n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      dsimp [J]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le h2R_ge1 (Nat.floor_le (by positivity))
    have hJpos : (0 : ℝ) < (J n : ℝ) := Nat.cast_pos.mpr (hJ n)
    have hHpos : (0 : ℝ) < ((M n).alphabetH : ℝ) := Nat.cast_pos.mpr (M n).alphabetH_pos
    have hlog_le : Real.log (8 * (J n : ℝ) * ((M n).alphabetH : ℝ)) ≤
        (Real.log 8 + R * Real.log 2 + C' + 1) * ((n : ℝ) + 5) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hHpos),
        Real.log_mul (by norm_num) (ne_of_gt hJpos)]
      have hlogJ : Real.log (J n : ℝ) ≤ (n : ℝ) * R * Real.log 2 := by
        calc Real.log (J n : ℝ) ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * R)) :=
              Real.log_le_log hJpos hJle
          _ = (n : ℝ) * R * Real.log 2 := Real.log_rpow (by norm_num) _
      have hlogH : Real.log ((M n).alphabetH : ℝ) ≤ C' * (n : ℝ) :=
        le_trans hn (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n))
      have hlog8_nn : 0 ≤ Real.log 8 := le_of_lt (Real.log_pos (by norm_num))
      have hRlog2_nn : 0 ≤ R * Real.log 2 := mul_nonneg hR0 (le_of_lt (Real.log_pos (by norm_num)))
      have hC'_nn : 0 ≤ C' := le_max_right C 0
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hD_le : ((M n).roundingD (J n) (η n) : ℝ) ≤ A * ((n : ℝ) + 5) ^ 3 := by
      unfold WatermarkModel.roundingD
      have hceil : (Nat.ceil (100 * (η n)⁻¹ ^ 2 *
          Real.log (8 * (J n : ℝ) * ((M n).alphabetH : ℝ))) : ℝ) ≤
          100 * (η n)⁻¹ ^ 2 * Real.log (8 * (J n : ℝ) * ((M n).alphabetH : ℝ)) + 1 := by
        have hnn : 0 ≤ 100 * (η n)⁻¹ ^ 2 * Real.log (8 * (J n : ℝ) * ((M n).alphabetH : ℝ)) := by
          have : (1 : ℝ) ≤ 8 * (J n : ℝ) * ((M n).alphabetH : ℝ) := by
            have h1 : (1 : ℝ) ≤ (J n : ℝ) := Nat.one_le_cast.mpr (hJ n)
            have h2 : (1 : ℝ) ≤ ((M n).alphabetH : ℝ) := Nat.one_le_cast.mpr (M n).alphabetH_pos
            nlinarith
          exact mul_nonneg (by positivity) (Real.log_nonneg this)
        exact le_of_lt (Nat.ceil_lt_add_one hnn)
      have hinvη : (η n)⁻¹ = (n : ℝ) + 5 := by dsimp [η]; field_simp
      rw [hinvη] at hceil ⊢
      have h1le : (1 : ℝ) ≤ ((n : ℝ) + 5) ^ 3 := by
        have : (1 : ℝ) ≤ (n : ℝ) + 5 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      calc (Nat.ceil (100 * ((n : ℝ) + 5) ^ 2 *
            Real.log (8 * (J n : ℝ) * ((M n).alphabetH : ℝ))) : ℝ)
          ≤ 100 * ((n : ℝ) + 5) ^ 2 * ((Real.log 8 + R * Real.log 2 + C' + 1) * ((n : ℝ) + 5)) + 1 := by
            refine le_trans hceil ?_
            gcongr
        _ ≤ 100 * ((n : ℝ) + 5) ^ 2 * ((Real.log 8 + R * Real.log 2 + C' + 1) * ((n : ℝ) + 5)) +
            ((n : ℝ) + 5) ^ 3 := by linarith
        _ = A * ((n : ℝ) + 5) ^ 3 := by dsimp [A]; ring
    have hB_eq : (2 : ℝ) ^ ((n : ℝ) * R) * Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ)) = B n := by
      dsimp [B]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      congr 1; ring
    have hpe' : A * ((n : ℝ) + 5) ^ 4 ≤ Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ)) := by
      rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-((R₀ - R) * Real.log 2) * (n : ℝ)))]
      calc A * ((n : ℝ) + 5) ^ 4 * Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ))
          ≤ 1 := hpe
        _ = Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ)) *
              Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ)) := by
            rw [← Real.exp_add]; simp
    have hD_η : ((M n).roundingD (J n) (η n) : ℝ) ≤
        η n * Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ)) := by
      have hstep : ((M n).roundingD (J n) (η n) : ℝ) * ((n : ℝ) + 5) ≤
          Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ)) :=
        calc ((M n).roundingD (J n) (η n) : ℝ) * ((n : ℝ) + 5)
            ≤ A * ((n : ℝ) + 5) ^ 3 * ((n : ℝ) + 5) :=
              mul_le_mul_of_nonneg_right hD_le (by positivity)
          _ = A * ((n : ℝ) + 5) ^ 4 := by ring
          _ ≤ Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ)) := hpe'
      have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 5)).mpr hstep
      exact hdiv.trans_eq (by dsimp [η]; ring)
    calc (J n : ℝ) * ((M n).roundingD (J n) (η n) : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) * R) * (η n * Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ))) :=
          mul_le_mul hJle hD_η (Nat.cast_nonneg _) (by positivity)
      _ = η n * ((2 : ℝ) ^ ((n : ℝ) * R) * Real.exp (((R₀ - R) * Real.log 2) * (n : ℝ))) := by ring
      _ = η n * B n := by rw [hB_eq]
  -- Extract codes for each n (using Theorem 1 when condition holds, and a dummy code otherwise)
  have hcode : ∀ n : ℕ, ∃ C : (M n).Code (J n), C.IsExact ∧
      ((J n : ℝ) * ((M n).roundingD (J n) (η n) : ℝ) ≤ η n * B n →
        C.HasErrorAtMost (1 - (M n).V (B n) + 5 * η n)) := by
    intro n
    by_cases hc : (J n : ℝ) * ((M n).roundingD (J n) (η n) : ℝ) ≤ η n * B n
    · obtain ⟨C, hEx, _, hErr⟩ := (M n).theorem1_achievability (hJ n) (hη0 n) (hη1 n) hc
      exact ⟨C, hEx, fun _ => hErr⟩
    · -- Dummy exact code with error ≤ 1 when condition does not hold
      let Cdummy : (M n).Code (J n) :=
        { Q := fun _ _ y => (M n).P y
          Q_nonneg := fun _ _ y => (M n).P_nonneg y
          Q_sum := fun _ _ => (M n).P_sum
          dec := fun _ _ m => if m = ⟨0, hJ n⟩ then 1 else 0
          dec_nonneg := fun _ _ _ => by split_ifs <;> norm_num
          dec_sum := fun _ _ => le_of_eq (by simp) }
      refine ⟨Cdummy, fun m y => ?_, fun h => absurd h hc⟩
      unfold WatermarkModel.Code.marginal
      simp [Cdummy, tsum_mul_right, (M n).p_sum.tsum_eq]
  choose C hC_exact hC_err using hcode
  let e : ℕ → ℝ := fun n =>
    if (J n : ℝ) * ((M n).roundingD (J n) (η n) : ℝ) ≤ η n * B n then
      1 - (M n).V (B n) + 5 * η n
    else 1
  refine ⟨hR0, J, hJ, C, e, hC_exact, ?_, ?_, ?_⟩
  · intro n
    dsimp only [e]
    split_ifs with hc
    · exact hC_err n hc
    · intro m W _
      simp only [sub_self]
      exact (C n).success_nonneg m W
  · have hη_tend : Filter.Tendsto η Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 4 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 4)
      refine h0.congr fun n => ?_
      dsimp only [η]
      push_cast; ring_nf
    have hmain_tend : Filter.Tendsto (fun n => 1 - (M n).V (B n) + 5 * η n) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n => 1 - (M n).V (B n)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hR₀.2
      have h2 : Filter.Tendsto (fun n => 5 * η n) Filter.atTop (nhds 0) := by
        simpa using hη_tend.const_mul 5
      simpa using h1.add h2
    exact hmain_tend.congr' (by filter_upwards [hcond_ev] with n hn; simp [e, hn])
  · intro R' hR'
    by_cases hRpos : 0 < R
    · have hgap : 0 < R - R' := sub_pos.mpr hR'
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hev_inv : ∀ᶠ (n : ℕ) in Filter.atTop, (1 : ℝ) / (n : ℝ) ≤ R - R' :=
        hinv.eventually (Iic_mem_nhds hgap)
      have hev_pow : ∀ᶠ (n : ℕ) in Filter.atTop, (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        have : Filter.Tendsto (fun n : ℕ => (n : ℝ) * R) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hRpos tendsto_natCast_atTop_atTop
        filter_upwards [this.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
      filter_upwards [hev_inv, hev_pow, Filter.eventually_ge_atTop 1] with n h1n h2pow hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hJge : (2 : ℝ) ^ ((n : ℝ) * R - 1) ≤ (J n : ℝ) := by
        have hfloor : (2 : ℝ) ^ ((n : ℝ) * R) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
          le_of_lt (Nat.sub_one_lt_floor _)
        have hhalf : (2 : ℝ) ^ ((n : ℝ) * R - 1) ≤ (2 : ℝ) ^ ((n : ℝ) * R) - 1 := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          linarith
        dsimp [J]
        rw [Nat.cast_max]
        exact le_trans hhalf (le_trans hfloor (le_max_right _ _))
      have hlogJ : (n : ℝ) * R - 1 ≤ Real.logb 2 (J n : ℝ) := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Real.rpow_pos_of_pos (by norm_num) _) hJge
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hdiv := div_le_div_of_nonneg_right hlogJ (le_of_lt hn_pos)
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos),
        div_eq_inv_mul (Real.logb 2 (J n : ℝ))] at hdiv
      linarith
    · have hReq0 : R = 0 := le_antisymm (not_lt.mp hRpos) hR0
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have h1le : (1 : ℝ) ≤ (J n : ℝ) := Nat.one_le_cast.mpr (hJ n)
      have hlog_nn : 0 ≤ Real.logb 2 (J n : ℝ) := Real.logb_nonneg (by norm_num) h1le
      have hprod_nn : 0 ≤ (n : ℝ)⁻¹ * Real.logb 2 (J n : ℝ) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hlog_nn
      linarith

/-- **Corollary 1 (`cor:rate`):** Under `ln H_n = O(n)`, the exact-cover capacity and
vanishing-TV capacity both equal `sup {R ≥ 0 : V_n(2^{nR}) → 1}`. -/
theorem corollary1_operational_threshold {M : ℕ → WatermarkModel}
    (hGrowth : HasExpAlphabetGrowth M) :
    exactCapacity M = packingThreshold M ∧ tvCapacity M = packingThreshold M := by
  have hBddP : BddAbove (PackingRateSet M) := packingRateSet_bddAbove hGrowth
  have hNeP : (PackingRateSet M).Nonempty := ⟨0, zero_mem_packingRateSet M⟩
  have hNeA : {R : ℝ | IsExactAchievableRate M R}.Nonempty := ⟨0, zero_isExactAchievableRate M⟩
  have hBddA : BddAbove {R : ℝ | IsExactAchievableRate M R} := by
    obtain ⟨U, hU⟩ := hBddP
    refine ⟨max U 0, fun R hR => ?_⟩
    by_cases hR0 : R = 0
    · rw [hR0]; exact le_max_right U 0
    · have hRpos : 0 < R := lt_of_le_of_ne hR.1 (Ne.symm hR0)
      by_contra hgt
      push Not at hgt
      let R' := (max U 0 + R) / 2
      have hR'0 : 0 ≤ R' := by dsimp [R']; linarith [le_max_right U 0]
      have hR'lt : R' < R := by dsimp [R']; linarith
      have hmem : R' ∈ PackingRateSet M := mem_packingRateSet_of_lt_achievable hR hR'0 hR'lt
      have hleU : R' ≤ U := hU hmem
      have : max U 0 < R' := by dsimp [R']; linarith
      linarith [le_max_left U 0]
  have hEq : exactCapacity M = packingThreshold M := by
    refine le_antisymm ?_ ?_
    · refine csSup_le hNeA fun R hR => ?_
      by_cases hR0 : R = 0
      · rw [hR0]; exact le_csSup hBddP (zero_mem_packingRateSet M)
      · have hRpos : 0 < R := lt_of_le_of_ne hR.1 (Ne.symm hR0)
        by_contra hgt
        push Not at hgt
        let R' := (packingThreshold M + R) / 2
        have hP0 : 0 ≤ packingThreshold M := le_csSup hBddP (zero_mem_packingRateSet M)
        have hR'0 : 0 ≤ R' := by dsimp [R']; linarith
        have hR'lt : R' < R := by dsimp [R']; linarith
        have hmem := mem_packingRateSet_of_lt_achievable hR hR'0 hR'lt
        have hle : R' ≤ packingThreshold M := le_csSup hBddP hmem
        dsimp [R'] at hle; linarith
    · refine csSup_le hNeP fun R₀ hR₀ => ?_
      by_cases hR0 : R₀ = 0
      · rw [hR0]; exact le_csSup hBddA (zero_isExactAchievableRate M)
      · have hR₀pos : 0 < R₀ := lt_of_le_of_ne hR₀.1 (Ne.symm hR0)
        by_contra hgt
        push Not at hgt
        let R := (exactCapacity M + R₀) / 2
        have hA0 : 0 ≤ exactCapacity M := le_csSup hBddA (zero_isExactAchievableRate M)
        have hR_nn : 0 ≤ R := by dsimp [R]; linarith
        have hR_lt : R < R₀ := by dsimp [R]; linarith
        have hAch := isExactAchievableRate_of_lt_packing hGrowth hR₀ hR_nn hR_lt
        have hle : R ≤ exactCapacity M := le_csSup hBddA hAch
        dsimp [R] at hle; linarith
  exact ⟨hEq, by rw [← exactCapacity_eq_tvCapacity, hEq]⟩

end InfoTheory.PaperProofs.WatermarkPacking
