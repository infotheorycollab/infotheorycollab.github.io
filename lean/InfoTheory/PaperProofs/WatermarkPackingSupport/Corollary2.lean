import InfoTheory.PaperProofs.WatermarkPackingSupport.Theorem2

/-!
# Corollary 2: Adversarial Edit Relations and q-ary Substitution Capacity

Proves Corollary 2 (`cor:edit`) of *Exact-Cover Watermarking With a Prescribed Key Law*:
1. `testObj_editRelation`: For the family of all channels supported on a nonempty edit
   relation `E : Y → Finset T`, `testObj w = ∑ y, P y * min_{t ∈ E y} w y t`.
2. `corollary2_edit_relation_capacity`: With freely designed keys, the capacity equals
   `sup_{G_n : P_n(G_n) → 1} liminf_n (-n⁻¹ log₂ max_t P_n{y ∈ G_n : t ∈ E_n(y)})`.
3. `corollary2_substitution_capacity`: For uniform length-`n` strings on `q ≥ 2` symbols
   with at most `⌊p n⌋` substitutions (`0 ≤ p ≤ 1`), the capacity equals
   `log₂ q - h₂(p) - p log₂(q - 1)` for `0 ≤ p ≤ 1 - 1/q` and `0` for `1 - 1/q ≤ p ≤ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace InfoTheory.PaperProofs.WatermarkPacking

/-! ### Part 1: Edit-relation channel family and worst-channel test objective -/

/-- The family of all channels supported on an edit relation `E : Y → Finset T`. -/
def editRelationFamily {Y T : Type*} [Fintype T] (E : Y → Finset T) : Set (Channel Y T) :=
  {W : Channel Y T | ∀ y t, t ∉ E y → W.prob y t = 0}

lemma editRelationFamily_nonempty {Y T : Type*} [Fintype T] [DecidableEq T]
    {E : Y → Finset T} (hE : ∀ y, (E y).Nonempty) :
    (editRelationFamily E).Nonempty := by
  let chooseT : Y → T := fun y => Classical.choose (hE y)
  have hmem : ∀ y, chooseT y ∈ E y := fun y => Classical.choose_spec (hE y)
  refine ⟨⟨fun y t => if t = chooseT y then 1 else 0,
    fun _ _ => by split_ifs <;> norm_num,
    fun y => by simp⟩, ?_⟩
  intro y t ht
  have hne : t ≠ chooseT y := fun h => ht (h ▸ hmem y)
  simp [hne]

/-- For the edit-relation channel family, the worst-channel objective of a test `w` is
the expectation of `u(y) = min_{t ∈ E(y)} w(y, t)`. -/
theorem testObj_editRelation (BM : BaseWatermarkModel)
    (E : BM.Y → Finset BM.T) (hE : ∀ y, (E y).Nonempty)
    (hW : BM.𝒲 = editRelationFamily E) (w : BM.Y → BM.T → ℝ) :
    BM.withTrivialKey.testObj w =
      ∑ y : BM.Y, BM.P y * (E y).inf' (hE y) (fun t => w y t) := by
  let u : BM.Y → ℝ := fun y => (E y).inf' (hE y) (fun t => w y t)
  -- Pick a worst-case output t_y ∈ E y attaining u y
  have hex_min : ∀ y : BM.Y, ∃ t ∈ E y, u y = w y t :=
    fun y => Finset.exists_mem_eq_inf' (hE y) (fun t => w y t)
  choose tmin htmin_mem htmin_eq using hex_min
  let Wstar : Channel BM.Y BM.T :=
    { prob := fun y t => if t = tmin y then 1 else 0
      nonneg := fun _ _ => by split_ifs <;> norm_num
      sum_one := fun y => by simp }
  have hWstar_mem : Wstar ∈ BM.𝒲 := by
    rw [hW]
    intro y t ht
    have hne : t ≠ tmin y := fun h => ht (h ▸ htmin_mem y)
    simp [Wstar, hne]
  have hWstar_val : BM.withTrivialKey.testChannelObj w Wstar = ∑ y : BM.Y, BM.P y * u y := by
    unfold WatermarkModel.testChannelObj
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Wstar, ← htmin_eq y]
  have hle_all : ∀ W ∈ BM.𝒲, ∑ y : BM.Y, BM.P y * u y ≤ BM.withTrivialKey.testChannelObj w W := by
    intro W hWmem
    rw [hW] at hWmem
    unfold WatermarkModel.testChannelObj
    refine Finset.sum_le_sum fun y _ => ?_
    have hsumE : ∑ t ∈ E y, W.prob y t = 1 := by
      rw [← W.sum_one y]
      exact Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => hWmem y t ht)
    calc BM.P y * u y = BM.P y * ((∑ t ∈ E y, W.prob y t) * u y) := by rw [hsumE, one_mul]
      _ = ∑ t ∈ E y, BM.P y * W.prob y t * u y := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t ∈ E y, BM.P y * W.prob y t * w y t := by
          refine Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ ht)
              (mul_nonneg (le_of_lt (BM.P_pos y)) (W.nonneg y t))
      _ = ∑ t : BM.T, BM.P y * W.prob y t * w y t := by
          refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
          rw [hWmem y t ht]; ring
  refine le_antisymm ?_ (BM.withTrivialKey.le_testObj hle_all)
  rw [← hWstar_val]
  exact csInf_le ⟨∑ y : BM.Y, BM.P y * u y, by rintro _ ⟨W, hWm, rfl⟩; exact hle_all W hWm⟩
    ⟨Wstar, hWstar_mem, rfl⟩

/-- Largest restricted inverse neighborhood mass `max_t P{y ∈ G : t ∈ E(y)}`. -/
noncomputable def maxInvMass (BM : BaseWatermarkModel) (E : BM.Y → Finset BM.T)
    (hE : ∀ y, (E y).Nonempty) (G : Finset BM.Y) : ℝ :=
  have hTne : (Finset.univ : Finset BM.T).Nonempty := by
    obtain ⟨y₀⟩ := BM.withTrivialKey.nonemptyY
    obtain ⟨t₀, _⟩ := hE y₀
    exact ⟨t₀, Finset.mem_univ t₀⟩
  Finset.univ.sup' hTne (fun t : BM.T => ∑ y ∈ G.filter (fun y => t ∈ E y), BM.P y)

lemma invMass_le_maxInvMass (BM : BaseWatermarkModel) (E : BM.Y → Finset BM.T)
    (hE : ∀ y, (E y).Nonempty) (G : Finset BM.Y) (t : BM.T) :
    ∑ y ∈ G.filter (fun y => t ∈ E y), BM.P y ≤ maxInvMass BM E hE G :=
  Finset.le_sup' (fun t' : BM.T => ∑ y ∈ G.filter (fun y => t' ∈ E y), BM.P y) (Finset.mem_univ t)

lemma maxInvMass_le_iff (BM : BaseWatermarkModel) (E : BM.Y → Finset BM.T)
    (hE : ∀ y, (E y).Nonempty) (G : Finset BM.Y) {c : ℝ} :
    maxInvMass BM E hE G ≤ c ↔ ∀ t : BM.T, ∑ y ∈ G.filter (fun y => t ∈ E y), BM.P y ≤ c := by
  unfold maxInvMass
  simp [Finset.sup'_le_iff]

lemma maxInvMass_pos_of_nonempty (BM : BaseWatermarkModel) (E : BM.Y → Finset BM.T)
    (hE : ∀ y, (E y).Nonempty) {G : Finset BM.Y} (hG : G.Nonempty) :
    0 < maxInvMass BM E hE G := by
  obtain ⟨y₀, hy₀⟩ := hG
  obtain ⟨t₀, ht₀⟩ := hE y₀
  have hle : BM.P y₀ ≤ ∑ y ∈ G.filter (fun y => t₀ ∈ E y), BM.P y :=
    Finset.single_le_sum (fun y _ => le_of_lt (BM.P_pos y)) (Finset.mem_filter.mpr ⟨hy₀, ht₀⟩)
  exact lt_of_lt_of_le (BM.P_pos y₀) (le_trans hle (invMass_le_maxInvMass BM E hE G t₀))

lemma maxInvMass_le_one (BM : BaseWatermarkModel) (E : BM.Y → Finset BM.T)
    (hE : ∀ y, (E y).Nonempty) (G : Finset BM.Y) :
    maxInvMass BM E hE G ≤ 1 := by
  rw [maxInvMass_le_iff]
  intro t
  calc ∑ y ∈ G.filter (fun y => t ∈ E y), BM.P y
      ≤ ∑ y : BM.Y, BM.P y :=
        Finset.sum_le_univ_sum_of_nonneg (fun y => le_of_lt (BM.P_pos y))
    _ = 1 := BM.P_sum

/-- **Corollary 2 (Part 1, General Edit-Relation Capacity):**
For any sequence of edit-relation models `(BM_n, E_n)`, the unrestricted-key capacity equals
`sup_{G_n : P_n(G_n) → 1} liminf_n (-n⁻¹ log₂ max_t P_n{y ∈ G_n : t ∈ E_n(y)})`. -/
theorem corollary2_edit_relation_capacity (BM : ℕ → BaseWatermarkModel)
    (E : ∀ n, (BM n).Y → Finset (BM n).T) (hE : ∀ n y, (E n y).Nonempty)
    (hW : ∀ n, (BM n).𝒲 = editRelationFamily (E n)) :
    unrestrictedCapacityENN BM =
      ⨆ (G : ∀ n, Finset (BM n).Y)
        (_ : Filter.Tendsto (fun n => ∑ y ∈ G n, (BM n).P y) Filter.atTop (nhds 1)),
        Filter.liminf (fun n : ℕ => ENNReal.ofReal
          (-(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)))) Filter.atTop := by
  rw [theorem2_unrestricted_capacity]
  refine le_antisymm ?_ ?_
  · -- Direction 1: testThresholdENN BM ≤ ⨆ G, liminf ...
    refine sSup_le ?_
    rintro _ ⟨R, hR, rfl⟩
    -- For each n, take an optimal feasible test w_n attaining U_n(2^{nR})
    have hex : ∀ n, ∃ w, (BM n).withTrivialKey.IsFeasibleTest ((2 : ℝ) ^ ((n : ℝ) * R)) w ∧
        (BM n).withTrivialKey.testObj w = (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) :=
      fun n => (BM n).withTrivialKey.exists_optimal_test (Real.rpow_pos_of_pos (by norm_num) _)
    choose w hw_feas hw_opt using hex
    let u : ∀ n, (BM n).Y → ℝ := fun n y => (E n y).inf' (hE n y) (fun t => w n y t)
    let G : ∀ n, Finset (BM n).Y := fun n => Finset.univ.filter (fun y => (1 / 2 : ℝ) ≤ u n y)
    -- Show P_n(G_n) → 1
    have hG_tend : Filter.Tendsto (fun n => ∑ y ∈ G n, (BM n).P y) Filter.atTop (nhds 1) := by
      have hge : ∀ᶠ n in Filter.atTop,
          2 * (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) - 1 ≤ ∑ y ∈ G n, (BM n).P y := by
        filter_upwards with n
        have hUeq : (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) = ∑ y : (BM n).Y, (BM n).P y * u n y := by
          rw [← hw_opt n, testObj_editRelation (BM n) (E n) (hE n) (hW n) (w n)]
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BM n).Y)
          (fun y => (1 / 2 : ℝ) ≤ u n y) (fun y => (BM n).P y * u n y)
        have h1 : ∑ y ∈ G n, (BM n).P y * u n y ≤ ∑ y ∈ G n, (BM n).P y := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hu1 : u n y ≤ 1 := by
            obtain ⟨t₀, ht₀⟩ := hE n y
            exact le_trans (Finset.inf'_le _ ht₀) ((hw_feas n).1 y t₀).2
          exact mul_le_of_le_one_right (le_of_lt ((BM n).P_pos y)) hu1
        have h2 : ∑ y ∈ Finset.univ.filter (fun y => ¬ (1 / 2 : ℝ) ≤ u n y), (BM n).P y * u n y ≤
            (1 / 2 : ℝ) * (1 - ∑ y ∈ G n, (BM n).P y) := by
          calc ∑ y ∈ Finset.univ.filter (fun y => ¬ (1 / 2 : ℝ) ≤ u n y), (BM n).P y * u n y
              ≤ ∑ y ∈ Finset.univ.filter (fun y => ¬ (1 / 2 : ℝ) ≤ u n y), (BM n).P y * (1 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have hlt : u n y < 1 / 2 := not_le.mp (Finset.mem_filter.mp hy).2
                exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt ((BM n).P_pos y))
            _ = (1 / 2 : ℝ) * ∑ y ∈ Finset.univ.filter (fun y => ¬ (1 / 2 : ℝ) ≤ u n y), (BM n).P y := by
                rw [← Finset.sum_mul, mul_comm]
            _ = (1 / 2 : ℝ) * (1 - ∑ y ∈ G n, (BM n).P y) := by
                have hPsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BM n).Y)
                  (fun y => (1 / 2 : ℝ) ≤ u n y) (fun y => (BM n).P y)
                rw [(BM n).P_sum] at hPsplit
                congr 1; linarith
        linarith
      have hle : ∀ᶠ n in Filter.atTop, ∑ y ∈ G n, (BM n).P y ≤ 1 :=
        Filter.Eventually.of_forall fun n => by
          rw [← (BM n).P_sum]
          exact Finset.sum_le_univ_sum_of_nonneg (fun y => le_of_lt ((BM n).P_pos y))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by
          have hsub := (hR.2.const_mul (2 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))
          norm_num at hsub
          exact hsub)
        tendsto_const_nhds hge hle
    -- Bound liminf from below by ENNReal.ofReal R
    refine le_trans ?_ (le_iSup₂ (f := fun (G : ∀ n, Finset (BM n).Y)
      (_ : Filter.Tendsto (fun n => ∑ y ∈ G n, (BM n).P y) Filter.atTop (nhds 1)) =>
      Filter.liminf (fun n : ℕ => ENNReal.ofReal
        (-(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)))) Filter.atTop) G hG_tend)
    refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
    have hxf : x ≠ ⊤ := ne_top_of_lt hx
    let R' : ℝ := x.toReal
    have hRpos : 0 < R := by
      by_contra h
      push Not at h
      dsimp only at hx
      rw [ENNReal.ofReal_eq_zero.mpr h] at hx
      exact not_lt_zero' hx
    have hR'lt : R' < R := by
      have hx' : x = ENNReal.ofReal R' := (ENNReal.ofReal_toReal hxf).symm
      rw [hx'] at hx
      exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mp hx
    rw [← ENNReal.ofReal_toReal hxf]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    have hev_pos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < ∑ y ∈ G n, (BM n).P y :=
      hG_tend.eventually (Ioi_mem_nhds zero_lt_one)
    have hev_inv : ∀ᶠ (n : ℕ) in Filter.atTop, (1 : ℝ) / (n : ℝ) ≤ R - R' :=
      tendsto_one_div_atTop_nhds_zero_nat.eventually (Iic_mem_nhds (sub_pos.mpr hR'lt))
    filter_upwards [hev_pos, hev_inv, Filter.eventually_ge_atTop 1] with n hGpos h1n hn1
    have hGne : (G n).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hGpos
    have hMpos : 0 < maxInvMass (BM n) (E n) (hE n) (G n) :=
      maxInvMass_pos_of_nonempty (BM n) (E n) (hE n) hGne
    have hMle : maxInvMass (BM n) (E n) (hE n) (G n) ≤ 2 * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ := by
      rw [maxInvMass_le_iff]
      intro t
      calc ∑ y ∈ (G n).filter (fun y => t ∈ E n y), (BM n).P y
          ≤ ∑ y ∈ (G n).filter (fun y => t ∈ E n y), 2 * ((BM n).P y * w n y t) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyG : y ∈ G n := (Finset.mem_filter.mp hy).1
            have htE : t ∈ E n y := (Finset.mem_filter.mp hy).2
            have hu_ge : (1 / 2 : ℝ) ≤ u n y := (Finset.mem_filter.mp hyG).2
            have hw_ge : (1 / 2 : ℝ) ≤ w n y t := le_trans hu_ge (Finset.inf'_le _ htE)
            nlinarith [(BM n).P_pos y]
        _ = 2 * ∑ y ∈ (G n).filter (fun y => t ∈ E n y), (BM n).P y * w n y t :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ y : (BM n).Y, (BM n).P y * w n y t :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun y =>
                mul_nonneg (le_of_lt ((BM n).P_pos y)) ((hw_feas n).1 y t).1) (by norm_num)
        _ ≤ 2 * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ :=
            mul_le_mul_of_nonneg_left ((hw_feas n).2 t) (by norm_num)
    have hlogM : Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) ≤ 1 - (n : ℝ) * R := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hMpos hMle
      rw [Real.logb_mul (by norm_num) (ne_of_gt (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))),
        Real.logb_self_eq_one (by norm_num), Real.logb_inv,
        Real.logb_rpow (by norm_num) (by norm_num)] at h1
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hrate_ge : R' ≤ -(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) := by
      have hdiv := div_le_div_of_nonneg_right hlogM (le_of_lt hn_pos)
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
      have : -(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) =
          -(Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) / (n : ℝ)) := by ring
      linarith
    exact ENNReal.ofReal_le_ofReal hrate_ge
  · -- Direction 2: ⨆ G, liminf ... ≤ testThresholdENN BM
    refine iSup₂_le fun G hG_tend => ?_
    refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
    have hxf : x ≠ ⊤ := ne_top_of_lt hx
    let R : ℝ := x.toReal
    have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
    have hmem : R ∈ TestRateSet BM := by
      refine ⟨hR0, ?_⟩
      -- Eventually ENNReal.ofReal R < ENNReal.ofReal (-n⁻¹ log₂ maxInvMass)
      have hev_lt : ∀ᶠ (n : ℕ) in Filter.atTop,
          x < ENNReal.ofReal (-(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n))) :=
        Filter.eventually_lt_of_lt_liminf hx (by isBoundedDefault)
      have hev_pos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < ∑ y ∈ G n, (BM n).P y :=
        hG_tend.eventually (Ioi_mem_nhds zero_lt_one)
      have hge : ∀ᶠ n in Filter.atTop,
          ∑ y ∈ G n, (BM n).P y ≤ (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) := by
        filter_upwards [hev_lt, hev_pos, Filter.eventually_ge_atTop 1] with n hlt hGpos hn1
        have hGne : (G n).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [hemp] at hGpos
        have hMpos : 0 < maxInvMass (BM n) (E n) (hE n) (G n) :=
          maxInvMass_pos_of_nonempty (BM n) (E n) (hE n) hGne
        have hRlt_val : R < -(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) := by
          rw [← ENNReal.ofReal_toReal hxf] at hlt
          by_contra hle
          push Not at hle
          have := ENNReal.ofReal_le_ofReal hle
          exact not_lt_of_ge this hlt
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hMle : maxInvMass (BM n) (E n) (hE n) (G n) ≤ ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ := by
          have hlog : Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) ≤ -((n : ℝ) * R) := by
            have hmul := mul_le_mul_of_nonneg_left (le_of_lt hRlt_val) (le_of_lt hn_pos)
            have : (n : ℝ) * (-(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n))) =
                -Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) := by
              field_simp [ne_of_gt hn_pos]
            linarith
          calc maxInvMass (BM n) (E n) (hE n) (G n)
              = (2 : ℝ) ^ (Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n))) :=
                (Real.rpow_logb (by norm_num) (by norm_num) hMpos).symm
            _ ≤ (2 : ℝ) ^ (-((n : ℝ) * R)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
            _ = ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ := Real.rpow_neg (by norm_num) _
        -- Define indicator test w(y, t) = 1_{y ∈ G_n ∧ t ∈ E_n(y)}
        let w : (BM n).Y → (BM n).T → ℝ := fun y t => if y ∈ G n ∧ t ∈ E n y then 1 else 0
        have hw_feas : (BM n).withTrivialKey.IsFeasibleTest ((2 : ℝ) ^ ((n : ℝ) * R)) w := by
          constructor
          · intro y t; dsimp [w]; split_ifs <;> norm_num
          · intro t
            have hsum : ∑ y : (BM n).Y, (BM n).P y * w y t =
                ∑ y ∈ (G n).filter (fun y => t ∈ E n y), (BM n).P y := by
              have hfilt : (G n).filter (fun y => t ∈ E n y) =
                  Finset.univ.filter (fun y => y ∈ G n ∧ t ∈ E n y) := by
                ext y; simp
              rw [hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => by dsimp [w]; split_ifs <;> simp
            rw [hsum]
            exact le_trans (invMass_le_maxInvMass (BM n) (E n) (hE n) (G n) t) hMle
        have hobj : (BM n).withTrivialKey.testObj w = ∑ y ∈ G n, (BM n).P y := by
          rw [testObj_editRelation (BM n) (E n) (hE n) (hW n) w]
          have hpt : ∀ y : (BM n).Y,
              (BM n).P y * (E n y).inf' (hE n y) (fun t => w y t) =
                if y ∈ G n then (BM n).P y else 0 := by
            intro y
            by_cases hy : y ∈ G n
            · have hinf : (E n y).inf' (hE n y) (fun t => w y t) = 1 := by
                refine le_antisymm ?_ (Finset.le_inf' _ _ fun t ht => by simp [w, hy, ht])
                obtain ⟨t₀, ht₀⟩ := hE n y
                exact le_trans (Finset.inf'_le _ ht₀) (by simp [w, hy, ht₀])
              simp [hy, hinf]
            · have hinf : (E n y).inf' (hE n y) (fun t => w y t) = 0 := by
                refine le_antisymm ?_ (Finset.le_inf' _ _ fun t _ => by simp [w, hy])
                obtain ⟨t₀, ht₀⟩ := hE n y
                exact le_trans (Finset.inf'_le _ ht₀) (by simp [w, hy])
              simp [hy, hinf]
          simp_rw [hpt, ← Finset.sum_filter]
          simp
        rw [← hobj]
        exact (BM n).withTrivialKey.testObj_le_U hw_feas
      have hle : ∀ᶠ n in Filter.atTop, (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ 1 :=
        Filter.Eventually.of_forall fun n =>
          (BM n).withTrivialKey.U_le_one (Real.rpow_pos_of_pos (by norm_num) _)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hG_tend tendsto_const_nhds hge hle
    rw [← ENNReal.ofReal_toReal hxf]
    exact le_sSup ⟨R, hmem, rfl⟩

/-! ### Part 2: Binary entropy and Hamming ball asymptotics -/

/-- Binary entropy function `h₂(x) = -x log₂ x - (1 - x) log₂(1 - x)` (with `0 log₂ 0 = 0`). -/
noncomputable def h2 (x : ℝ) : ℝ :=
  -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

lemma h2_zero : h2 0 = 0 := by simp [h2]
lemma h2_one : h2 1 = 0 := by simp [h2]

lemma continuous_h2 : Continuous h2 := by
  unfold h2 Real.logb
  have h1 : Continuous (fun x : ℝ => x * Real.log x / Real.log 2) :=
    Real.continuous_mul_log.div_const _
  have h2c : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x) / Real.log 2) :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const _
  have hrew : (fun x : ℝ => -(x * (Real.log x / Real.log 2) + (1 - x) * (Real.log (1 - x) / Real.log 2))) =
      (fun x : ℝ => -(x * Real.log x / Real.log 2 + (1 - x) * Real.log (1 - x) / Real.log 2)) := by
    ext x; ring
  rw [hrew]
  exact (h1.add h2c).neg

/-- Elementary identity: `(j/n)^j * (1 - j/n)^(n-j) = 2^(-n * h₂(j/n))` for `0 < j < n`. -/
private lemma rpow_neg_h2_eq {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    ((j : ℝ) / (n : ℝ)) ^ j * (1 - (j : ℝ) / (n : ℝ)) ^ (n - j) =
      (2 : ℝ) ^ (-((n : ℝ) * h2 ((j : ℝ) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hj0 hjn)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0
  have hr_pos : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hn_pos
  have hr_lt1 : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)
  have h1mr_pos : 0 < 1 - (j : ℝ) / (n : ℝ) := sub_pos.mpr hr_lt1
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have h1 : ((j : ℝ) / (n : ℝ)) ^ j = (2 : ℝ) ^ ((j : ℝ) * Real.logb 2 ((j : ℝ) / (n : ℝ))) := by
    calc ((j : ℝ) / (n : ℝ)) ^ j
        = ((2 : ℝ) ^ Real.logb 2 ((j : ℝ) / (n : ℝ))) ^ (j : ℝ) := by
          rw [Real.rpow_logb h2pos h2ne1 hr_pos, Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((j : ℝ) * Real.logb 2 ((j : ℝ) / (n : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
  have h2p : (1 - (j : ℝ) / (n : ℝ)) ^ (n - j) =
      (2 : ℝ) ^ (((n - j : ℕ) : ℝ) * Real.logb 2 (1 - (j : ℝ) / (n : ℝ))) := by
    calc (1 - (j : ℝ) / (n : ℝ)) ^ (n - j)
        = ((2 : ℝ) ^ Real.logb 2 (1 - (j : ℝ) / (n : ℝ))) ^ ((n - j : ℕ) : ℝ) := by
          rw [Real.rpow_logb h2pos h2ne1 h1mr_pos, Real.rpow_natCast]
      _ = (2 : ℝ) ^ (((n - j : ℕ) : ℝ) * Real.logb 2 (1 - (j : ℝ) / (n : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
  rw [h1, h2p, ← Real.rpow_add h2pos]
  congr 1
  unfold h2
  rw [Nat.cast_sub (le_of_lt hjn)]
  field_simp [ne_of_gt hn_pos]

/-- Elementary binomial upper bound: `C(n, j) ≤ 2^(n * h₂(j/n))` for all `0 ≤ j ≤ n`. -/
lemma choose_le_two_pow_h2 {n j : ℕ} (hjn : j ≤ n) :
    (n.choose j : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / (n : ℝ))) := by
  by_cases hj0 : j = 0
  · subst hj0; simp [h2_zero]
  by_cases hjeq : j = n
  · subst hjeq
    have hnpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    simp [div_self hnpos, h2_one]
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
  have hj_lt : j < n := lt_of_le_of_ne hjn hjeq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hj_pos hj_lt)
  let r : ℝ := (j : ℝ) / (n : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hjn)
  have hbinom : (n.choose j : ℝ) * r ^ j * (1 - r) ^ (n - j) ≤ 1 := by
    have hadd := add_pow r (1 - r) n
    have hr1_eq : r + (1 - r) = 1 := by ring
    rw [hr1_eq, one_pow] at hadd
    have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)
    have hle := Finset.single_le_sum (f := fun i => r ^ i * (1 - r) ^ (n - i) * (n.choose i : ℝ))
      (fun i _ => by positivity) hmem
    linarith
  rw [mul_assoc, rpow_neg_h2_eq hj_pos hj_lt, Real.rpow_neg (by norm_num)] at hbinom
  exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp hbinom |>.trans_eq (one_mul _)

/-- Elementary binomial lower bound: `2^(n * h₂(j/n)) / (n + 1) ≤ C(n, j)` for `0 ≤ j ≤ n`. -/
lemma two_pow_h2_div_le_choose {n j : ℕ} (hjn : j ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤ (n.choose j : ℝ) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.cast_zero, zero_div, h2_zero, mul_zero, Real.rpow_zero, Nat.choose_zero_right,
      Nat.cast_one]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  by_cases hjeq : j = n
  · subst hjeq
    have hnpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    simp only [div_self hnpos, h2_one, mul_zero, Real.rpow_zero, Nat.choose_self, Nat.cast_one]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
  have hj_lt : j < n := lt_of_le_of_ne hjn hjeq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hj_pos hj_lt)
  let r : ℝ := (j : ℝ) / (n : ℝ)
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hj_pos) hn_pos
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hj_lt))
  let term : ℕ → ℝ := fun i => (n.choose i : ℝ) * r ^ i * (1 - r) ^ (n - i)
  -- Show term i ≤ term j for all i ≤ n by comparing consecutive terms
  have hinc : ∀ i < j, term i ≤ term (i + 1) := by
    intro i hi
    have hin : i < n := lt_trans hi hj_lt
    have hchoose : ((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ) =
        ((n - i : ℕ) : ℝ) * (n.choose i : ℝ) := by
      have hnat : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) :=
        Nat.choose_succ_right_eq n i
      have hcast : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have h1 : ((i + 1 : ℕ) : ℝ) * (1 - r) * term (i + 1) =
        ((n - i : ℕ) : ℝ) * r * term i := by
      dsimp only [term]
      have hpow : (1 - r) ^ (n - i) = (1 - r) ^ (n - (i + 1)) * (1 - r) := by rw [hsub, pow_succ]
      rw [pow_succ r i, hpow]
      calc ((i + 1 : ℕ) : ℝ) * (1 - r) * ((n.choose (i + 1) : ℝ) * (r ^ i * r) * (1 - r) ^ (n - (i + 1)))
          = (((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ)) * (r ^ i * (1 - r) ^ (n - (i + 1)) * (r * (1 - r))) := by ring
        _ = (((n - i : ℕ) : ℝ) * (n.choose i : ℝ)) * (r ^ i * (1 - r) ^ (n - (i + 1)) * (r * (1 - r))) := by rw [hchoose]
        _ = ((n - i : ℕ) : ℝ) * r * ((n.choose i : ℝ) * r ^ i * ((1 - r) ^ (n - (i + 1)) * (1 - r))) := by ring
    have hcoef : ((i + 1 : ℕ) : ℝ) * (1 - r) ≤ ((n - i : ℕ) : ℝ) * r := by
      dsimp only [r]
      rw [Nat.cast_sub (le_of_lt hin), Nat.cast_add, Nat.cast_one]
      have hle_ij : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hi
      have hdiff : ((n : ℝ) - (i : ℝ)) * ((j : ℝ) / (n : ℝ)) - ((i : ℝ) + 1) * (1 - (j : ℝ) / (n : ℝ)) =
          ((j : ℝ) - ((i : ℝ) + 1) + (j : ℝ) / (n : ℝ)) := by
        field_simp [ne_of_gt hn_pos]; ring
      have : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
      linarith
    have hpos_l : 0 < ((i + 1 : ℕ) : ℝ) * (1 - r) := by positivity
    have hterm_nn : 0 ≤ term i := by dsimp [term]; positivity
    have hmul_c := mul_le_mul_of_nonneg_right hcoef hterm_nn
    nlinarith
  have hdec : ∀ i, j ≤ i → i < n → term (i + 1) ≤ term i := by
    intro i hji hin
    have hchoose : ((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ) =
        ((n - i : ℕ) : ℝ) * (n.choose i : ℝ) := by
      have hnat : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) :=
        Nat.choose_succ_right_eq n i
      have hcast : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have h1 : ((i + 1 : ℕ) : ℝ) * (1 - r) * term (i + 1) =
        ((n - i : ℕ) : ℝ) * r * term i := by
      dsimp only [term]
      have hpow : (1 - r) ^ (n - i) = (1 - r) ^ (n - (i + 1)) * (1 - r) := by rw [hsub, pow_succ]
      rw [pow_succ r i, hpow]
      calc ((i + 1 : ℕ) : ℝ) * (1 - r) * ((n.choose (i + 1) : ℝ) * (r ^ i * r) * (1 - r) ^ (n - (i + 1)))
          = (((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ)) * (r ^ i * (1 - r) ^ (n - (i + 1)) * (r * (1 - r))) := by ring
        _ = (((n - i : ℕ) : ℝ) * (n.choose i : ℝ)) * (r ^ i * (1 - r) ^ (n - (i + 1)) * (r * (1 - r))) := by rw [hchoose]
        _ = ((n - i : ℕ) : ℝ) * r * ((n.choose i : ℝ) * r ^ i * ((1 - r) ^ (n - (i + 1)) * (1 - r))) := by ring
    have hcoef : ((n - i : ℕ) : ℝ) * r ≤ ((i + 1 : ℕ) : ℝ) * (1 - r) := by
      dsimp only [r]
      rw [Nat.cast_sub (le_of_lt hin), Nat.cast_add, Nat.cast_one]
      have hle_ji : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hji
      have hdiff : ((i : ℝ) + 1) * (1 - (j : ℝ) / (n : ℝ)) - ((n : ℝ) - (i : ℝ)) * ((j : ℝ) / (n : ℝ)) =
          ((i : ℝ) - (j : ℝ)) + (1 - (j : ℝ) / (n : ℝ)) := by
        field_simp [ne_of_gt hn_pos]; ring
      have h1m_pos : 0 < 1 - (j : ℝ) / (n : ℝ) := h1mr_pos
      linarith
    have hpos_l : 0 < ((i + 1 : ℕ) : ℝ) * (1 - r) := by positivity
    have hterm_nn : 0 ≤ term i := by dsimp [term]; positivity
    have hmul_c := mul_le_mul_of_nonneg_right hcoef hterm_nn
    nlinarith
  have hmax : ∀ i ≤ n, term i ≤ term j := by
    intro i hin
    rcases le_total i j with hij | hji
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hchain : ∀ m : ℕ, m ≤ k → term i ≤ term (i + m) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep : term (i + m) ≤ term (i + m + 1) := hinc (i + m) (by omega)
          exact le_trans (ih (by omega)) hstep
      exact hchain k le_rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
      have hchain : ∀ m : ℕ, m ≤ k → term (j + m) ≤ term j := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep : term (j + m + 1) ≤ term (j + m) := hdec (j + m) (by omega) (by omega)
          exact le_trans hstep (ih (by omega))
      exact hchain k le_rfl
  have hsum1 : 1 ≤ ((n : ℝ) + 1) * term j := by
    have hadd := add_pow r (1 - r) n
    have hr1_eq : r + (1 - r) = 1 := by ring
    rw [hr1_eq, one_pow] at hadd
    calc (1 : ℝ) = ∑ i ∈ Finset.range (n + 1), term i := by
          rw [hadd]
          refine Finset.sum_congr rfl fun i _ => by dsimp [term]; ring
      _ ≤ ∑ _i ∈ Finset.range (n + 1), term j :=
          Finset.sum_le_sum fun i hi => hmax i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = ((n : ℝ) + 1) * term j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  dsimp only [term] at hsum1
  rw [mul_assoc (n.choose j : ℝ), rpow_neg_h2_eq hj_pos hj_lt, Real.rpow_neg (by norm_num)] at hsum1
  have h2pos : 0 < (2 : ℝ) ^ ((n : ℝ) * h2 r) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hsum1 (le_of_lt h2pos)
  rw [one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pos), mul_one] at hmul
  linarith

/-! ### Part 3: Maximization of `h₂(x) + x log₂(q - 1)` -/

/-- `f_q(x) = h₂(x) + x log₂(q - 1)`. -/
noncomputable def qEntropy (q : ℕ) (x : ℝ) : ℝ :=
  h2 x + x * Real.logb 2 ((q : ℝ) - 1)

lemma qEntropy_at_peak {q : ℕ} (hq : 2 ≤ q) :
    qEntropy q (1 - (q : ℝ)⁻¹) = Real.logb 2 (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h1m : 1 - (1 - (q : ℝ)⁻¹) = (q : ℝ)⁻¹ := by ring
  have hfrac : 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [ne_of_gt hq_pos]
  unfold qEntropy h2
  rw [h1m, hfrac, Real.logb_div (ne_of_gt hqm1_pos) (ne_of_gt hq_pos), Real.logb_inv]
  field_simp [ne_of_gt hq_pos]
  ring

/-- Gibbs' inequality: `h₂(x) + x log₂(q - 1) ≤ log₂ q` for all `x ∈ [0, 1]`. -/
lemma qEntropy_le_logq {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    qEntropy q x ≤ Real.logb 2 (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hxeq0 : x = 0
  · subst hxeq0
    simp only [qEntropy, h2_zero, zero_mul, add_zero]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ q))
  by_cases hxeq1 : x = 1
  · subst hxeq1
    simp only [qEntropy, h2_one, one_mul, zero_add]
    exact Real.logb_le_logb_of_le (by norm_num) hqm1_pos (by linarith)
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxeq0)
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx1 hxeq1)
  -- Apply log u ≤ u - 1 to u₁ = (1 - 1/q)/x and u₂ = (1/q)/(1-x)
  have h1 : Real.log ((1 - (q : ℝ)⁻¹) / x) ≤ (1 - (q : ℝ)⁻¹) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q))) hx_pos)
  have h2_ineq : Real.log ((q : ℝ)⁻¹ / (1 - x)) ≤ (q : ℝ)⁻¹ / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hq_pos) h1mx_pos)
  have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hx_pos)
  have hm2 := mul_le_mul_of_nonneg_left h2_ineq (le_of_lt h1mx_pos)
  have hr1 : x * ((1 - (q : ℝ)⁻¹) / x - 1) = 1 - (q : ℝ)⁻¹ - x := by field_simp [ne_of_gt hx_pos]
  have hr2 : (1 - x) * ((q : ℝ)⁻¹ / (1 - x) - 1) = (q : ℝ)⁻¹ - (1 - x) := by
    field_simp [ne_of_gt h1mx_pos]
  have hsum : x * Real.log ((1 - (q : ℝ)⁻¹) / x) + (1 - x) * Real.log ((q : ℝ)⁻¹ / (1 - x)) ≤ 0 := by
    linarith
  have hfrac : 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [ne_of_gt hq_pos]
  rw [hfrac, Real.log_div (ne_of_gt (div_pos hqm1_pos hq_pos)) (ne_of_gt hx_pos),
    Real.log_div (ne_of_gt hqm1_pos) (ne_of_gt hq_pos),
    Real.log_div (ne_of_gt (inv_pos.mpr hq_pos)) (ne_of_gt h1mx_pos), Real.log_inv] at hsum
  unfold qEntropy h2 Real.logb
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hlog2)
  rw [zero_div] at hdiv
  have hident : -(x * (Real.log x / Real.log 2) + (1 - x) * (Real.log (1 - x) / Real.log 2)) +
      x * (Real.log ((q : ℝ) - 1) / Real.log 2) - Real.log (q : ℝ) / Real.log 2 =
      (x * (Real.log ((q : ℝ) - 1) - Real.log (q : ℝ) - Real.log x) +
        (1 - x) * (-Real.log (q : ℝ) - Real.log (1 - x))) / Real.log 2 := by
    field_simp [ne_of_gt hlog2]; ring
  linarith

/-- `qEntropy q` is monotone increasing on `[0, 1 - 1/q]`. -/
lemma qEntropy_mono_on {q : ℕ} (hq : 2 ≤ q) :
    MonotoneOn (qEntropy q) (Set.Icc 0 (1 - (q : ℝ)⁻¹)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousOn (qEntropy q) (Set.Icc 0 (1 - (q : ℝ)⁻¹)) :=
    (continuous_h2.add (continuous_id.mul continuous_const)).continuousOn
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 - (q : ℝ)⁻¹)),
      HasDerivAt (qEntropy q)
        ((Real.log (1 - x) + Real.log ((q : ℝ) - 1) - Real.log x) / Real.log 2) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := hx.1
    have h1mx_pos : 0 < 1 - x := by
      have : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
      linarith [hx.2]
    have hd1 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
      have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log (ne_of_gt hx_pos))
      convert h using 1
      field_simp [ne_of_gt hx_pos]
    have hd2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
      have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
        convert h using 1; ring
      have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log (ne_of_gt h1mx_pos)).comp x hsub
      have hprod := hsub.mul hlog
      convert hprod using 1
      field_simp [ne_of_gt h1mx_pos]; ring
    have hrew : qEntropy q = fun t =>
        -((t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2) +
        t * (Real.log ((q : ℝ) - 1) / Real.log 2) := by
      ext t; unfold qEntropy h2 Real.logb; ring
    rw [hrew]
    have hcomb := (((hd1.add hd2).div_const (Real.log 2)).neg).add
      ((hasDerivAt_id' x).mul_const (Real.log ((q : ℝ) - 1) / Real.log 2))
    convert hcomb using 1
    field_simp [ne_of_gt hlog2]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(hderiv x hx).deriv]
  rw [interior_Icc] at hx
  have hx_pos : 0 < x := hx.1
  have h1mx_pos : 0 < 1 - x := by
    have : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
    linarith [hx.2]
  refine div_nonneg ?_ (le_of_lt hlog2)
  rw [← Real.log_mul (ne_of_gt h1mx_pos) (ne_of_gt hqm1_pos), sub_nonneg]
  refine Real.log_le_log hx_pos ?_
  have hlt : x ≤ 1 - (q : ℝ)⁻¹ := le_of_lt hx.2
  have hmul : (q : ℝ) * x ≤ (q : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hlt (le_of_lt hq_pos)
    rw [mul_sub, mul_one, mul_inv_cancel₀ (ne_of_gt hq_pos)] at this
    exact this
  nlinarith

/-! ### Part 4: Hamming ball cardinality and substitution channel capacity -/

/-- Exact cardinality of a Hamming sphere of radius `j` in `(Fin n → Fin q)`. -/
lemma card_hamming_sphere {q n j : ℕ} (hq : 2 ≤ q) (y : Fin n → Fin q) :
    (Finset.univ.filter (fun t : Fin n → Fin q => hammingDist y t = j)).card =
      n.choose j * (q - 1) ^ j := by
  -- Partition by the support S = {i : Fin n | t i ≠ y i}
  let supp : (Fin n → Fin q) → Finset (Fin n) := fun t => Finset.univ.filter (fun i => y i ≠ t i)
  have hcard_eq : ∀ t : Fin n → Fin q, (supp t).card = hammingDist y t := fun _ => rfl
  have hpart : (Finset.univ.filter (fun t : Fin n → Fin q => hammingDist y t = j)).card =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (Finset.univ.filter (fun t : Fin n → Fin q => supp t = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨supp t, h, rfl⟩, fun ⟨S, hS, hEq⟩ => by rw [← hEq] at hS; exact hS⟩
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
        hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
  rw [hpart]
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      (Finset.univ.filter (fun t : Fin n → Fin q => supp t = S)).card = (q - 1) ^ j := by
    intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    -- Bijection with ∀ i : S, {a : Fin q // a ≠ y i.1}
    let e : {t : Fin n → Fin q // supp t = S} ≃ ∀ i : S, {a : Fin q // a ≠ y i.1} :=
      { toFun := fun t i => ⟨t.1 i.1, by
          have hi : i.1 ∈ supp t.1 := t.2.symm ▸ i.2
          exact (Finset.mem_filter.mp hi).2.symm⟩
        invFun := fun f => ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else y i, by
          ext i
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · simp [hi, Ne.symm (f ⟨i, hi⟩).2]
          · simp [hi]⟩
        left_inv := fun ⟨t, ht⟩ => by
          ext i
          by_cases hi : i ∈ S
          · simp [hi]
          · have hnot : i ∉ supp t := ht.symm ▸ hi
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [hi, hnot]
        right_inv := fun f => by
          ext ⟨i, hi⟩
          simp [hi] }
    have hcard_f : Fintype.card {t : Fin n → Fin q // supp t = S} =
        (Finset.univ.filter (fun t : Fin n → Fin q => supp t = S)).card :=
      Fintype.card_subtype _
    rw [← hcard_f, Fintype.card_congr e, Fintype.card_pi]
    have hcoord : ∀ i : S, Fintype.card {a : Fin q // a ≠ y i.1} = q - 1 := fun i => by
      have h1 : Fintype.card {a : Fin q // a ≠ y i.1} =
          Fintype.card (Fin q) - Fintype.card {a : Fin q // a = y i.1} := by
        simpa [ne_eq] using Fintype.card_subtype_compl (fun a : Fin q => a = y i.1)
      rw [h1, Fintype.card_fin, Fintype.card_unique]
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact cardinality of a Hamming ball of radius `r` in `(Fin n → Fin q)`. -/
lemma card_hamming_ball {q n r : ℕ} (hq : 2 ≤ q) (y : Fin n → Fin q) :
    (Finset.univ.filter (fun t : Fin n → Fin q => hammingDist y t ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1), n.choose j * (q - 1) ^ j := by
  have hpart : (Finset.univ.filter (fun t : Fin n → Fin q => hammingDist y t ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1),
        (Finset.univ.filter (fun t : Fin n → Fin q => hammingDist y t = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t; simp [Nat.lt_succ_iff]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
        hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
  rw [hpart]
  exact Finset.sum_congr rfl fun j _ => card_hamming_sphere hq y

/-- Substitution watermarking model on uniform length-`n` strings over `Fin q` with at most
`⌊p n⌋` substitutions. -/
noncomputable def subEditRelation (q : ℕ) (p : ℝ) (n : ℕ) :
    (Fin n → Fin q) → Finset (Fin n → Fin q) :=
  fun y => Finset.univ.filter (fun t => hammingDist y t ≤ Nat.floor (p * (n : ℝ)))

lemma subEditRelation_nonempty (q : ℕ) (p : ℝ) (n : ℕ) (y : Fin n → Fin q) :
    (subEditRelation q p n y).Nonempty :=
  ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simp⟩⟩

@[reducible] noncomputable def subBaseModel (q : ℕ) (hq : 2 ≤ q) (p : ℝ) (n : ℕ) : BaseWatermarkModel where
  Y := Fin n → Fin q
  T := Fin n → Fin q
  P _ := ((q : ℝ) ^ n)⁻¹
  P_pos _ := inv_pos.mpr (pow_pos (by exact_mod_cast (by omega : 0 < q)) n)
  P_sum := by
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < q)) n
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ (ne_of_gt hq_pos)]
  𝒲 := editRelationFamily (subEditRelation q p n)
  𝒲_nonempty := editRelationFamily_nonempty (subEditRelation_nonempty q p n)

/-- Substitution capacity formula from the introduction:
`log₂ q - h₂(p) - p log₂(q - 1)` for `0 ≤ p ≤ 1 - 1/q`, and `0` above. -/
noncomputable def subCapacityFormula (q : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 1 - (q : ℝ)⁻¹ then
    Real.logb 2 (q : ℝ) - h2 p - p * Real.logb 2 ((q : ℝ) - 1)
  else 0

lemma subCapacityFormula_nonneg {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ subCapacityFormula q p := by
  unfold subCapacityFormula
  split_ifs
  · have := qEntropy_le_logq hq hp0 hp1
    unfold qEntropy at this
    linarith
  · exact le_rfl

/-- **Corollary 2 (Part 2, Uniform `q`-ary Substitution Capacity):**
For uniform length-`n` strings on `q ≥ 2` symbols with at most `⌊p n⌋` substitutions
(`0 ≤ p ≤ 1`), the unrestricted-key capacity equals `subCapacityFormula q p`. -/
theorem corollary2_substitution_capacity {q : ℕ} (hq : 2 ≤ q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unrestrictedCapacityENN (subBaseModel q hq p) =
      ENNReal.ofReal (subCapacityFormula q p) := by
  let BM := subBaseModel q hq p
  let E := subEditRelation q p
  let hE := subEditRelation_nonempty q p
  have hW : ∀ n, (BM n).𝒲 = editRelationFamily (E n) := fun _ => rfl
  rw [corollary2_edit_relation_capacity BM E hE hW]
  -- Let L_n = ∑_{j ≤ ⌊p n⌋} C(n, j) (q - 1)^j be the Hamming ball size
  let L : ℕ → ℕ := fun n => ∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1),
    n.choose j * (q - 1) ^ j
  have hL_pos : ∀ n, 0 < L n := fun n => by
    have h0 : 0 ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hge : 1 ≤ L n := by
      have : n.choose 0 * (q - 1) ^ 0 = 1 := by simp
      rw [← this]
      exact Finset.single_le_sum (f := fun j => n.choose j * (q - 1) ^ j) (fun _ _ => Nat.zero_le _) h0
    omega
  -- Key exponent: Φ = qEntropy q (min p (1 - 1/q))
  let pstar : ℝ := min p (1 - (q : ℝ)⁻¹)
  have hpstar_le_p : pstar ≤ p := min_le_left _ _
  have hpstar_le_peak : pstar ≤ 1 - (q : ℝ)⁻¹ := min_le_right _ _
  have hpstar_nn : 0 ≤ pstar := le_min hp0 (by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    linarith [inv_le_one_of_one_le₀ this])
  have hformula_eq : subCapacityFormula q p = Real.logb 2 (q : ℝ) - qEntropy q pstar := by
    unfold subCapacityFormula qEntropy
    by_cases hle : p ≤ 1 - (q : ℝ)⁻¹
    · rw [if_pos hle]
      have : pstar = p := min_eq_left hle
      rw [this]; ring
    · rw [if_neg hle]
      have : pstar = 1 - (q : ℝ)⁻¹ := min_eq_right (le_of_lt (not_le.mp hle))
      rw [this]
      have hpk := qEntropy_at_peak hq
      unfold qEntropy at hpk
      linarith
  -- Show n⁻¹ log₂ L_n → qEntropy q pstar
  have hL_tend : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ))
      Filter.atTop (nhds (qEntropy q pstar)) := by
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hupper : ∀ᶠ (n : ℕ) in Filter.atTop,
        (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ) ≤
          qEntropy q pstar + Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hL_le : (L n : ℝ) ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * qEntropy q pstar) := by
        -- Only terms with j ≤ n are nonzero
        have hsum_le : (L n : ℝ) ≤ ∑ j ∈ Finset.range (n + 1),
            if j ≤ Nat.floor (p * (n : ℝ)) then (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j else 0 := by
          dsimp only [L]
          push_cast
          have hcast_q : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub (by omega)
          simp_rw [hcast_q]
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          -- Wait: if ⌊p n⌋ ≤ n, range (⌊p n⌋ + 1) ⊆ (range (n+1)).filter (· ≤ ⌊p n⌋)
          intro j hj
          rw [Finset.mem_range] at hj
          have hfl_le : Nat.floor (p * (n : ℝ)) ≤ n := by
            exact Nat.floor_le_of_le (by nlinarith)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.lt_succ_iff.mp hj⟩
        refine le_trans hsum_le ?_
        calc (∑ j ∈ Finset.range (n + 1),
              if j ≤ Nat.floor (p * (n : ℝ)) then (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j else 0)
            ≤ ∑ _j ∈ Finset.range (n + 1), (2 : ℝ) ^ ((n : ℝ) * qEntropy q pstar) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              split_ifs with hjfl
              · have hx_le_p : (j : ℝ) / (n : ℝ) ≤ p := by
                  rw [div_le_iff₀ hn_pos]
                  exact le_trans (Nat.cast_le.mpr hjfl) (Nat.floor_le (by positivity))
                have hx_nn : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
                have hx_le1 : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hjn)
                have hfq_le : qEntropy q ((j : ℝ) / (n : ℝ)) ≤ qEntropy q pstar := by
                  by_cases hpk : (j : ℝ) / (n : ℝ) ≤ 1 - (q : ℝ)⁻¹
                  · exact qEntropy_mono_on hq ⟨hx_nn, hpk⟩ ⟨hpstar_nn, hpstar_le_peak⟩
                      (le_min hx_le_p hpk)
                  · have hpeak_le : 1 - (q : ℝ)⁻¹ ≤ p := le_trans (le_of_lt (not_le.mp hpk)) hx_le_p
                    have hpstar_eq : pstar = 1 - (q : ℝ)⁻¹ := min_eq_right hpeak_le
                    rw [hpstar_eq, qEntropy_at_peak hq]
                    exact qEntropy_le_logq hq hx_nn hx_le1
                have hqpow : ((q : ℝ) - 1) ^ j =
                    (2 : ℝ) ^ ((n : ℝ) * (((j : ℝ) / (n : ℝ)) * Real.logb 2 ((q : ℝ) - 1))) := by
                  calc ((q : ℝ) - 1) ^ j
                      = ((2 : ℝ) ^ Real.logb 2 ((q : ℝ) - 1)) ^ (j : ℝ) := by
                        rw [Real.rpow_logb (by norm_num) (by norm_num) hq1_pos, Real.rpow_natCast]
                    _ = (2 : ℝ) ^ ((n : ℝ) * (((j : ℝ) / (n : ℝ)) * Real.logb 2 ((q : ℝ) - 1))) := by
                        rw [← Real.rpow_mul (by norm_num)]
                        congr 1; field_simp [ne_of_gt hn_pos]
                calc (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j
                    ≤ (2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / (n : ℝ))) *
                        (2 : ℝ) ^ ((n : ℝ) * (((j : ℝ) / (n : ℝ)) * Real.logb 2 ((q : ℝ) - 1))) := by
                      rw [hqpow]
                      exact mul_le_mul_of_nonneg_right (choose_le_two_pow_h2 hjn) (by positivity)
                  _ = (2 : ℝ) ^ ((n : ℝ) * qEntropy q ((j : ℝ) / (n : ℝ))) := by
                      rw [← Real.rpow_add (by norm_num)]; congr 1; unfold qEntropy; ring
                  _ ≤ (2 : ℝ) ^ ((n : ℝ) * qEntropy q pstar) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num)
                        (mul_le_mul_of_nonneg_left hfq_le (le_of_lt hn_pos))
              · positivity
          _ = ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * qEntropy q pstar) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Nat.cast_pos.mpr (hL_pos n)) hL_le
      rw [Real.logb_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
        Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hn_pos)
      rw [div_eq_inv_mul, add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
      linarith
    have hlower : ∀ᶠ (n : ℕ) in Filter.atTop,
        qEntropy q ((Nat.floor (pstar * (n : ℝ)) : ℝ) / (n : ℝ)) -
          Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) ≤
          (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      let j := Nat.floor (pstar * (n : ℝ))
      have hj_le_fl : j ≤ Nat.floor (p * (n : ℝ)) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hpstar_le_p (Nat.cast_nonneg n))
      have hjn : j ≤ n := Nat.floor_le_of_le (by nlinarith [le_trans hpstar_le_p hp1])
      have hterm_le : (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j ≤ (L n : ℝ) := by
        dsimp only [L]
        push_cast
        have hcast_q : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub (by omega)
        simp_rw [hcast_q]
        exact Finset.single_le_sum (f := fun i => (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_fl))
      have hqpow : ((q : ℝ) - 1) ^ j =
          (2 : ℝ) ^ ((n : ℝ) * (((j : ℝ) / (n : ℝ)) * Real.logb 2 ((q : ℝ) - 1))) := by
        calc ((q : ℝ) - 1) ^ j
            = ((2 : ℝ) ^ Real.logb 2 ((q : ℝ) - 1)) ^ (j : ℝ) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) hq1_pos, Real.rpow_natCast]
          _ = (2 : ℝ) ^ ((n : ℝ) * (((j : ℝ) / (n : ℝ)) * Real.logb 2 ((q : ℝ) - 1))) := by
              rw [← Real.rpow_mul (by norm_num)]
              congr 1; field_simp [ne_of_gt hn_pos]
      have hL_ge : (2 : ℝ) ^ ((n : ℝ) * qEntropy q ((j : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤ (L n : ℝ) := by
        calc (2 : ℝ) ^ ((n : ℝ) * qEntropy q ((j : ℝ) / (n : ℝ))) / ((n : ℝ) + 1)
            = ((2 : ℝ) ^ ((n : ℝ) * h2 ((j : ℝ) / (n : ℝ))) / ((n : ℝ) + 1)) *
                (2 : ℝ) ^ ((n : ℝ) * (((j : ℝ) / (n : ℝ)) * Real.logb 2 ((q : ℝ) - 1))) := by
              rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num)]; congr 2; unfold qEntropy; ring
          _ ≤ (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j := by
              rw [hqpow]
              exact mul_le_mul_of_nonneg_right (two_pow_h2_div_le_choose hjn) (by positivity)
          _ ≤ (L n : ℝ) := hterm_le
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hL_ge
      rw [Real.logb_div (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hn_pos)
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos),
        div_eq_inv_mul (Real.logb 2 (L n : ℝ))] at hdiv
      exact hdiv
    -- log₂(n+1)/n → 0 and ⌊pstar * n⌋ / n → pstar
    have hlogn_tend : Filter.Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + 1) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      have h2 : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h3 : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) *
          (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) / Real.log 2) Filter.atTop (nhds 0) := by
        have hratio : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
          have : Filter.Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
          rw [add_zero] at this
          exact this.congr' (by
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp)
        simpa using ((hratio.mul h2).div_const (Real.log 2))
      refine h3.congr' (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        unfold Real.logb; field_simp)
    have hfl_tend : Filter.Tendsto (fun n : ℕ => (Nat.floor (pstar * (n : ℝ)) : ℝ) / (n : ℝ))
        Filter.atTop (nhds pstar) := by
      have hlow_fl : Filter.Tendsto (fun n : ℕ => pstar - (1 : ℝ) / (n : ℝ))
          Filter.atTop (nhds pstar) := by
        simpa using (tendsto_const_nhds (x := pstar)).sub tendsto_one_div_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_fl tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hgt := Nat.sub_one_lt_floor (pstar * (n : ℝ))
        have hdiv := div_le_div_of_nonneg_right (le_of_lt hgt) (le_of_lt hn_pos)
        rwa [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hn_pos)] at hdiv
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [div_le_iff₀ hn_pos]
        exact Nat.floor_le (by positivity)
    have hcont_qE : Continuous (qEntropy q) :=
      continuous_h2.add (continuous_id.mul continuous_const)
    have hlow_tend : Filter.Tendsto
        (fun n : ℕ => qEntropy q ((Nat.floor (pstar * (n : ℝ)) : ℝ) / (n : ℝ)) -
          Real.logb 2 ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds (qEntropy q pstar)) := by
      simpa using (hcont_qE.continuousAt.tendsto.comp hfl_tend).sub hlogn_tend
    have hup_tend : Filter.Tendsto
        (fun n : ℕ => qEntropy q pstar + Real.logb 2 ((n : ℝ) + 1) / (n : ℝ))
        Filter.atTop (nhds (qEntropy q pstar)) := by
      simpa using (tendsto_const_nhds (x := qEntropy q pstar)).add hlogn_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend hlower hupper
  -- Now evaluate the supremum over G_n with P_n(G_n) → 1
  have hG_lim : ∀ (G : ∀ n, Finset (BM n).Y),
      Filter.Tendsto (fun n => ∑ y ∈ G n, (BM n).P y) Filter.atTop (nhds 1) →
      Filter.Tendsto (fun n : ℕ => -(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)))
        Filter.atTop (nhds (subCapacityFormula q p)) := by
    intro G hG_tend
    rw [hformula_eq]
    -- Averaging over outputs t bounds maxInvMass between P_n(G_n) * L_n / q^n and L_n / q^n
    have hbounds : ∀ n,
        (∑ y ∈ G n, (BM n).P y) * ((L n : ℝ) / (q : ℝ) ^ n) ≤ maxInvMass (BM n) (E n) (hE n) (G n) ∧
        maxInvMass (BM n) (E n) (hE n) (G n) ≤ (L n : ℝ) / (q : ℝ) ^ n := by
      intro n
      have hq_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < q)) n
      constructor
      · -- Sum over all t ∈ T_n of P_n{y ∈ G_n : t ∈ E_n(y)} equals P_n(G_n) * L_n
        have hsum_t : ∑ t : (BM n).T, ∑ y ∈ (G n).filter (fun y => t ∈ E n y), (BM n).P y =
            (∑ y ∈ G n, (BM n).P y) * (L n : ℝ) := by
          trans ∑ t : (BM n).T, ∑ y ∈ G n, if t ∈ E n y then (BM n).P y else 0
          · refine Finset.sum_congr rfl fun t _ => Finset.sum_filter _ _
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter]
          have hcard : (Finset.univ.filter (fun t : (BM n).T => t ∈ E n y)).card = L n := by
            have : Finset.univ.filter (fun t : (BM n).T => t ∈ E n y) = E n y := by ext t; simp
            rw [this]
            exact card_hamming_ball hq y
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
        have hle_sum : ∑ t : (BM n).T, ∑ y ∈ (G n).filter (fun y => t ∈ E n y), (BM n).P y ≤
            (q : ℝ) ^ n * maxInvMass (BM n) (E n) (hE n) (G n) := by
          calc ∑ t : (BM n).T, ∑ y ∈ (G n).filter (fun y => t ∈ E n y), (BM n).P y
              ≤ ∑ _t : (BM n).T, maxInvMass (BM n) (E n) (hE n) (G n) :=
                Finset.sum_le_sum fun t _ => invMass_le_maxInvMass (BM n) (E n) (hE n) (G n) t
            _ = (q : ℝ) ^ n * maxInvMass (BM n) (E n) (hE n) (G n) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                change ((Fintype.card (Fin n → Fin q)) : ℝ) * _ = _
                rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        rw [hsum_t] at hle_sum
        rw [mul_div_assoc', div_le_iff₀ hq_pos]
        linarith
      · rw [maxInvMass_le_iff]
        intro t
        have hcard_inv : (Finset.univ.filter (fun y : (BM n).Y => t ∈ E n y)).card = L n := by
          have : Finset.univ.filter (fun y : (BM n).Y => t ∈ E n y) =
              Finset.univ.filter (fun y : Fin n → Fin q => hammingDist t y ≤ Nat.floor (p * (n : ℝ))) := by
            ext y; simp [E, subEditRelation, hammingDist_comm]
          rw [this]
          exact card_hamming_ball hq t
        calc ∑ y ∈ (G n).filter (fun y => t ∈ E n y), (BM n).P y
            ≤ ∑ y ∈ Finset.univ.filter (fun y : (BM n).Y => t ∈ E n y), (BM n).P y :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun y hy =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩)
                (fun y _ _ => le_of_lt ((BM n).P_pos y))
          _ = (L n : ℝ) / (q : ℝ) ^ n := by
              change ∑ _y ∈ Finset.univ.filter (fun y : (BM n).Y => t ∈ E n y), ((q : ℝ) ^ n)⁻¹ = _
              rw [Finset.sum_const, hcard_inv, nsmul_eq_mul, div_eq_mul_inv]
    have hev_pos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < ∑ y ∈ G n, (BM n).P y :=
      hG_tend.eventually (Ioi_mem_nhds zero_lt_one)
    have hge_ev : ∀ᶠ (n : ℕ) in Filter.atTop,
        Real.logb 2 (q : ℝ) - (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ) ≤
          -(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) := by
      filter_upwards [hev_pos, Filter.eventually_ge_atTop 1] with n hGpos hn1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hLq_pos : 0 < (L n : ℝ) / (q : ℝ) ^ n :=
        div_pos (Nat.cast_pos.mpr (hL_pos n)) (pow_pos hq_pos n)
      have hMpos : 0 < maxInvMass (BM n) (E n) (hE n) (G n) :=
        lt_of_lt_of_le (mul_pos hGpos hLq_pos) (hbounds n).1
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hMpos (hbounds n).2
      rw [Real.logb_div (ne_of_gt (Nat.cast_pos.mpr (hL_pos n))) (ne_of_gt (pow_pos hq_pos n)),
        Real.logb_pow] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (le_of_lt hn_pos))
      have h1 : (n : ℝ)⁻¹ * (Real.logb 2 (L n : ℝ) - (n : ℝ) * Real.logb 2 (q : ℝ)) =
          (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ) - Real.logb 2 (q : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have hle_ev : ∀ᶠ (n : ℕ) in Filter.atTop,
        -(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)) ≤
          Real.logb 2 (q : ℝ) - (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ) -
            (n : ℝ)⁻¹ * Real.logb 2 (∑ y ∈ G n, (BM n).P y) := by
      filter_upwards [hev_pos, Filter.eventually_ge_atTop 1] with n hGpos hn1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hLq_pos : 0 < (L n : ℝ) / (q : ℝ) ^ n :=
        div_pos (Nat.cast_pos.mpr (hL_pos n)) (pow_pos hq_pos n)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (mul_pos hGpos hLq_pos) (hbounds n).1
      rw [Real.logb_mul (ne_of_gt hGpos) (ne_of_gt hLq_pos),
        Real.logb_div (ne_of_gt (Nat.cast_pos.mpr (hL_pos n))) (ne_of_gt (pow_pos hq_pos n)),
        Real.logb_pow] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (le_of_lt hn_pos))
      have h1 : (n : ℝ)⁻¹ * (Real.logb 2 (∑ y ∈ G n, (BM n).P y) +
          (Real.logb 2 (L n : ℝ) - (n : ℝ) * Real.logb 2 (q : ℝ))) =
          (n : ℝ)⁻¹ * Real.logb 2 (∑ y ∈ G n, (BM n).P y) +
          (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ) - Real.logb 2 (q : ℝ) := by
        field_simp [ne_of_gt hn_pos]; ring
      linarith
    have hlogG_tend : Filter.Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.logb 2 (∑ y ∈ G n, (BM n).P y))
        Filter.atTop (nhds 0) := by
      have hlog1 : Filter.Tendsto (fun n : ℕ => Real.logb 2 (∑ y ∈ G n, (BM n).P y))
          Filter.atTop (nhds 0) := by
        have hc : ContinuousAt (Real.logb 2) 1 := by
          unfold Real.logb
          exact (Real.continuousAt_log one_ne_zero).div_const _
        have hc' := hc.tendsto.comp hG_tend
        rw [Real.logb_one] at hc'
        exact hc'.congr (fun _ => rfl)
      have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.congr (fun n => one_div (n : ℝ))
      simpa using hinv.mul hlog1
    have hlow_t : Filter.Tendsto (fun n : ℕ => Real.logb 2 (q : ℝ) - (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ))
        Filter.atTop (nhds (Real.logb 2 (q : ℝ) - qEntropy q pstar)) :=
      tendsto_const_nhds.sub hL_tend
    have hup_t : Filter.Tendsto (fun n : ℕ => Real.logb 2 (q : ℝ) - (n : ℝ)⁻¹ * Real.logb 2 (L n : ℝ) -
        (n : ℝ)⁻¹ * Real.logb 2 (∑ y ∈ G n, (BM n).P y))
        Filter.atTop (nhds (Real.logb 2 (q : ℝ) - qEntropy q pstar)) := by
      simpa using hlow_t.sub hlogG_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hup_t hge_ev hle_ev
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun G hG_tend => ?_
    have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal
        (-(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n))))
        Filter.atTop (nhds (ENNReal.ofReal (subCapacityFormula q p))) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp (hG_lim G hG_tend)).congr (fun _ => rfl)
    rw [ht.liminf_eq]
  · let Guniv : ∀ n, Finset (BM n).Y := fun _ => Finset.univ
    have hGuniv_tend : Filter.Tendsto (fun n => ∑ y ∈ Guniv n, (BM n).P y) Filter.atTop (nhds 1) := by
      have : ∀ n, ∑ y ∈ Guniv n, (BM n).P y = 1 := fun n => (BM n).P_sum
      simp_rw [this]
      exact tendsto_const_nhds
    have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal
        (-(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (Guniv n))))
        Filter.atTop (nhds (ENNReal.ofReal (subCapacityFormula q p))) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp (hG_lim Guniv hGuniv_tend)).congr (fun _ => rfl)
    rw [← ht.liminf_eq]
    exact le_iSup₂ (f := fun (G : ∀ n, Finset (BM n).Y)
      (_ : Filter.Tendsto (fun n => ∑ y ∈ G n, (BM n).P y) Filter.atTop (nhds 1)) =>
      Filter.liminf (fun n : ℕ => ENNReal.ofReal
        (-(n : ℝ)⁻¹ * Real.logb 2 (maxInvMass (BM n) (E n) (hE n) (G n)))) Filter.atTop)
      Guniv hGuniv_tend

end InfoTheory.PaperProofs.WatermarkPacking
