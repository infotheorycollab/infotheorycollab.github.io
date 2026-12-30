import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SolvableNoisyConverse

/-!
# Theorem 1: Noisy Solvable-Group Quotient Switching MACs

Formalizes Theorem 1 (`thm:solvable-noisy`) of `mac-maximal-error-switching`:

* `solvableGroupSwitching_cl_max_eq_avg`: for any finite solvable group `G`, finite nonempty
  controller `S`, surjective homomorphisms `π_s : G →* H_s`, and arbitrary multiplicative noise
  distributions `P_{N_s}` on `H_s`,
  `cl C_max(W) = C_avg(W) = R_sw(c)` where `c_s = log₂ |H_s| - H(N_s)`.
* `solvableGroupSwitching_rayCapacity`: directional ray capacity formula
  `C_{max,ray}(W, α, β) = sSup { t ≥ 0 | ∃ Q ∈ P(S), t α ≤ a(Q) ∧ t β ≤ H(Q) }`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

section SolvableNoisyAchievability

variable {G S : Type*} [Group G] [Fintype G] [Group.IsSolvable G] [Fintype S] [Nonempty S] [DecidableEq S]
variable (H : S → Type*) [∀ s, Group (H s)] [∀ s, Fintype (H s)]

/-- Helper: product uniformity over `n` independent coordinates for random linear maps
    `B : Fin n → Fin k → V` under surjective `L_t : V →ₗ W_t`, bijections `φ_t : W_t ≃ W_t`,
    and shifts `n_t : W_t`: for any `v ≠ 0` and any `T : Finset (∀ t : Fin n, W t)`,
    `|{ B | (fun t => φ_t (L_t (∑ i, v i • B t i)) + n_t) ∈ T }| * ∏_t |W_t| = |T| * |Fin n → Fin k → V|`. -/
private lemma card_prod_linear_image_hit {p : ℕ} [Fact (Nat.Prime p)] {n k : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    (W : Fin n → Type*) [∀ t, AddCommGroup (W t)] [∀ t, Module (ZMod p) (W t)]
    [∀ t, Fintype (W t)] [∀ t, DecidableEq (W t)]
    (L : ∀ t : Fin n, V →ₗ[ZMod p] W t) (hL : ∀ t, Function.Surjective (L t))
    (φ : ∀ t : Fin n, W t ≃ W t) (shift : ∀ t : Fin n, W t)
    (v : Fin k → ZMod p) (hv : v ≠ 0) (T : Finset (∀ t : Fin n, W t)) :
    ((Finset.univ.filter (fun B : Fin n → Fin k → V =>
        (fun t : Fin n => φ t (L t (∑ i : Fin k, v i • B t i)) + shift t) ∈ T)).card : ℝ) *
      (∏ t : Fin n, (Fintype.card (W t) : ℝ)) =
    (T.card : ℝ) * (Fintype.card (Fin n → Fin k → V) : ℝ) := by
  classical
  -- Count per target tuple `w ∈ T`: the fiber factors across `t : Fin n`!
  have hsingle : ∀ w : (∀ t : Fin n, W t),
      ((Finset.univ.filter (fun B : Fin n → Fin k → V =>
        (fun t : Fin n => φ t (L t (∑ i : Fin k, v i • B t i)) + shift t) = w)).card : ℝ) *
      (∏ t : Fin n, (Fintype.card (W t) : ℝ)) = (Fintype.card (Fin n → Fin k → V) : ℝ) := by
    intro w
    have hfilt : (Finset.univ.filter (fun B : Fin n → Fin k → V =>
        (fun t : Fin n => φ t (L t (∑ i : Fin k, v i • B t i)) + shift t) = w)).card =
        ∏ t : Fin n, (Finset.univ.filter (fun b : Fin k → V =>
          φ t (L t (∑ i : Fin k, v i • b i)) + shift t = w t)).card := by
      let S_t (t : Fin n) : Finset (Fin k → V) :=
        Finset.univ.filter (fun b : Fin k → V => φ t (L t (∑ i : Fin k, v i • b i)) + shift t = w t)
      have heq : Finset.univ.filter (fun B : Fin n → Fin k → V =>
          (fun t : Fin n => φ t (L t (∑ i : Fin k, v i • B t i)) + shift t) = w) =
          Fintype.piFinset S_t := by
        ext B; simp [S_t, Fintype.mem_piFinset, funext_iff]
      rw [heq, Fintype.card_piFinset]
    rw [hfilt, Nat.cast_prod, ← Finset.prod_mul_distrib]
    have heach : ∀ t : Fin n,
        ((Finset.univ.filter (fun b : Fin k → V =>
          φ t (L t (∑ i : Fin k, v i • b i)) + shift t = w t)).card : ℝ) *
        (Fintype.card (W t) : ℝ) = (Fintype.card (Fin k → V) : ℝ) := by
      intro t
      have h1 := card_linear_image_hit (L t) (hL t) (φ t) (shift t) v hv ({w t} : Finset (W t))
      simpa using h1
    simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [Fintype.card_fun]
  have hpart : (Finset.univ.filter (fun B : Fin n → Fin k → V =>
      (fun t : Fin n => φ t (L t (∑ i : Fin k, v i • B t i)) + shift t) ∈ T)).card =
      ∑ w ∈ T, (Finset.univ.filter (fun B : Fin n → Fin k → V =>
        (fun t : Fin n => φ t (L t (∑ i : Fin k, v i • B t i)) + shift t) = w)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext B; simp
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro B h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun w _ => hsingle w, Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 1200000 in
/-- **Theorem 1 (Noisy Solvable-Group Quotient Switching Capacity):**
    If `G` is a finite solvable group, `π_s : G →* H_s` are surjective homomorphisms, and
    `P_{N_s}` are arbitrary probability distributions on `H_s`, then
    `cl C_max(W) = C_avg(W) = R_sw(c)` where `c_s = log₂ |H_s| - H(N_s)`. -/
theorem solvableGroupSwitching_cl_max_eq_avg
    (π : ∀ s : S, G →* H s) (hπ : ∀ s : S, Function.Surjective (π s))
    (P_N : ∀ s : S, ProbDist (H s)) :
    closure (macMaxErrorRegion (noisyGroupQuotientMAC H π P_N)) =
      switchingRegion (noisySwitchingRates H P_N) ∧
    macOperationalRegion (noisyGroupQuotientMAC H π P_N) =
      switchingRegion (noisySwitchingRates H P_N) := by
  classical
  set W := noisyGroupQuotientMAC H π P_N
  set c := noisySwitchingRates H P_N
  have hconv : macOperationalRegion W ⊆ switchingRegion c := noisyGroupQuotientMAC_converse H π P_N
  have hsub : closure (macMaxErrorRegion W) ⊆ macOperationalRegion W :=
    closure_macMaxErrorRegion_subset_macOperationalRegion W
  suffices hach_region : switchingRegion c ⊆ closure (macMaxErrorRegion W) by
    exact ⟨Set.Subset.antisymm (hsub.trans hconv) hach_region,
      Set.Subset.antisymm hconv (hach_region.trans hsub)⟩
  -- Obtain a characteristic elementary-abelian normal series for `G`
  obtain ⟨ser⟩ := exists_elemAbelianSeries G
  let σ : ∀ j : Fin ser.len, ser.layer j → ser.sub j.castSucc :=
    fun j => quotientSection ((ser.sub j.succ).subgroupOf (ser.sub j.castSucc))
  -- Transport normal series along `π s` for each `s : S`
  haveI (s : S) (j : Fin (ser.len + 1)) : (ser.mapSub (π s) j).Normal := ser.mapSub_normal (hπ s) j
  haveI (s : S) (j : Fin ser.len) :
      ((ser.mapSub (π s) j.succ).subgroupOf (ser.mapSub (π s) j.castSucc)).Normal :=
    Subgroup.normal_subgroupOf
  letI (s : S) (j : Fin ser.len) : CommGroup (ser.mapLayer (π s) j) :=
    ser.mapLayerCommGroup (hπ s) j
  letI (j : Fin ser.len) : Fact (Nat.Prime (ser.prime j)) := ⟨ser.hp j⟩
  letI (j : Fin ser.len) : Module (ZMod (ser.prime j)) (Additive (ser.layer j)) :=
    zmodModuleOfExpPrime (ser.prime j) (ser.layer_exp j)
  letI (s : S) (j : Fin ser.len) : Module (ZMod (ser.prime j)) (Additive (ser.mapLayer (π s) j)) :=
    zmodModuleOfExpPrime (ser.prime j) (ser.mapLayer_exp (hπ s) j)
  let τ (s : S) (j : Fin ser.len) : ser.mapLayer (π s) j → ser.mapSub (π s) j.castSucc :=
    quotientSection ((ser.mapSub (π s) j.succ).subgroupOf (ser.mapSub (π s) j.castSucc))
  -- Bijection `eH s : (∀ j : Fin ser.len, ser.mapLayer (π s) j) ≃ H s`
  let eH (s : S) : (∀ j : Fin ser.len, ser.mapLayer (π s) j) ≃ H s :=
    Equiv.ofBijective (seriesAssemble (ser.mapSub (π s)) (τ s))
      (seriesAssemble_bijective (ser.mapSub (π s)) (ser.mapSub_zero (hπ s))
        (ser.mapSub_last (π s)) (ser.mapSub_antitone (π s)) (fun _ => inferInstance)
        (τ s) (fun j v => mk_quotientSection _ v))
  -- Pullback noise distribution `Ndist s : ProbDist (∀ j : Fin ser.len, ser.mapLayer (π s) j)`
  let Ndist (s : S) : ProbDist (∀ j : Fin ser.len, ser.mapLayer (π s) j) :=
    { pmf := fun coords => (P_N s).pmf (eH s coords)
      nonneg := fun coords => (P_N s).nonneg _
      sum_one := by rw [Equiv.sum_comp (eH s)]; exact (P_N s).sum_one }
  have hNdist_ent : ∀ s : S, shannonEntropy (Ndist s) = shannonEntropy (P_N s) := by
    intro s; unfold shannonEntropy; exact Equiv.sum_comp (eH s) (fun z => negPLogP ((P_N s).pmf z))
  -- Conditional entropy `H_cond s j = H(N_{s,j} | N_{s,<j})` and chain rule
  let Hcond (s : S) (j : Fin ser.len) : ℝ := layerCondEntropy (Ndist s) j
  have hchain : ∀ s : S, (∑ j : Fin ser.len, Hcond s j = shannonEntropy (P_N s)) ∧
      (∀ j : Fin ser.len, Hcond s j ≤ Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ)) := by
    intro s
    have h := series_condEntropy_chain_rule (Ndist s)
    rw [hNdist_ent s] at h
    exact h
  -- Uniform variance bound `V_max` for `-log₂ P(N_{s,j} | N_{s,<j})` across all `s : S, j : Fin ser.len`
  let Zsurp (s : S) (j : Fin ser.len) (coords : ∀ m : Fin ser.len, ser.mapLayer (π s) m) : ℝ :=
    let p := layerCondProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) (coords j)
    if p = 0 then 0 else -log2 p
  have hZsurp_mean : ∀ s j, ∑ coords, (Ndist s).pmf coords * Zsurp s j coords = Hcond s j := by
    intro s j
    unfold Hcond layerCondEntropy Zsurp
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun coords _ => ?_
    dsimp only; split_ifs <;> ring
  let Vmax : ℝ := 1 + ∑ s : S, ∑ j : Fin ser.len,
    ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s) m),
      (Ndist s).pmf coords * (Zsurp s j coords - Hcond s j) ^ 2
  have hVmax_pos : 0 < Vmax := by
    have hnn : 0 ≤ ∑ s : S, ∑ j : Fin ser.len,
        ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s) m),
          (Ndist s).pmf coords * (Zsurp s j coords - Hcond s j) ^ 2 :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun coords _ => mul_nonneg ((Ndist s).nonneg _) (sq_nonneg _)
    dsimp only [Vmax]; linarith
  have hVmax_ge : ∀ s j,
      ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s) m),
        (Ndist s).pmf coords * (Zsurp s j coords - Hcond s j) ^ 2 ≤ Vmax := by
    intro s j
    have h1 : ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s) m),
          (Ndist s).pmf coords * (Zsurp s j coords - Hcond s j) ^ 2 ≤
        ∑ j' : Fin ser.len, ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s) m),
          (Ndist s).pmf coords * (Zsurp s j' coords - Hcond s j') ^ 2 :=
      Finset.single_le_sum
        (f := fun j' : Fin ser.len => ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s) m),
          (Ndist s).pmf coords * (Zsurp s j' coords - Hcond s j') ^ 2)
        (fun j' _ => Finset.sum_nonneg fun coords _ =>
          mul_nonneg ((Ndist s).nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin ser.len, ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s) m),
          (Ndist s).pmf coords * (Zsurp s j' coords - Hcond s j') ^ 2 ≤
        ∑ s' : S, ∑ j' : Fin ser.len, ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s') m),
          (Ndist s').pmf coords * (Zsurp s' j' coords - Hcond s' j') ^ 2 :=
      Finset.single_le_sum
        (f := fun s' : S => ∑ j' : Fin ser.len, ∑ coords : (∀ m : Fin ser.len, ser.mapLayer (π s') m),
          (Ndist s').pmf coords * (Zsurp s' j' coords - Hcond s' j') ^ 2)
        (fun s' _ => Finset.sum_nonneg fun j' _ =>
          Finset.sum_nonneg fun coords _ => mul_nonneg ((Ndist s').nonneg _) (sq_nonneg _)) (Finset.mem_univ s)
    dsimp only [Vmax]; linarith
  -- Layer rates `aLayer j Q = ∑_s Q(s) * (log₂ |V_{s,j}| - H_cond s j) ≥ 0`
  let aLayer (j : Fin ser.len) (Q : ProbDist S) : ℝ :=
    ∑ s : S, Q.pmf s * (Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ) - Hcond s j)
  have haLayer_nn : ∀ j Q, 0 ≤ aLayer j Q := fun j Q =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Q.nonneg s) (sub_nonneg.mpr ((hchain s).2 j))
  have hsum_aLayer : ∀ Q : ProbDist S, ∑ j : Fin ser.len, aLayer j Q = expectedRate c Q := by
    intro Q
    unfold aLayer expectedRate c noisySwitchingRates
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, (hchain s).1]
    congr 2
    have hcard_H : ∏ j : Fin ser.len, Fintype.card (ser.mapLayer (π s) j) = Fintype.card (H s) := by
      simpa [Fintype.card_pi] using Fintype.card_congr (eH s)
    rw [← Real.logb_prod (b := 2) Finset.univ (fun j => (Fintype.card (ser.mapLayer (π s) j) : ℝ))
      (fun j _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
    congr 1; exact_mod_cast hcard_H
  -- Prove strict interior achievability for any `Q : ProbDist S`
  have hach_strict : ∀ (Q : ProbDist S) (R₁ R₂ : ℝ),
      0 ≤ R₁ → 0 ≤ R₂ →
      (R₁ = 0 ∨ R₁ < expectedRate c Q) →
      (R₂ = 0 ∨ R₂ < shannonEntropy Q) →
      IsMacMaxErrorAchievable W R₁ R₂ := by
    intro Q R₁ R₂ hR₁0 hR₂0 hR₁ hR₂
    let Jpos : Finset (Fin ser.len) := Finset.univ.filter (fun j => 0 < aLayer j Q)
    have hsum_Jpos : ∑ j ∈ Jpos, aLayer j Q = expectedRate c Q := by
      rw [← hsum_aLayer Q]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj (haLayer_nn j Q)
    set Δ := if R₁ = 0 then (1 : ℝ) else expectedRate c Q - R₁
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]; split_ifs with h0
      · norm_num
      · rcases hR₁ with h | hlt; exact (h0 h).elim; linarith
    let δj (j : Fin ser.len) : ℝ := min (aLayer j Q / 2) (Δ / (2 * max 1 (Jpos.card : ℝ)))
    let ηj (j : Fin ser.len) : ℝ := δj j / 8
    have hδj_pos : ∀ j ∈ Jpos, 0 < δj j := fun j hj =>
      lt_min (half_pos (Finset.mem_filter.mp hj).2) (div_pos hΔ_pos (by positivity))
    let δmin : ℝ := if h : Jpos.Nonempty then Jpos.inf' h δj else 1
    have hδmin_pos : 0 < δmin := by
      dsimp only [δmin]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr hδj_pos
      · norm_num
    set ηmin := δmin / 8
    have hηmin_pos : 0 < ηmin := by dsimp only [ηmin]; positivity
    -- Uniform bound on per-state layer capacity `log₂ |V_{s,j}| - H_cond s j ≤ logG`
    set logG : ℝ := max 1 (Real.logb 2 (Fintype.card G : ℝ))
    have hlogG_pos : 0 < logG := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hper_le : ∀ s j, Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ) - Hcond s j ≤ logG := by
      intro s j
      have hH_nn : 0 ≤ Hcond s j := by
        unfold Hcond layerCondEntropy
        rw [neg_nonneg]
        refine Finset.sum_nonpos fun coords _ => ?_
        dsimp only; split_ifs with h0
        · exact le_rfl
        · have hp_le1 : layerCondProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) (coords j) ≤ 1 := by
            unfold layerCondProb
            by_cases hpre : layerPrefixProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) = 0
            · rw [hpre, div_zero]; exact zero_le_one
            · have hpre_pos : 0 < layerPrefixProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) :=
                lt_of_le_of_ne (Finset.sum_nonneg fun x _ => by split_ifs; exact (Ndist s).nonneg x; exact le_rfl) (Ne.symm hpre)
              exact (div_le_one hpre_pos).mpr (layerJointProb_le_layerPrefixProb _ _ _ _)
          have hp_pos : 0 < layerCondProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) (coords j) :=
            lt_of_le_of_ne (div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs; exact (Ndist s).nonneg x; exact le_rfl)
              (Finset.sum_nonneg fun x _ => by split_ifs; exact (Ndist s).nonneg x; exact le_rfl)) (Ne.symm h0)
          have hlog_le0 : log2 (layerCondProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) (coords j)) ≤ 0 := by
            unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp_pos.le hp_le1) (Real.log_pos (by norm_num)).le
          exact mul_nonpos_of_nonneg_of_nonpos ((Ndist s).nonneg _) hlog_le0
      have hcard_le : Fintype.card (ser.mapLayer (π s) j) ≤ Fintype.card G := by
        have h1 : Fintype.card (ser.mapLayer (π s) j) ≤ Fintype.card (ser.layer j) :=
          Fintype.card_le_of_surjective _ (ser.layerMap_surjective (hπ s) j)
        have h2 : Fintype.card (ser.layer j) ≤ Fintype.card G := by
          have hbij := seriesAssemble_bijective ser.sub ser.sub_zero ser.sub_last ser.antitone
            (fun i => ser.layerNormal i) σ (fun i v => mk_quotientSection _ v)
          have hc : ∏ i : Fin ser.len, Fintype.card (ser.layer i) = Fintype.card G := by
            simpa [Fintype.card_pi] using Fintype.card_of_bijective hbij
          rw [← hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => Fintype.card_pos)
        exact h1.trans h2
      have hlog_le : Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ) ≤ logG :=
        (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast hcard_le)).trans
          (le_max_right 1 _)
      linarith
    set δtype := δmin / (8 * (Fintype.card S : ℝ) * logG)
    have hδtype_pos : 0 < δtype := div_pos hδmin_pos (by
      have hS : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos; positivity)
    obtain ⟨N_type, hN_type⟩ := eventually_typeClass_approx_and_size Q hδtype_pos hR₂0 hR₂
    refine ⟨hR₁0, hR₂0, fun ε hε => ?_⟩
    -- Choose `N_cheb`, `N_pack`, `N_u1`
    set Jmax := max 1 (Jpos.card : ℝ)
    have hJmax_pos : 0 < Jmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨N_cheb, hN_cheb⟩ := exists_nat_gt (4 * Jmax * Vmax / (ε * ηmin ^ 2))
    obtain ⟨N_pack, hN_pack⟩ := exists_nat_gt
      ((4 / δmin) * max 0 (Real.logb 2 (4 * Jmax / ε)))
    obtain ⟨N_u1, hN_u1⟩ := exists_nat_gt (2 * Real.logb 2 (Fintype.card G : ℝ) / Δ)
    refine ⟨max (max (max N_type 1) N_cheb) (max N_pack N_u1), fun n hn => ?_⟩
    dsimp only
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)))
    have hn_type : N_type ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hn_cheb : N_cheb ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hn_pack : N_pack ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_u1 : N_u1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    obtain ⟨Qn, hQn_mem, hQn_approx, hT_ne, hT_size⟩ := hN_type n hn_pos hn_type
    set T := typeClass hn_pos Qn
    let kj (j : Fin ser.len) : ℕ :=
      if R₁ = 0 ∨ j ∉ Jpos then 0
      else Nat.floor ((n : ℝ) * (aLayer j Q - δj j / 2) / Real.logb 2 (ser.prime j : ℝ))
    let Ω := ∀ (j : Fin ser.len), Fin n → Fin (kj j) → Additive (ser.layer j)
    let U := ∀ (j : Fin ser.len), Fin (kj j) → ZMod (ser.prime j)
    let encCoord (B : Ω) (u : U) (t : Fin n) (j : Fin ser.len) : ser.layer j :=
      Additive.toMul (∑ i : Fin (kj j), u j i • B j t i)
    let encU (B : Ω) (u : U) (t : Fin n) : G := seriesAssemble ser.sub σ (encCoord B u t)
    -- Conditional noise typical set `Typ s_seq j n_pre`
    let Typ (s_seq : Fin n → S) (j : Fin ser.len)
        (n_pre : ∀ t : Fin n, ∀ i : Fin j.val, ser.mapLayer (π (s_seq t)) ⟨i.val, lt_trans i.isLt j.isLt⟩) :
        Finset (∀ t : Fin n, ser.mapLayer (π (s_seq t)) j) :=
      Finset.univ.filter fun n_cur =>
        (2 : ℝ) ^ (-(∑ t : Fin n, Hcond (s_seq t) j) - (n : ℝ) * ηj j) ≤
          ∏ t : Fin n, layerCondProb (Ndist (s_seq t)) j (n_pre t) (n_cur t)
    -- Uniform cardinality bound on `Typ` whenever `∀ t, 0 < layerPrefixProb ...`
    have hTyp_card : ∀ (s_seq : Fin n → S) (j : Fin ser.len)
        (n_pre : ∀ t : Fin n, ∀ i : Fin j.val, ser.mapLayer (π (s_seq t)) ⟨i.val, lt_trans i.isLt j.isLt⟩),
        (∀ t : Fin n, 0 < layerPrefixProb (Ndist (s_seq t)) j (n_pre t)) →
        ((Typ s_seq j n_pre).card : ℝ) ≤ (2 : ℝ) ^ ((∑ t : Fin n, Hcond (s_seq t) j) + (n : ℝ) * ηj j) := by
      intro s_seq j n_pre hpre_pos
      have hsum1 : ∑ n_cur : (∀ t : Fin n, ser.mapLayer (π (s_seq t)) j),
          ∏ t : Fin n, layerCondProb (Ndist (s_seq t)) j (n_pre t) (n_cur t) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun t _ => sum_layerCondProb_eq_one (Ndist (s_seq t)) j (n_pre t) (hpre_pos t)
      have hlow : ((Typ s_seq j n_pre).card : ℝ) *
          (2 : ℝ) ^ (-(∑ t : Fin n, Hcond (s_seq t) j) - (n : ℝ) * ηj j) ≤ 1 := by
        rw [← hsum1]
        calc ((Typ s_seq j n_pre).card : ℝ) *
              (2 : ℝ) ^ (-(∑ t : Fin n, Hcond (s_seq t) j) - (n : ℝ) * ηj j)
            = ∑ _n_cur ∈ Typ s_seq j n_pre,
                (2 : ℝ) ^ (-(∑ t : Fin n, Hcond (s_seq t) j) - (n : ℝ) * ηj j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n_cur ∈ Typ s_seq j n_pre,
                ∏ t : Fin n, layerCondProb (Ndist (s_seq t)) j (n_pre t) (n_cur t) :=
              Finset.sum_le_sum fun n_cur hn_cur => (Finset.mem_filter.mp hn_cur).2
          _ ≤ ∑ n_cur : (∀ t : Fin n, ser.mapLayer (π (s_seq t)) j),
                ∏ t : Fin n, layerCondProb (Ndist (s_seq t)) j (n_pre t) (n_cur t) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n_cur _ _ =>
                Finset.prod_nonneg fun t _ => div_nonneg
                  (Finset.sum_nonneg fun x _ => by split_ifs; exact (Ndist _).nonneg x; exact le_rfl)
                  (hpre_pos t).le
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((∑ t : Fin n, Hcond (s_seq t) j) + (n : ℝ) * ηj j) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlow hpos.le
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(∑ t : Fin n, Hcond (s_seq t) j) - (n : ℝ) * ηj j +
          ((∑ t : Fin n, Hcond (s_seq t) j) + (n : ℝ) * ηj j) = 0 by ring,
        Real.rpow_zero, mul_one, one_mul] at hmul
      exact hmul
    -- Oracle noise failure event `Ebad B s_seq n_coords` (completely independent of `u : U`!)
    let preOf (s_seq : Fin n → S) (n_coords : ∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m)
        (j : Fin ser.len) :
        ∀ t : Fin n, ∀ i : Fin j.val, ser.mapLayer (π (s_seq t)) ⟨i.val, lt_trans i.isLt j.isLt⟩ :=
      fun t i => n_coords t ⟨i.val, lt_trans i.isLt j.isLt⟩
    let Ebad (B : Ω) (s_seq : Fin n → S)
        (n_coords : ∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m) : Prop :=
      ∃ j : Fin ser.len, 0 < kj j ∧
        ((fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j) ∨
         ∃ v : Fin (kj j) → ZMod (ser.prime j), v ≠ 0 ∧
           (fun t =>
             (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
               (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
             n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j))
    let β (B : Ω) (s_seq : Fin n → S) : ℝ :=
      ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
        if Ebad B s_seq n_coords then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0
    -- Bound average of `β B s_seq` over `B : Ω` for every `s_seq ∈ T`:
    have havg : ∀ s_seq ∈ T, (∑ B : Ω, β B s_seq) ≤ (Fintype.card Ω : ℝ) * (ε / 2) := by
      intro s_seq hs_seq
      -- Union bound over `j : Fin ser.len` of event (i) + event (ii)
      have hβ_le : ∀ B : Ω, β B s_seq ≤
          ∑ j : Fin ser.len, if 0 < kj j then
            (∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
              if (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
              then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) +
            (∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
              ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
                if (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                  n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
                then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0)
          else 0 := by
        intro B
        unfold β
        have hswap : (∑ j : Fin ser.len, if 0 < kj j then
            (∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
              if (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
              then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) +
            (∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
              ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
                if (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                  n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
                then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0)
          else 0) =
          ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
            ∑ j : Fin ser.len, if 0 < kj j then
              (if (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
               then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) +
              (∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
                if (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                  n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
                then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0)
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
          · simp
        rw [hswap]
        refine Finset.sum_le_sum fun n_coords _ => ?_
        have hP_nn : 0 ≤ ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) :=
          Finset.prod_nonneg fun t _ => (Ndist _).nonneg _
        split_ifs with hbad
        · obtain ⟨j₀, hkj₀, hcases⟩ := hbad
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun j : Fin ser.len => if 0 < kj j then
              (if (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
               then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) +
              (∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
                if (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                  n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
                then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0)
            else 0)
            (fun j _ => by
              by_cases hkj : 0 < kj j
              · simp only [hkj, ↓reduceIte]
                exact add_nonneg (by split_ifs <;> first | exact le_rfl | exact hP_nn)
                  (Finset.sum_nonneg fun v _ => by split_ifs <;> first | exact le_rfl | exact hP_nn)
              · simp only [hkj, ↓reduceIte]; exact le_rfl)
            (Finset.mem_univ j₀))
          simp only [hkj₀, ↓reduceIte]
          rcases hcases with hnotT | ⟨v₀, hv₀, hv₀T⟩
          · rw [if_pos hnotT]
            have hnn2 : 0 ≤ ∑ v ∈ (Finset.univ : Finset (Fin (kj j₀) → ZMod (ser.prime j₀))).filter (· ≠ 0),
                if (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j₀.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j₀ (Additive.toMul (∑ i : Fin (kj j₀), v i • B j₀ t i))) *
                  n_coords t j₀) ∈ Typ s_seq j₀ (preOf s_seq n_coords j₀)
                then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0 :=
              Finset.sum_nonneg fun v _ => by split_ifs <;> first | exact le_rfl | exact hP_nn
            linarith
          · have h1 : ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) ≤
                ∑ v ∈ (Finset.univ : Finset (Fin (kj j₀) → ZMod (ser.prime j₀))).filter (· ≠ 0),
                  if (fun t =>
                    (ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j₀.val)).symm
                      (ser.layerMap (hπ (s_seq t)) j₀ (Additive.toMul (∑ i : Fin (kj j₀), v i • B j₀ t i))) *
                    n_coords t j₀) ∈ Typ s_seq j₀ (preOf s_seq n_coords j₀)
                  then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0 := by
              have hv_mem : v₀ ∈ (Finset.univ : Finset (Fin (kj j₀) → ZMod (ser.prime j₀))).filter (· ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩
              have := Finset.single_le_sum
                (s := (Finset.univ : Finset (Fin (kj j₀) → ZMod (ser.prime j₀))).filter (· ≠ 0))
                (f := fun v : Fin (kj j₀) → ZMod (ser.prime j₀) =>
                  if (fun t =>
                    (ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j₀.val)).symm
                      (ser.layerMap (hπ (s_seq t)) j₀ (Additive.toMul (∑ i : Fin (kj j₀), v i • B j₀ t i))) *
                    n_coords t j₀) ∈ Typ s_seq j₀ (preOf s_seq n_coords j₀)
                  then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0)
                (fun v _ => by split_ifs <;> first | exact le_rfl | exact hP_nn)
                hv_mem
              rw [if_pos hv₀T] at this
              exact this
            have hnn1 : 0 ≤ if (fun t => n_coords t j₀) ∉ Typ s_seq j₀ (preOf s_seq n_coords j₀)
                then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0 := by
              split_ifs <;> first | exact le_rfl | exact hP_nn
            linarith
        · exact Finset.sum_nonneg fun j _ => by
            by_cases hkj : 0 < kj j
            · simp only [hkj, ↓reduceIte]
              exact add_nonneg (by split_ifs <;> first | exact le_rfl | exact hP_nn)
                (Finset.sum_nonneg fun v _ => by split_ifs <;> first | exact le_rfl | exact hP_nn)
            · simp only [hkj, ↓reduceIte]; exact le_rfl
      -- Bound part (i) via `prod_chebyshev_upper_tail`
      have hpart1 : ∀ j : Fin ser.len, 0 < kj j →
          (∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
            if (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
            then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) ≤
          Vmax / ((n : ℝ) * (ηj j) ^ 2) := by
        intro j hkj
        have hj_pos : j ∈ Jpos := by
          by_contra hnot
          have : kj j = 0 := by simp [kj, hnot]
          omega
        have hηj_pos : 0 < ηj j := div_pos (hδj_pos j hj_pos) (by norm_num)
        have hcheb := prod_chebyshev_upper_tail hn_pos
          (fun t => Ndist (s_seq t)) (fun t => Zsurp (s_seq t) j)
          (fun t => by rw [hZsurp_mean]; exact hVmax_ge (s_seq t) j) hηj_pos
        simp_rw [hZsurp_mean] at hcheb
        refine le_trans ?_ hcheb
        refine Finset.sum_le_sum fun n_coords _ => ?_
        have hP_nn : 0 ≤ ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) :=
          Finset.prod_nonneg fun t _ => (Ndist _).nonneg _
        by_cases hP0 : (∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t)) = 0
        · simp [hP0]
        · have hPt_pos : ∀ t : Fin n, 0 < (Ndist (s_seq t)).pmf (n_coords t) := by
            intro t
            refine lt_of_le_of_ne ((Ndist _).nonneg _) fun h0 => hP0 ?_
            exact Finset.prod_eq_zero (Finset.mem_univ t) h0.symm
          have hcond_pos : ∀ t : Fin n,
              0 < layerCondProb (Ndist (s_seq t)) j (preOf s_seq n_coords j t) (n_coords t j) := by
            intro t
            unfold layerCondProb
            have hjp := layerJointProb_pos_of_pmf_pos (Ndist (s_seq t)) j (n_coords t) (hPt_pos t)
            have hpp := lt_of_lt_of_le hjp (layerJointProb_le_layerPrefixProb _ _ _ _)
            exact div_pos hjp hpp
          by_cases hnotT : (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
          · rw [if_pos hnotT]
            by_cases hgt : (∑ t : Fin n, Hcond (s_seq t) j) + (n : ℝ) * ηj j <
                ∑ t : Fin n, Zsurp (s_seq t) j (n_coords t)
            · rw [if_pos hgt]
            · exfalso; apply hnotT
              simp only [Typ, Finset.mem_filter, Finset.mem_univ, true_and]
              push Not at hgt
              -- `∑_t (-log₂ p_t) ≤ ∑_t H_t + n η_j` ↔ `∏_t p_t ≥ 2^(-∑_t H_t - n η_j)`
              have hsum_Z : ∑ t : Fin n, Zsurp (s_seq t) j (n_coords t) =
                  -Real.logb 2 (∏ t : Fin n, layerCondProb (Ndist (s_seq t)) j (preOf s_seq n_coords j t) (n_coords t j)) := by
                rw [Real.logb_prod (b := 2) Finset.univ
                    (fun t => layerCondProb (Ndist (s_seq t)) j (preOf s_seq n_coords j t) (n_coords t j))
                    (fun t _ => (hcond_pos t).ne'), ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                simp [Zsurp, preOf, (hcond_pos t).ne', log2, Real.logb]
              rw [hsum_Z] at hgt
              have hlog_ge : -(∑ t : Fin n, Hcond (s_seq t) j) - (n : ℝ) * ηj j ≤
                  Real.logb 2 (∏ t : Fin n, layerCondProb (Ndist (s_seq t)) j (preOf s_seq n_coords j t) (n_coords t j)) := by
                linarith
              have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ge
              rwa [Real.rpow_logb (by norm_num) (by norm_num)
                (Finset.prod_pos fun t _ => hcond_pos t)] at hpow
          · rw [if_neg hnotT]
            split_ifs <;> first | exact le_rfl | exact hP_nn
      -- Bound part (ii) averaged over `B : Ω` via `card_prod_linear_image_hit`
      have hpart2 : ∀ (j : Fin ser.len) (v : Fin (kj j) → ZMod (ser.prime j)), 0 < kj j → v ≠ 0 →
          (∑ B : Ω, ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
            if (fun t =>
              (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
              n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
            then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) ≤
          (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * aLayer j Qn) + (n : ℝ) * ηj j) := by
        intro j v hkj hv
        rw [Finset.sum_comm]
        -- For each `n_coords` with positive probability, count `B : Ω` hitting `Typ`
        have heach_n : ∀ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
            (∑ B : Ω,
              if (fun t =>
                (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                  (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
              then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) ≤
            (∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t)) *
              ((Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * aLayer j Qn) + (n : ℝ) * ηj j)) := by
          intro n_coords
          by_cases hP0 : (∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t)) = 0
          · simp [hP0]
          · have hPt_pos : ∀ t : Fin n, 0 < (Ndist (s_seq t)).pmf (n_coords t) := fun t =>
              lt_of_le_of_ne ((Ndist _).nonneg _) fun h0 => hP0 (Finset.prod_eq_zero (Finset.mem_univ t) h0.symm)
            have hpre_pos : ∀ t : Fin n, 0 < layerPrefixProb (Ndist (s_seq t)) j (preOf s_seq n_coords j t) :=
              fun t => lt_of_lt_of_le (layerJointProb_pos_of_pmf_pos _ j _ (hPt_pos t))
                (layerJointProb_le_layerPrefixProb _ _ _ _)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun t _ => (Ndist _).nonneg _)
            -- Split `Ω` into layer `j` and all other layers `j' ≠ j`, then apply `card_prod_linear_image_hit`!
            let splitΩ : Ω ≃ (Fin n → Fin (kj j) → Additive (ser.layer j)) ×
                (∀ j' : { j' : Fin ser.len // j' ≠ j }, Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1)) :=
              { toFun := fun B => (B j, fun j' => B j'.1)
                invFun := fun p j' => if h : j' = j then h ▸ p.1 else p.2 ⟨j', h⟩
                left_inv := fun B => by
                  funext j'
                  by_cases h : j' = j
                  · subst h; simp
                  · simp [h]
                right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun j' => by simp [j'.2]) }
            let T_add : Finset (∀ t : Fin n, Additive (ser.mapLayer (π (s_seq t)) j)) :=
              (Typ s_seq j (preOf s_seq n_coords j)).map
                ⟨fun f t => Additive.ofMul (f t), fun a b h => funext fun t =>
                  Additive.ofMul.injective (congrFun h t)⟩
            let L_t (t : Fin n) := zmodLinearMapOfMonoidHom (ser.prime j) (ser.layer_exp j)
              (ser.mapLayer_exp (hπ (s_seq t)) j) (ser.layerMap (hπ (s_seq t)) j)
            have hL_surj : ∀ t : Fin n, Function.Surjective (L_t t) := fun t y => by
              obtain ⟨a, ha⟩ := ser.layerMap_surjective (hπ (s_seq t)) j (Additive.toMul y)
              exact ⟨Additive.ofMul a, by change Additive.ofMul (ser.layerMap (hπ (s_seq t)) j a) = y; rw [ha]; rfl⟩
            let φ_t (t : Fin n) : Additive (ser.mapLayer (π (s_seq t)) j) ≃
                Additive (ser.mapLayer (π (s_seq t)) j) :=
              Additive.ofMul.symm.trans ((ser.conjAut (hπ (s_seq t)) j
                (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm.toEquiv.trans Additive.ofMul)
            let shift_t (t : Fin n) : Additive (ser.mapLayer (π (s_seq t)) j) :=
              Additive.ofMul (n_coords t j)
            have hhit := card_prod_linear_image_hit (fun t => Additive (ser.mapLayer (π (s_seq t)) j))
              L_t hL_surj φ_t shift_t v hv T_add
            have hcard_filt : (Finset.univ.filter (fun B : Ω =>
                (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                  n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j))).card =
                (Finset.univ.filter (fun Bj : Fin n → Fin (kj j) → Additive (ser.layer j) =>
                  (fun t : Fin n => φ_t t (L_t t (∑ i : Fin (kj j), v i • Bj t i)) + shift_t t) ∈ T_add)).card *
                Fintype.card (∀ j' : { j' : Fin ser.len // j' ≠ j },
                  Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1)) := by
              have hbij : Fintype.card (Finset.univ.filter (fun B : Ω =>
                  (fun t =>
                    (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                      (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                    n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j))) =
                  Fintype.card ((Finset.univ.filter (fun Bj : Fin n → Fin (kj j) → Additive (ser.layer j) =>
                    (fun t : Fin n => φ_t t (L_t t (∑ i : Fin (kj j), v i • Bj t i)) + shift_t t) ∈ T_add)) ×
                  (∀ j' : { j' : Fin ser.len // j' ≠ j },
                    Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1))) := by
                refine Fintype.card_congr
                  { toFun := fun ⟨B, hB⟩ =>
                      (⟨B j, by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T_add, Finset.mem_map,
                          Function.Embedding.coeFn_mk] at hB ⊢
                        exact ⟨_, hB, rfl⟩⟩,
                       fun j' => B j'.1)
                    invFun := fun ⟨⟨Bj, hBj⟩, rest⟩ =>
                      ⟨splitΩ.symm (Bj, rest), by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T_add, Finset.mem_map,
                          Function.Embedding.coeFn_mk] at hBj
                        obtain ⟨f, hf, hfeq⟩ := hBj
                        have hEq : (fun t =>
                            (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                              (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • Bj t i))) *
                            n_coords t j) = f := funext fun t =>
                          Additive.ofMul.injective (congrFun hfeq t).symm
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitΩ,
                          Equiv.coe_fn_symm_mk, ↓reduceDIte]
                        rwa [hEq]⟩
                    left_inv := fun ⟨B, _⟩ => by
                      apply Subtype.ext; funext j'
                      simp only [splitΩ, Equiv.coe_fn_symm_mk]
                      by_cases h : j' = j
                      · subst h; simp
                      · simp [h]
                    right_inv := fun ⟨⟨Bj, _⟩, rest⟩ =>
                      Prod.ext (Subtype.ext (by simp [splitΩ])) (funext fun j' => by simp [splitΩ, j'.2]) }
              rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe] at hbij
              exact hbij
            have hcard_Ω : (Fintype.card Ω : ℝ) =
                (Fintype.card (Fin n → Fin (kj j) → Additive (ser.layer j)) : ℝ) *
                (Fintype.card (∀ j' : { j' : Fin ser.len // j' ≠ j },
                  Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1)) : ℝ) := by
              have hc := Fintype.card_congr splitΩ; rw [Fintype.card_prod] at hc; exact_mod_cast hc
            -- Combine `hcard_filt`, `hhit`, and `hTyp_card`
            have hW_pos : (0 : ℝ) < ∏ t : Fin n, (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ) :=
              Finset.prod_pos fun t _ => Nat.cast_pos.mpr Fintype.card_pos
            have hTadd_card : (T_add.card : ℝ) = ((Typ s_seq j (preOf s_seq n_coords j)).card : ℝ) := by
              simp [T_add]
            have hW_card_eq : ∀ t : Fin n,
                (Fintype.card (Additive (ser.mapLayer (π (s_seq t)) j)) : ℝ) =
                (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ) := fun t => by
              exact_mod_cast Fintype.card_congr Additive.toMul
            simp_rw [hW_card_eq] at hhit
            have hratio : ((Finset.univ.filter (fun B : Ω =>
                (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                  n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j))).card : ℝ) =
                (Fintype.card Ω : ℝ) * (((Typ s_seq j (preOf s_seq n_coords j)).card : ℝ) /
                  ∏ t : Fin n, (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ)) := by
              rw [hcard_filt, Nat.cast_mul, hcard_Ω]
              have h1 : ((Finset.univ.filter (fun Bj : Fin n → Fin (kj j) → Additive (ser.layer j) =>
                  (fun t : Fin n => φ_t t (L_t t (∑ i : Fin (kj j), v i • Bj t i)) + shift_t t) ∈ T_add)).card : ℝ) =
                  (T_add.card : ℝ) * (Fintype.card (Fin n → Fin (kj j) → Additive (ser.layer j)) : ℝ) /
                  ∏ t : Fin n, (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ) := by
                rw [eq_div_iff hW_pos.ne']; exact hhit
              rw [h1, hTadd_card]; ring
            rw [hratio]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            -- `|Typ| / ∏_t |V_{s_t,j}| ≤ 2^(∑ H + n η_j) / ∏_t |V_{s_t,j}| = 2^(-n aLayer j Qn + n η_j)`
            have hTyp_ub := hTyp_card s_seq j (preOf s_seq n_coords j) hpre_pos
            have hprod_log : Real.logb 2 (∏ t : Fin n, (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ)) -
                ∑ t : Fin n, Hcond (s_seq t) j = (n : ℝ) * aLayer j Qn := by
              rw [Real.logb_prod (b := 2) Finset.univ
                  (fun t => (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ))
                  (fun t _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
                ← Finset.sum_sub_distrib]
              have hemp : empiricalType hn_pos s_seq = Qn := (Finset.mem_filter.mp hs_seq).2
              have hpart : (Finset.univ : Finset (Fin n)) =
                  Finset.univ.biUnion (fun s : S => Finset.univ.filter (fun t : Fin n => s_seq t = s)) := by
                ext t; simp
              rw [hpart, Finset.sum_biUnion]
              · unfold aLayer; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin n => s_seq t = s),
                    (Real.logb 2 (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ) - Hcond (s_seq t) j) =
                    ∑ _t ∈ Finset.univ.filter (fun t : Fin n => s_seq t = s),
                      (Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ) - Hcond s j) :=
                  Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
                rw [hcongr, Finset.sum_const, nsmul_eq_mul]
                have hQn_s : Qn.pmf s = (typeCount s_seq s : ℝ) / (n : ℝ) := by rw [← hemp]; rfl
                rw [hQn_s, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]
                unfold typeCount
                congr 2
                exact Finset.card_bij (fun t _ => t) (fun t ht => by simpa using ht)
                  (fun _ _ _ _ h => h) (fun t ht => ⟨t, by simpa using ht, rfl⟩)
              · intro s₁ _ s₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]; intro t h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [div_le_iff₀ hW_pos]
            refine hTyp_ub.trans_eq ?_
            have hW_pow : (∏ t : Fin n, (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ)) =
                (2 : ℝ) ^ Real.logb 2 (∏ t : Fin n, (Fintype.card (ser.mapLayer (π (s_seq t)) j) : ℝ)) :=
              (Real.rpow_logb (by norm_num) (by norm_num) hW_pos).symm
            rw [hW_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; linarith
        refine (Finset.sum_le_sum fun n_coords _ => heach_n n_coords).trans ?_
        rw [← Finset.sum_mul]
        have hsum_P1 : ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
            ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) = 1 := by
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun t _ => (Ndist (s_seq t)).sum_one
        rw [hsum_P1, one_mul]
      -- Assemble `∑ B, β B s_seq ≤ |Ω| * (ε / 2)`
      calc ∑ B : Ω, β B s_seq
          ≤ ∑ B : Ω, ∑ j : Fin ser.len, if 0 < kj j then
              (∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
                if (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
                then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) +
              (∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
                ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
                  if (fun t =>
                    (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                      (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                    n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
                  then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0)
            else 0 := Finset.sum_le_sum fun B _ => hβ_le B
        _ = ∑ j : Fin ser.len, if 0 < kj j then
              (Fintype.card Ω : ℝ) *
                (∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
                  if (fun t => n_coords t j) ∉ Typ s_seq j (preOf s_seq n_coords j)
                  then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) +
              ∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
                ∑ B : Ω, ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
                  if (fun t =>
                    (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                      (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                    n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
                  then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0
            else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              congr 1; rw [Finset.sum_comm]
            · simp
        _ ≤ ∑ j : Fin ser.len, if j ∈ Jpos then
              (Fintype.card Ω : ℝ) * (ε / (4 * Jmax) + ε / (4 * Jmax)) else 0 := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hkj : 0 < kj j
            · have hj_pos : j ∈ Jpos := by
                by_contra hnot
                have : kj j = 0 := by simp [kj, hnot]
                omega
              simp only [hkj, hj_pos, ↓reduceIte]
              have hδmin_le : δmin ≤ δj j := by
                have hne : Jpos.Nonempty := ⟨j, hj_pos⟩
                simp only [δmin, hne, ↓reduceDIte]; exact Finset.inf'_le δj hj_pos
              have hηmin_le : ηmin ≤ ηj j := div_le_div_of_nonneg_right hδmin_le (by norm_num)
              have hηj_pos : 0 < ηj j := lt_of_lt_of_le hηmin_pos hηmin_le
              -- Term 1: `Vmax / (n * ηj j ^ 2) ≤ ε / (4 * Jmax)`
              have ht1 : Vmax / ((n : ℝ) * (ηj j) ^ 2) ≤ ε / (4 * Jmax) := by
                have hn_gt : 4 * Jmax * Vmax / (ε * ηmin ^ 2) < (n : ℝ) :=
                  lt_of_lt_of_le hN_cheb (by exact_mod_cast hn_cheb)
                have h1 : 4 * Jmax * Vmax < (n : ℝ) * (ε * ηmin ^ 2) :=
                  (div_lt_iff₀ (by positivity)).mp hn_gt
                have hsq : ηmin ^ 2 ≤ (ηj j) ^ 2 := by nlinarith
                have h2 : (n : ℝ) * (ε * ηmin ^ 2) ≤ (n : ℝ) * (ε * (ηj j) ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hε.le) (Nat.cast_nonneg n)
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
              -- Term 2: `p_j^{k_j} * 2^(-n aLayer j Qn + n ηj j) ≤ 2^(-n δmin / 4) ≤ ε / (4 * Jmax)`
              have ht2 : (∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
                  ∑ B : Ω, ∑ n_coords : (∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
                    if (fun t =>
                      (ser.conjAut (hπ (s_seq t)) j (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (n_coords t) j.val)).symm
                        (ser.layerMap (hπ (s_seq t)) j (Additive.toMul (∑ i : Fin (kj j), v i • B j t i))) *
                      n_coords t j) ∈ Typ s_seq j (preOf s_seq n_coords j)
                    then ∏ t : Fin n, (Ndist (s_seq t)).pmf (n_coords t) else 0) ≤
                  (Fintype.card Ω : ℝ) * (ε / (4 * Jmax)) := by
                have hsum_v := Finset.sum_le_sum fun v (hv : v ∈ (Finset.univ : Finset _).filter (· ≠ 0)) =>
                  hpart2 j v hkj (Finset.mem_filter.mp hv).2
                refine hsum_v.trans ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard_v : (((Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0)).card : ℝ) ≤
                    (ser.prime j : ℝ) ^ (kj j) := by
                  have hnat : ((Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0)).card ≤
                      (ser.prime j) ^ (kj j) := by
                    calc _ ≤ Fintype.card (Fin (kj j) → ZMod (ser.prime j)) := Finset.card_le_univ _
                      _ = (ser.prime j) ^ (kj j) := by simp [ZMod.card]
                  exact_mod_cast hnat
                have hp_gt1 : (1 : ℝ) < (ser.prime j : ℝ) := by exact_mod_cast (ser.hp j).one_lt
                have hlogp_pos : 0 < Real.logb 2 (ser.prime j : ℝ) := Real.logb_pos one_lt_two hp_gt1
                have hR₁_ne : R₁ ≠ 0 := by
                  intro h0
                  have : kj j = 0 := by simp [kj, h0]
                  omega
                have hnot : ¬ (R₁ = 0 ∨ j ∉ Jpos) := by push Not; exact ⟨hR₁_ne, hj_pos⟩
                have hkj_le : (kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ) ≤ (n : ℝ) * (aLayer j Q - δj j / 2) := by
                  have hha : 0 ≤ aLayer j Q - δj j / 2 := by
                    have h1 : δj j ≤ aLayer j Q / 2 := min_le_left _ _
                    have h2 : 0 < aLayer j Q := (Finset.mem_filter.mp hj_pos).2
                    linarith
                  have hfl : (kj j : ℝ) ≤ (n : ℝ) * (aLayer j Q - δj j / 2) / Real.logb 2 (ser.prime j : ℝ) := by
                    simp only [kj, hnot, ↓reduceIte]
                    exact Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hha) hlogp_pos.le)
                  exact (le_div_iff₀ hlogp_pos).mp hfl
                have hp_pow : (ser.prime j : ℝ) ^ (kj j) ≤ (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) := by
                  have h1 : (ser.prime j : ℝ) ^ (kj j) = (2 : ℝ) ^ ((kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ)) := by
                    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
                  rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkj_le
                have ha_diff : aLayer j Q - δj j / 8 ≤ aLayer j Qn := by
                  have hdiff : |aLayer j Qn - aLayer j Q| ≤ (Fintype.card S : ℝ) * δtype * logG := by
                    have hsub_eq : aLayer j Qn - aLayer j Q =
                        ∑ s : S, (Qn.pmf s - Q.pmf s) *
                          (Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ) - Hcond s j) := by
                      unfold aLayer; rw [← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl fun s _ => by ring
                    rw [hsub_eq]
                    calc |∑ s : S, (Qn.pmf s - Q.pmf s) *
                            (Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ) - Hcond s j)|
                        ≤ ∑ s : S, |(Qn.pmf s - Q.pmf s) *
                            (Real.logb 2 (Fintype.card (ser.mapLayer (π s) j) : ℝ) - Hcond s j)| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _s : S, δtype * logG := by
                          refine Finset.sum_le_sum fun s _ => ?_
                          have hnn := sub_nonneg.mpr ((hchain s).2 j)
                          rw [abs_mul, abs_of_nonneg hnn]
                          exact mul_le_mul (hQn_approx s).le (hper_le s j) hnn hδtype_pos.le
                      _ = (Fintype.card S : ℝ) * δtype * logG := by simp [mul_assoc]
                  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
                  have hcancel : (Fintype.card S : ℝ) * δtype * logG = δmin / 8 := by
                    dsimp only [δtype]; field_simp [hS_pos.ne', hlogG_pos.ne']
                  have := (abs_le.mp (hcancel ▸ hdiff)).1
                  linarith
                have hpack_le : (2 : ℝ) ^ (-((n : ℝ) * δmin / 4)) ≤ ε / (4 * Jmax) := by
                  have hn_gt : (4 / δmin) * max 0 (Real.logb 2 (4 * Jmax / ε)) < (n : ℝ) :=
                    lt_of_lt_of_le hN_pack (by exact_mod_cast hn_pack)
                  have hlog_le : Real.logb 2 (4 * Jmax / ε) ≤ (n : ℝ) * δmin / 4 := by
                    have h1 := mul_lt_mul_of_pos_left hn_gt (div_pos hδmin_pos (by norm_num : (0 : ℝ) < 4))
                    have h2 : δmin / 4 * (4 / δmin * max 0 (Real.logb 2 (4 * Jmax / ε))) =
                        max 0 (Real.logb 2 (4 * Jmax / ε)) := by field_simp [hδmin_pos.ne']
                    rw [h2] at h1
                    exact le_trans (le_max_right (0 : ℝ) (Real.logb 2 (4 * Jmax / ε))) (by linarith)
                  have h2pow : 4 * Jmax / ε ≤ (2 : ℝ) ^ ((n : ℝ) * δmin / 4) := by
                    have hpos : 0 < 4 * Jmax / ε := by positivity
                    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
                    rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos] at this
                  rw [Real.rpow_neg (by norm_num), ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                  have h1 := (div_le_iff₀ hε).mp h2pow
                  linarith
                calc (((Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0)).card : ℝ) *
                      ((Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * aLayer j Qn) + (n : ℝ) * ηj j))
                    ≤ (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) *
                      ((Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * aLayer j Qn) + (n : ℝ) * ηj j)) :=
                      mul_le_mul_of_nonneg_right (hcard_v.trans hp_pow) (by positivity)
                  _ = (Fintype.card Ω : ℝ) *
                      (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2 - aLayer j Qn + ηj j)) := by
                      rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                      congr 2; ring
                  _ ≤ (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δmin / 4)) := by
                      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
                        (Nat.cast_nonneg _)
                      dsimp only [ηj]
                      nlinarith [Nat.cast_nonneg (α := ℝ) n]
                  _ ≤ (Fintype.card Ω : ℝ) * (ε / (4 * Jmax)) :=
                      mul_le_mul_of_nonneg_left hpack_le (Nat.cast_nonneg _)
              have h1 := mul_le_mul_of_nonneg_left ((hpart1 j hkj).trans ht1) (Nat.cast_nonneg (Fintype.card Ω))
              linarith
            · simp only [hkj, ↓reduceIte]; split_ifs <;> positivity
        _ ≤ (Fintype.card Ω : ℝ) * (ε / 2) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hcard_J : ((Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos)).card : ℝ) ≤ Jmax := by
              have : (Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos)).card = Jpos.card := by simp
              rw [this]; exact le_max_right _ _
            have hdiv : ((Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos)).card : ℝ) *
                (ε / (4 * Jmax) + ε / (4 * Jmax)) ≤ ε / 2 := by
              have heq : ε / (4 * Jmax) + ε / (4 * Jmax) = ε / (2 * Jmax) := by ring
              rw [heq, mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
            calc ((Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos)).card : ℝ) *
                  ((Fintype.card Ω : ℝ) * (ε / (4 * Jmax) + ε / (4 * Jmax)))
                = (Fintype.card Ω : ℝ) *
                  (((Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos)).card : ℝ) *
                    (ε / (4 * Jmax) + ε / (4 * Jmax))) := by ring
              _ ≤ (Fintype.card Ω : ℝ) * (ε / 2) :=
                  mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    -- Controller-only Markov expurgation!
    have hβ_nn : ∀ B s_seq, 0 ≤ β B s_seq := fun B s_seq =>
      Finset.sum_nonneg fun n_coords _ => by
        split_ifs; exact Finset.prod_nonneg fun t _ => (Ndist _).nonneg _; exact le_rfl
    obtain ⟨B, hB_card⟩ := controller_markov_expurgation T β hβ_nn hε le_rfl havg
    set A := T.filter (fun s_seq => β B s_seq ≤ ε)
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    have hM₂_le_A : M₂ ≤ A.card := by
      rcases hT_size with rfl | h2M
      · have hM₂1 : M₂ = 1 := by simp [M₂]
        rw [hM₂1]; have := Finset.card_pos.mpr hT_ne; omega
      · omega
    have hM₁_le_U : M₁ ≤ Fintype.card U := by
      have hU_card : Fintype.card U = ∏ j : Fin ser.len, (ser.prime j) ^ (kj j) := by
        simp [U, Fintype.card_pi, ZMod.card]
      rw [hU_card]
      by_cases hR₁0' : R₁ = 0
      · have hM₁1 : M₁ = 1 := by simp [M₁, hR₁0']
        rw [hM₁1]; exact Finset.one_le_prod' fun j _ => Nat.one_le_pow _ _ (ser.hp j).pos
      · refine max_le (Finset.one_le_prod' fun j _ => Nat.one_le_pow _ _ (ser.hp j).pos)
          (Nat.floor_le_of_le ?_)
        have hprod_ge : ((∏ j : Fin ser.len, (ser.prime j) ^ (kj j) : ℕ) : ℝ) ≥
            ((∏ j ∈ Jpos, (ser.prime j : ℝ))⁻¹) *
              (2 : ℝ) ^ ((n : ℝ) * (expectedRate c Q - Δ / 2)) := by
          push_cast
          have hterm : ∀ j : Fin ser.len,
              (if j ∈ Jpos then (ser.prime j : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) else 1) ≤
                (ser.prime j : ℝ) ^ (kj j) := by
            intro j
            by_cases hj : j ∈ Jpos
            · simp only [hj, ↓reduceIte]
              have hnot : ¬ (R₁ = 0 ∨ j ∉ Jpos) := by push Not; exact ⟨hR₁0', hj⟩
              have hp_gt1 : (1 : ℝ) < (ser.prime j : ℝ) := by exact_mod_cast (ser.hp j).one_lt
              have hlogp_pos : 0 < Real.logb 2 (ser.prime j : ℝ) := Real.logb_pos one_lt_two hp_gt1
              have hfl_gt : (n : ℝ) * (aLayer j Q - δj j / 2) / Real.logb 2 (ser.prime j : ℝ) - 1 < (kj j : ℝ) := by
                simp only [kj, hnot, ↓reduceIte]; exact Nat.sub_one_lt_floor _
              have hexp : (n : ℝ) * (aLayer j Q - δj j / 2) - Real.logb 2 (ser.prime j : ℝ) ≤
                  (kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ) := by
                have h1 := mul_lt_mul_of_pos_right hfl_gt hlogp_pos
                rw [sub_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at h1; exact h1.le
              have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
              rw [Real.rpow_sub (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) (by linarith), div_eq_inv_mul] at hpow
              have hpk : (2 : ℝ) ^ ((kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ)) =
                  (ser.prime j : ℝ) ^ (kj j) := by
                rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
              rwa [hpk] at hpow
            · simp only [hj, ↓reduceIte]; exact one_le_pow₀ (by exact_mod_cast (ser.hp j).one_lt.le)
          have hprod1 : (∏ j : Fin ser.len,
              (if j ∈ Jpos then (ser.prime j : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) else 1)) ≤
              ∏ j : Fin ser.len, (ser.prime j : ℝ) ^ (kj j) := by
            have hgen : ∀ s : Finset (Fin ser.len),
                (∏ j ∈ s, (if j ∈ Jpos then (ser.prime j : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) else 1)) ≤
                ∏ j ∈ s, (ser.prime j : ℝ) ^ (kj j) := by
              intro s
              refine Finset.induction_on s (by simp) fun a s' ha ih => ?_
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hterm a) ih
                (Finset.prod_nonneg fun j _ => by by_cases hj : j ∈ Jpos <;> simp only [hj, ↓reduceIte] <;> positivity)
                (by positivity)
            exact hgen Finset.univ
          refine le_trans ?_ hprod1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
            Finset.prod_inv_distrib, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hfilt : Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos) = Jpos := by ext j; simp
          rw [hfilt]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_Jpos]
          have hsum_δ : ∑ j ∈ Jpos, δj j / 2 ≤ Δ / 2 := by
            calc ∑ j ∈ Jpos, δj j / 2
                ≤ ∑ _j ∈ Jpos, (Δ / (2 * Jmax)) / 2 :=
                  Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
              _ = (Jpos.card : ℝ) * (Δ / (4 * Jmax)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ Δ / 2 := by
                  have h1 : (Jpos.card : ℝ) ≤ Jmax := le_max_right _ _
                  have hdiv : (Jpos.card : ℝ) / Jmax ≤ 1 := (div_le_one hJmax_pos).mpr h1
                  have heq : (Jpos.card : ℝ) * (Δ / (4 * Jmax)) = ((Jpos.card : ℝ) / Jmax) * (Δ / 4) := by ring
                  rw [heq]; nlinarith
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hprod_p_le : (∏ j ∈ Jpos, (ser.prime j : ℝ)) ≤ (Fintype.card G : ℝ) := by
          have hcard_layer : ∀ j ∈ Jpos, ser.prime j ≤ Fintype.card (ser.layer j) := by
            intro j hj
            have ha_pos : 0 < aLayer j Q := (Finset.mem_filter.mp hj).2
            have hlayer_gt1 : 1 < Fintype.card (ser.layer j) := by
              by_contra hle
              have h1 : Fintype.card (ser.layer j) ≤ 1 := by omega
              have hmap1 : ∀ s : S, Fintype.card (ser.mapLayer (π s) j) = 1 := fun s =>
                le_antisymm ((Fintype.card_le_of_surjective _ (ser.layerMap_surjective (hπ s) j)).trans h1)
                  Fintype.card_pos
              have ha0 : aLayer j Q ≤ 0 := by
                unfold aLayer
                refine Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg s) ?_
                rw [hmap1 s, Nat.cast_one, Real.logb_one, zero_sub]
                have hH_nn : 0 ≤ Hcond s j := by
                  have := (hchain s).2 j; rw [hmap1 s, Nat.cast_one, Real.logb_one] at this
                  -- Actually `Hcond s j ≥ 0` directly from `hper_le`'s inner argument:
                  unfold Hcond layerCondEntropy
                  rw [neg_nonneg]
                  refine Finset.sum_nonpos fun coords _ => ?_
                  dsimp only; split_ifs with h0
                  · exact le_rfl
                  · have hp_le1 : layerCondProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) (coords j) ≤ 1 := by
                      unfold layerCondProb
                      by_cases hpre : layerPrefixProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) = 0
                      · rw [hpre, div_zero]; exact zero_le_one
                      · have hpre_pos : 0 < layerPrefixProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) :=
                          lt_of_le_of_ne (Finset.sum_nonneg fun x _ => by split_ifs; exact (Ndist s).nonneg x; exact le_rfl) (Ne.symm hpre)
                        exact (div_le_one hpre_pos).mpr (layerJointProb_le_layerPrefixProb _ _ _ _)
                    have hp_pos : 0 < layerCondProb (Ndist s) j (fun i => coords ⟨i.val, lt_trans i.isLt j.isLt⟩) (coords j) :=
                      lt_of_le_of_ne (div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs; exact (Ndist s).nonneg x; exact le_rfl)
                        (Finset.sum_nonneg fun x _ => by split_ifs; exact (Ndist s).nonneg x; exact le_rfl)) (Ne.symm h0)
                    exact mul_nonpos_of_nonneg_of_nonpos ((Ndist s).nonneg _)
                      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp_pos.le hp_le1) (Real.log_pos (by norm_num)).le)
                linarith
              linarith
            have hex : ∃ x : ser.layer j, x ≠ 1 := by
              by_contra hall; push Not at hall
              have hsub : Subsingleton (ser.layer j) := ⟨fun a b => by rw [hall a, hall b]⟩
              have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
            obtain ⟨x, hx⟩ := hex
            have hord : orderOf x = ser.prime j := by
              rcases (Nat.dvd_prime (ser.hp j)).mp (orderOf_dvd_of_pow_eq_one (ser.layer_exp j x)) with h1 | hp
              · exact (hx (orderOf_eq_one_iff.mp h1)).elim
              · exact hp
            exact Nat.le_of_dvd Fintype.card_pos (hord ▸ orderOf_dvd_card)
          have hG_eq : ∏ j : Fin ser.len, Fintype.card (ser.layer j) = Fintype.card G := by
            have hbij := seriesAssemble_bijective ser.sub ser.sub_zero ser.sub_last ser.antitone
              (fun j => ser.layerNormal j) σ (fun j v => mk_quotientSection _ v)
            simpa [Fintype.card_pi] using Fintype.card_of_bijective hbij
          have hnat : ∏ j ∈ Jpos, ser.prime j ≤ Fintype.card G := by
            calc ∏ j ∈ Jpos, ser.prime j
                ≤ ∏ j ∈ Jpos, Fintype.card (ser.layer j) := Finset.prod_le_prod' fun j hj => hcard_layer j hj
              _ ≤ ∏ j : Fin ser.len, Fintype.card (ser.layer j) :=
                  Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) (fun _ _ _ => Fintype.card_pos)
              _ = Fintype.card G := hG_eq
          exact_mod_cast hnat
        have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hΔ_eq : expectedRate c Q - Δ / 2 = R₁ + Δ / 2 := by simp only [Δ, hR₁0', ↓reduceIte]; ring
        have hinv_ge : (Fintype.card G : ℝ)⁻¹ ≤ (∏ j ∈ Jpos, (ser.prime j : ℝ))⁻¹ :=
          inv_anti₀ (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (ser.hp j).pos) hprod_p_le
        have hlogG_le : Real.logb 2 (Fintype.card G : ℝ) ≤ (n : ℝ) * (Δ / 2) := by
          have hn_gt : 2 * Real.logb 2 (Fintype.card G : ℝ) / Δ < (n : ℝ) :=
            lt_of_lt_of_le hN_u1 (by exact_mod_cast hn_u1)
          have h1 := (div_lt_iff₀ hΔ_pos).mp hn_gt; linarith
        have hG_le_pow : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Δ / 2)) := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogG_le
          rwa [Real.rpow_logb (by norm_num) (by norm_num) hG_pos] at this
        have h1 : (2 : ℝ) ^ ((n : ℝ) * R₁) ≤
            (Fintype.card G : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (R₁ + Δ / 2)) := by
          rw [inv_mul_eq_div, le_div_iff₀ hG_pos, mul_add, Real.rpow_add (by norm_num)]
          exact mul_le_mul_of_nonneg_left hG_le_pow (by positivity)
        rw [hΔ_eq] at hprod_ge
        exact h1.trans ((mul_le_mul_of_nonneg_right hinv_ge (by positivity)).trans hprod_ge)
    -- Construct the multistage decoder and prove `macMsgPairError ≤ β B s_seq ≤ ε` for every `(m₁, m₂)`!
    let eU : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let f₁ : Fin M₁ → Fin n → G := fun m₁ => encU B (eU (Fin.castLE hM₁_le_U m₁))
    let f₂ : Fin M₂ → Fin n → S := fun m₂ => (eA (Fin.castLE hM₂_le_A m₂)).1
    -- Define the decoder via unique-good-explanation decoding:
    -- given `y : Fin n → Σ s : S, H s`, decode `(m₁, m₂)` if it is the UNIQUE pair with `f₂ m₂ = fun t => (y t).1`
    -- and the implied noise `n_t = π(f₁ m₁ t)⁻¹ * z_t` satisfies `¬ Ebad B (f₂ m₂) (eH⁻¹ n_t)`!
    -- Wait: let's prove that if `¬ Ebad B s_seq n_coords`, then `u` is UNIQUELY determined by
    -- `(s_seq, fun t => π (encU B u t) * eH (s_seq t) (n_coords t))` among all `(u', n_coords')`
    -- with `¬ Ebad B s_seq n_coords'`!
    -- Even better: we prove directly by induction on `k` that for any `u, u' : U`, `s_seq : Fin n → S`,
    -- `n_coords, n_coords'` such that `¬ Ebad B s_seq n_coords`, `¬ Ebad B s_seq n_coords'`, and
    -- `∀ t, π (encU B u t) * eH (s_seq t) (n_coords t) = π (encU B u' t) * eH (s_seq t) (n_coords' t)`,
    -- we MUST have `u = u'` AND `n_coords = n_coords'`!
    have huniq_good : ∀ (s_seq : Fin n → S) (u u' : U)
        (nc nc' : ∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m),
        ¬ Ebad B s_seq nc → ¬ Ebad B s_seq nc' →
        (∀ t : Fin n, π (s_seq t) (encU B u t) * eH (s_seq t) (nc t) =
                      π (s_seq t) (encU B u' t) * eH (s_seq t) (nc' t)) →
        u = u' := by
      intro s_seq u u' nc nc' hgood hgood' hz_eq
      -- Strong induction on `k ≤ ser.len`: show `∀ j < k, u j = u' j ∧ ∀ t, nc t j = nc' t j`
      have hind : ∀ k : ℕ, (hk : k ≤ ser.len) →
          ∀ j : Fin ser.len, j.val < k → u j = u' j ∧ ∀ t : Fin n, nc t j = nc' t j := by
        intro k
        induction k with
        | zero => intro _ j hj; exact (Nat.not_lt_zero _ hj).elim
        | succ k ih =>
          intro hk
          have hprev := ih (Nat.le_of_succ_le hk)
          let j₀ : Fin ser.len := ⟨k, hk⟩
          -- Prefixes of `x` and `n` agree up to `k`!
          have hx_pref : ∀ t : Fin n,
              seriesPrefix ser.sub σ (encCoord B u t) k =
              seriesPrefix ser.sub σ (encCoord B u' t) k := by
            intro t; unfold seriesPrefix
            have hcongr : ∀ j ∈ (List.finRange ser.len).take k,
                (σ j (encCoord B u t j)).1 = (σ j (encCoord B u' t j)).1 := by
              intro j hj
              rw [List.mem_iff_getElem] at hj; obtain ⟨m, hm, rfl⟩ := hj
              have hmlt : m < k := by rw [List.length_take] at hm; exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
              have hget : ((List.finRange ser.len).take k)[m] = ⟨m, by omega⟩ := by
                simp [List.getElem_take, List.getElem_finRange]
              rw [hget]
              dsimp only [encCoord]
              rw [(hprev ⟨m, by omega⟩ hmlt).1]
            generalize (List.finRange ser.len).take k = L at hcongr ⊢
            induction L with
            | nil => rfl
            | cons a l ihl =>
              simp only [List.foldr_cons]
              rw [hcongr a List.mem_cons_self, ihl fun j hj => hcongr j (List.mem_cons_of_mem _ hj)]
          have hn_pref : ∀ t : Fin n,
              seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k =
              seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) k := by
            intro t; unfold seriesPrefix
            have hcongr : ∀ j ∈ (List.finRange ser.len).take k,
                (τ (s_seq t) j (nc t j)).1 = (τ (s_seq t) j (nc' t j)).1 := by
              intro j hj
              rw [List.mem_iff_getElem] at hj; obtain ⟨m, hm, rfl⟩ := hj
              have hmlt : m < k := by rw [List.length_take] at hm; exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
              have hget : ((List.finRange ser.len).take k)[m] = ⟨m, by omega⟩ := by
                simp [List.getElem_take, List.getElem_finRange]
              rw [hget]
              rw [(hprev ⟨m, by omega⟩ hmlt).2 t]
            generalize (List.finRange ser.len).take k = L at hcongr ⊢
            induction L with
            | nil => rfl
            | cons a l ihl =>
              simp only [List.foldr_cons]
              rw [hcongr a List.mem_cons_self, ihl fun j hj => hcongr j (List.mem_cons_of_mem _ hj)]
          have hpre_eq : preOf s_seq nc j₀ = preOf s_seq nc' j₀ := by
            funext t i; exact (hprev ⟨i.val, lt_trans i.isLt j₀.isLt⟩ i.isLt).2 t
          -- Apply `conj_cancel_identity` to both `(u, nc)` and `(u', nc')` at every `t : Fin n`!
          have hlayer_rel : ∀ t : Fin n,
              ser.layerMap (hπ (s_seq t)) j₀ (encCoord B u t j₀) *
                ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k) (nc t j₀) =
              ser.layerMap (hπ (s_seq t)) j₀ (encCoord B u' t j₀) *
                ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k) (nc' t j₀) := by
            intro t
            have h1 := ser.conj_cancel_identity (hπ (s_seq t)) j₀
              (seriesPrefix ser.sub σ (encCoord B u t) k)
              (σ j₀ (encCoord B u t j₀))
              ⟨seriesSuffix ser.sub σ (encCoord B u t) (k + 1),
                seriesSuffix_mem ser.sub ser.antitone σ (encCoord B u t) j₀.succ⟩
              (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k)
              (τ (s_seq t) j₀ (nc t j₀))
              ⟨seriesSuffix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) (k + 1),
                seriesSuffix_mem (ser.mapSub (π (s_seq t))) (ser.mapSub_antitone (π (s_seq t))) (τ (s_seq t)) (nc t) j₀.succ⟩
            have h2 := ser.conj_cancel_identity (hπ (s_seq t)) j₀
              (seriesPrefix ser.sub σ (encCoord B u' t) k)
              (σ j₀ (encCoord B u' t j₀))
              ⟨seriesSuffix ser.sub σ (encCoord B u' t) (k + 1),
                seriesSuffix_mem ser.sub ser.antitone σ (encCoord B u' t) j₀.succ⟩
              (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) k)
              (τ (s_seq t) j₀ (nc' t j₀))
              ⟨seriesSuffix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) (k + 1),
                seriesSuffix_mem (ser.mapSub (π (s_seq t))) (ser.mapSub_antitone (π (s_seq t))) (τ (s_seq t)) (nc' t) j₀.succ⟩
            obtain ⟨hw1, hq1⟩ := h1
            obtain ⟨hw2, hq2⟩ := h2
            -- Notice the `w` elements are EQUAL because `x_pre`, `n_pre`, and `z` are equal!
            have hw_eq : (π (s_seq t) (seriesPrefix ser.sub σ (encCoord B u t) k))⁻¹ *
                (π (s_seq t) (seriesPrefix ser.sub σ (encCoord B u t) k *
                  ((σ j₀ (encCoord B u t j₀)).1 * seriesSuffix ser.sub σ (encCoord B u t) (k + 1))) *
                 (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k *
                  ((τ (s_seq t) j₀ (nc t j₀)).1 * seriesSuffix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) (k + 1)))) *
                (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k)⁻¹ =
                (π (s_seq t) (seriesPrefix ser.sub σ (encCoord B u' t) k))⁻¹ *
                (π (s_seq t) (seriesPrefix ser.sub σ (encCoord B u' t) k *
                  ((σ j₀ (encCoord B u' t j₀)).1 * seriesSuffix ser.sub σ (encCoord B u' t) (k + 1))) *
                 (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) k *
                  ((τ (s_seq t) j₀ (nc' t j₀)).1 * seriesSuffix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) (k + 1)))) *
                (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) k)⁻¹ := by
              have hx1 : seriesPrefix ser.sub σ (encCoord B u t) k *
                  ((σ j₀ (encCoord B u t j₀)).1 * seriesSuffix ser.sub σ (encCoord B u t) (k + 1)) =
                  encU B u t := by
                rw [← seriesSuffix_step ser.sub σ (encCoord B u t) j₀,
                  ← seriesAssemble_eq_prefix_mul_suffix]
              have hx2 : seriesPrefix ser.sub σ (encCoord B u' t) k *
                  ((σ j₀ (encCoord B u' t j₀)).1 * seriesSuffix ser.sub σ (encCoord B u' t) (k + 1)) =
                  encU B u' t := by
                rw [← seriesSuffix_step ser.sub σ (encCoord B u' t) j₀,
                  ← seriesAssemble_eq_prefix_mul_suffix]
              have hn1 : seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k *
                  ((τ (s_seq t) j₀ (nc t j₀)).1 * seriesSuffix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) (k + 1)) =
                  eH (s_seq t) (nc t) := by
                rw [← seriesSuffix_step (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) j₀,
                  ← seriesAssemble_eq_prefix_mul_suffix]; rfl
              have hn2 : seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) k *
                  ((τ (s_seq t) j₀ (nc' t j₀)).1 * seriesSuffix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) (k + 1)) =
                  eH (s_seq t) (nc' t) := by
                rw [← seriesSuffix_step (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc' t) j₀,
                  ← seriesAssemble_eq_prefix_mul_suffix]; rfl
              rw [hx1, hx2, hn1, hn2, hx_pref t, hn_pref t, hz_eq t]
            have hmk_eq : (QuotientGroup.mk ⟨_, hw1⟩ : ser.mapLayer (π (s_seq t)) j₀) =
                QuotientGroup.mk ⟨_, hw2⟩ := congrArg QuotientGroup.mk (Subtype.ext hw_eq)
            rw [hq1, hq2, mk_quotientSection, mk_quotientSection, mk_quotientSection, mk_quotientSection,
              ← hn_pref t] at hmk_eq
            exact hmk_eq
          -- Therefore `nc' t j₀ = Ad⁻¹ (L (B_{j₀,t} (u j₀ - u' j₀))) * nc t j₀`!
          have hnc'_eq : ∀ t : Fin n,
              nc' t j₀ =
                (ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k)).symm
                  (ser.layerMap (hπ (s_seq t)) j₀ (Additive.toMul (∑ i : Fin (kj j₀), (u j₀ i - u' j₀ i) • B j₀ t i))) *
                nc t j₀ := by
            intro t
            have h1 := hlayer_rel t
            -- Apply `Ad⁻¹` to `Ad (nc' t j₀) = L(encCoord u) * L(encCoord u')⁻¹ * Ad (nc t j₀)`
            have hlin : Additive.toMul (∑ i : Fin (kj j₀), (u j₀ i - u' j₀ i) • B j₀ t i) =
                encCoord B u t j₀ * (encCoord B u' t j₀)⁻¹ := by
              have hsub : (∑ i : Fin (kj j₀), (u j₀ i - u' j₀ i) • B j₀ t i) =
                  (∑ i : Fin (kj j₀), u j₀ i • B j₀ t i) - (∑ i : Fin (kj j₀), u' j₀ i • B j₀ t i) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
              rw [hsub, sub_eq_add_neg, toMul_add, toMul_neg]
            rw [hlin, map_mul, map_inv]
            set A_aut := ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k)
            apply A_aut.injective
            rw [map_mul, MulEquiv.apply_symm_apply]
            have hcomm : ser.layerMap (hπ (s_seq t)) j₀ (encCoord B u' t j₀) * A_aut (nc' t j₀) =
                ser.layerMap (hπ (s_seq t)) j₀ (encCoord B u t j₀) * A_aut (nc t j₀) := h1.symm
            have h2 : A_aut (nc' t j₀) =
                (ser.layerMap (hπ (s_seq t)) j₀ (encCoord B u' t j₀))⁻¹ *
                  (ser.layerMap (hπ (s_seq t)) j₀ (encCoord B u t j₀) * A_aut (nc t j₀)) :=
              eq_inv_mul_of_mul_eq hcomm
            rw [h2, ← mul_assoc]; congr 1; exact mul_comm _ _
          -- Now deduce `u j₀ = u' j₀`!
          have huj₀ : u j₀ = u' j₀ := by
            by_cases hkj0 : kj j₀ = 0
            · funext i; exact (Nat.not_lt_zero i.val (hkj0 ▸ i.isLt)).elim
            · have hkj_pos : 0 < kj j₀ := Nat.pos_of_ne_zero hkj0
              by_contra hne
              -- Since `¬ Ebad B s_seq nc'`, `(fun t => nc' t j₀) ∈ Typ s_seq j₀ (preOf nc' j₀) = Typ s_seq j₀ (preOf nc j₀)`!
              have hnc'_in_Typ : (fun t => nc' t j₀) ∈ Typ s_seq j₀ (preOf s_seq nc j₀) := by
                rw [hpre_eq]
                by_contra hnot
                exact hgood' ⟨j₀, hkj_pos, Or.inl hnot⟩
              -- Contradicts `¬ Ebad B s_seq nc` with `v := u j₀ - u' j₀ ≠ 0`!
              apply hgood
              refine ⟨j₀, hkj_pos, Or.inr ⟨fun i => u j₀ i - u' j₀ i, ?_, ?_⟩⟩
              · intro h0; apply hne; funext i; exact sub_eq_zero.mp (congrFun h0 i)
              · have hfun : (fun t =>
                    (ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) k)).symm
                      (ser.layerMap (hπ (s_seq t)) j₀ (Additive.toMul (∑ i : Fin (kj j₀), (u j₀ i - u' j₀ i) • B j₀ t i))) *
                    nc t j₀) = fun t => nc' t j₀ := funext fun t => (hnc'_eq t).symm
                show (fun t =>
                  (ser.conjAut (hπ (s_seq t)) j₀ (seriesPrefix (ser.mapSub (π (s_seq t))) (τ (s_seq t)) (nc t) j₀.val)).symm
                    (ser.layerMap (hπ (s_seq t)) j₀ (Additive.toMul (∑ i : Fin (kj j₀), (u j₀ i - u' j₀ i) • B j₀ t i))) *
                  nc t j₀) ∈ Typ s_seq j₀ (preOf s_seq nc j₀)
                rw [hfun]; exact hnc'_in_Typ
          -- And since `u j₀ = u' j₀`, `nc' t j₀ = nc t j₀` for all `t`!
          have hnc_j₀ : ∀ t : Fin n, nc t j₀ = nc' t j₀ := fun t => by
            have h0 : Additive.toMul (0 : Additive (ser.layer j₀)) = 1 := rfl
            rw [hnc'_eq t, huj₀]
            simp only [sub_self, zero_smul, Finset.sum_const_zero, h0]
            rw [map_one, map_one]
            exact (one_mul (nc t j₀)).symm
          intro j hj
          by_cases hlt : j.val < k
          · exact hprev j hlt
          · have : j = j₀ := Fin.ext (by show j.val = k; omega)
            rw [this]; exact ⟨huj₀, hnc_j₀⟩
      funext j
      exact (hind ser.len le_rfl j j.isLt).1
    -- Define the decoder: given `y : Fin n → Σ s : S, H s`, find `(m₁, m₂)` such that
    -- `f₂ m₂ = fun t => (y t).1` and the implied noise `nc` has `¬ Ebad B (f₂ m₂) nc`!
    haveI : Nonempty (Fin M₁) := ⟨⟨0, max_one_floor_rpow_pos n R₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, max_one_floor_rpow_pos n R₂⟩⟩
    let dec : (Fin n → Σ s : S, H s) → Fin M₁ × Fin M₂ := fun y =>
      if h : ∃ p : Fin M₁ × Fin M₂,
        ∃ h_s : (fun t => (y t).1) = f₂ p.2,
        ¬ Ebad B (f₂ p.2) (fun t => (eH (f₂ p.2 t)).symm ((π (f₂ p.2 t) (f₁ p.1 t))⁻¹ *
          (congrFun h_s t ▸ (y t).2)))
      then Classical.choose h
      else (⟨0, max_one_floor_rpow_pos n R₁⟩, ⟨0, max_one_floor_rpow_pos n R₂⟩)
    refine ⟨f₁, f₂, dec, fun m₁ m₂ => ?_⟩
    set s_seq := f₂ m₂
    -- Reindex the error sum over `y` with `∀ t, (y t).1 = s_seq t` by `n_coords`!
    have herr_le_β : macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ ≤ β B s_seq := by
      unfold macMsgPairError β
      -- Only `y` with `∀ t, (y t).1 = s_seq t` have nonzero transition probability!
      let yOf (nc : ∀ t : Fin n, ∀ m : Fin ser.len, ser.mapLayer (π (s_seq t)) m) : Fin n → Σ s : S, H s :=
        fun t => ⟨s_seq t, π (s_seq t) (f₁ m₁ t) * eH (s_seq t) (nc t)⟩
      have hyOf_inj : Function.Injective yOf := by
        intro nc₁ nc₂ heq
        funext t
        have ht := congrFun heq t
        simp only [yOf, Sigma.mk.injEq, heq_eq_eq, true_and] at ht
        exact (eH (s_seq t)).injective (mul_left_cancel ht)
      -- For every `y` not in `range yOf`, `∏ t, W.trans (f₁ m₁ t, s_seq t) (y t) = 0`!
      have hzero_out : ∀ y : Fin n → Σ s : S, H s, y ∉ Finset.univ.image yOf →
          (∏ t : Fin n, W.trans (f₁ m₁ t, s_seq t) (y t)) = 0 := by
        intro y hy
        by_cases hs : ∀ t : Fin n, (y t).1 = s_seq t
        · exfalso; apply hy
          refine Finset.mem_image.mpr ⟨fun t => (eH (s_seq t)).symm ((π (s_seq t) (f₁ m₁ t))⁻¹ * (hs t ▸ (y t).2)),
            Finset.mem_univ _, ?_⟩
          funext t
          dsimp only [yOf]
          rw [Equiv.apply_symm_apply, mul_inv_cancel_left]
          have hsig : ∀ {a : S} (p : Σ s : S, H s) (h : p.1 = a),
              (⟨a, h ▸ p.2⟩ : Σ s : S, H s) = p := by
            rintro a ⟨s', z'⟩ h; dsimp only at h; subst h; rfl
          exact hsig (y t) (hs t)
        · push Not at hs
          obtain ⟨t₀, ht₀⟩ := hs
          refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
          simp [W, noisyGroupQuotientMAC, ht₀]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image yOf))
        (fun y _ hy => by split_ifs; exact hzero_out y hy; rfl)]
      rw [Finset.sum_image (fun a _ b _ h => hyOf_inj h)]
      refine Finset.sum_le_sum fun nc _ => ?_
      have hprod_eq : (∏ t : Fin n, W.trans (f₁ m₁ t, s_seq t) (yOf nc t)) =
          ∏ t : Fin n, (Ndist (s_seq t)).pmf (nc t) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        simp [W, noisyGroupQuotientMAC, yOf, Ndist]
      rw [hprod_eq]
      split_ifs with hdec hbad
      · exact le_rfl
      · -- Contradiction: if `¬ Ebad B s_seq nc`, then `dec (yOf nc) = (m₁, m₂)`!
        exfalso; apply hdec
        have hex : ∃ p : Fin M₁ × Fin M₂,
            ∃ h_s : (fun t => (yOf nc t).1) = f₂ p.2,
            ¬ Ebad B (f₂ p.2) (fun t => (eH (f₂ p.2 t)).symm ((π (f₂ p.2 t) (f₁ p.1 t))⁻¹ *
              (congrFun h_s t ▸ (yOf nc t).2))) := by
          refine ⟨(m₁, m₂), rfl, ?_⟩
          have hnc_eq : (fun t => (eH (s_seq t)).symm ((π (s_seq t) (f₁ m₁ t))⁻¹ * (yOf nc t).2)) = nc :=
            funext fun t => by simp [yOf, mul_inv_cancel_left]
          show ¬ Ebad B s_seq (fun t => (eH (s_seq t)).symm ((π (s_seq t) (f₁ m₁ t))⁻¹ * (yOf nc t).2))
          rw [hnc_eq]; exact hbad
        simp only [dec, hex, ↓reduceDIte]
        have hspec := Classical.choose_spec hex
        rcases hp' : Classical.choose hex with ⟨a₁, a₂⟩
        rw [hp'] at hspec
        obtain ⟨h_s', hgood'⟩ := hspec
        have hm2 : a₂ = m₂ := by
          have hs' : f₂ a₂ = f₂ m₂ := h_s'.symm
          exact Fin.castLE_injective hM₂_le_A (eA.injective (Subtype.ext hs'))
        subst hm2
        have hm1 : a₁ = m₁ := by
          have hz_eq : ∀ t : Fin n,
              π (s_seq t) (encU B (eU (Fin.castLE hM₁_le_U m₁)) t) * eH (s_seq t) (nc t) =
              π (s_seq t) (encU B (eU (Fin.castLE hM₁_le_U a₁)) t) *
                eH (s_seq t) ((eH (s_seq t)).symm ((π (s_seq t) (f₁ a₁ t))⁻¹ * (yOf nc t).2)) := by
            intro t; rw [Equiv.apply_symm_apply, mul_inv_cancel_left]
          have hu_eq := huniq_good s_seq (eU (Fin.castLE hM₁_le_U m₁)) (eU (Fin.castLE hM₁_le_U a₁))
            nc (fun t => (eH (s_seq t)).symm ((π (s_seq t) (f₁ a₁ t))⁻¹ * (yOf nc t).2))
            hbad hgood' hz_eq
          exact (Fin.castLE_injective hM₁_le_U (eU.injective hu_eq)).symm
        exact Prod.ext hm1 rfl
      · exact Finset.prod_nonneg fun t _ => (Ndist _).nonneg _
      · exact le_rfl
    have hA_mem : s_seq ∈ A := (eA (Fin.castLE hM₂_le_A m₂)).2
    exact herr_le_β.trans (Finset.mem_filter.mp hA_mem).2
  -- Conclude `switchingRegion c ⊆ closure (macMaxErrorRegion W)`
  rintro ⟨r₁, r₂⟩ ⟨hr₁0, hr₂0, Q, hr₁Q, hr₂Q⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r₁' := if r₁ = 0 then 0 else max 0 (r₁ - ε / 2)
  let r₂' := if r₂ = 0 then 0 else max 0 (r₂ - ε / 2)
  have hr₁'_ach : r₁' = 0 ∨ r₁' < expectedRate c Q := by
    dsimp only [r₁']; split_ifs with h0
    · exact Or.inl rfl
    · right; have : 0 < r₁ := lt_of_le_of_ne hr₁0 (Ne.symm h0); exact max_lt (by linarith) (by linarith)
  have hr₂'_ach : r₂' = 0 ∨ r₂' < shannonEntropy Q := by
    dsimp only [r₂']; split_ifs with h0
    · exact Or.inl rfl
    · right; have : 0 < r₂ := lt_of_le_of_ne hr₂0 (Ne.symm h0); exact max_lt (by linarith) (by linarith)
  have hr₁'0 : 0 ≤ r₁' := by dsimp only [r₁']; split_ifs; exact le_rfl; exact le_max_left _ _
  have hr₂'0 : 0 ≤ r₂' := by dsimp only [r₂']; split_ifs; exact le_rfl; exact le_max_left _ _
  refine ⟨(r₁', r₂'), hach_strict Q r₁' r₂' hr₁'0 hr₂'0 hr₁'_ach hr₂'_ach, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · dsimp only [r₁']; split_ifs with h0
    · simpa [h0] using hε
    · rw [abs_lt]
      rcases max_cases (0 : ℝ) (r₁ - ε / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        (rw [hm]; constructor <;> linarith)
  · dsimp only [r₂']; split_ifs with h0
    · simpa [h0] using hε
    · rw [abs_lt]
      rcases max_cases (0 : ℝ) (r₂ - ε / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        (rw [hm]; constructor <;> linarith)

/-- **Theorem 1 (Directional ray capacity formula, eq. (2)):**
    For any nonzero nonnegative ray `(α, β)`,
    `C_{max,ray}(W, α, β) = sSup { t ≥ 0 | ∃ Q ∈ P(S), t α ≤ a(Q) ∧ t β ≤ H(Q) }`. -/
theorem solvableGroupSwitching_rayCapacity
    (π : ∀ s : S, G →* H s) (hπ : ∀ s : S, Function.Surjective (π s))
    (P_N : ∀ s : S, ProbDist (H s))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) :
    macMaxErrorRayCapacity (noisyGroupQuotientMAC H π P_N) α β =
      sSup { t : ℝ | 0 ≤ t ∧ ∃ Q : ProbDist S,
        t * α ≤ expectedRate (noisySwitchingRates H P_N) Q ∧ t * β ≤ shannonEntropy Q } := by
  haveI : Nonempty (Σ s : S, H s) := ⟨⟨Classical.arbitrary S, 1⟩⟩
  rw [macMaxErrorRayCapacity_closure _ hα hβ hsum, (solvableGroupSwitching_cl_max_eq_avg H π hπ P_N).1]
  congr 1; ext t
  simp only [Set.mem_setOf_eq, switchingRegion]
  constructor
  · rintro ⟨ht, _, _, Q, h1, h2⟩; exact ⟨ht, Q, h1, h2⟩
  · rintro ⟨ht, Q, h1, h2⟩; exact ⟨ht, mul_nonneg ht hα, mul_nonneg ht hβ, Q, h1, h2⟩

end SolvableNoisyAchievability

end InfoTheory.PaperProofs.MacMaxErrorSwitching
