import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.ImpossibilitySingleLetter

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Data processing for receiver 1: `I(M₁; Y₁^n) ≤ I(X^n; Y₁^n)`. -/
private lemma code_mi_M1_Y1_le_X_Y1 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ}
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    let J0 := code.joint W
    mutualInfo (J0.map fun z => (z.1.1, fun i => (z.2.2 i).1)) ≤
      mutualInfo (J0.map fun z => (z.2.1, fun i => (z.2.2 i).1)) := by
  classical
  intro J0
  have hXY1_eq : J0.map (fun z => (z.2.1, fun i => (z.2.2 i).1)) =
      ((marginalFst W).power n).joint (J0.map fun z => z.2.1) := code.joint_X_Y1 W
  let PMX : ProbDist (Fin M₁ × (Fin n → X)) := J0.map fun z => (z.1.1, z.2.1)
  have hJMX : J0.map (fun z => (z.1.1, z.2.1, fun i => (z.2.2 i).1)) =
      (((dmcPrecomp ((marginalFst W).power n) Prod.snd).joint PMX).map fun z => (z.1.1, z.1.2, z.2)) := by
    refine probDist_eq_of_toVec ?_; funext ⟨m1, x, y1⟩
    simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, PMX, J0, RandBCCode.joint, DMC.power, marginalFst]
    have hsum_y : ∑ y : Fin n → Y₁ × Y₂, (if (fun i => (y i).1) = y1 then ∏ i, W.trans (x i) (y i) else 0) =
        ∏ i, ∑ y2 : Y₂, W.trans (x i) (y1 i, y2) := by
      let e : (Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂) :=
        { toFun := fun y => (fun i => (y i).1, fun i => (y i).2)
          invFun := fun p i => (p.1 i, p.2 i)
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have heq := Fintype.sum_equiv e
        (fun y => if (fun i => (y i).1) = y1 then ∏ i, W.trans (x i) (y i) else 0)
        (fun p => if p.1 = y1 then ∏ i, W.trans (x i) (p.1 i, p.2 i) else 0) (fun _ => rfl)
      rw [heq, Fintype.sum_prod_type, Finset.sum_eq_single y1]
      · simp only [↓reduceIte]; exact (Fintype.prod_sum fun i y2 => W.trans (x i) (y1 i, y2)).symm
      · intro y1' _ hy; simp [hy]
      · simp
    have hlhs : ∑ z : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
          (if (z.1.1, z.2.1, fun i => (z.2.2 i).1) = (m1, x, y1) then
            1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc z.1.1 z.1.2).pmf z.2.1 * ∏ i, W.trans (z.2.1 i) (z.2.2 i) else 0) =
        (∑ m2 : Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m1 m2).pmf x) *
          ∏ i, ∑ y2 : Y₂, W.trans (x i) (y1 i, y2) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m1]
      · simp_rw [Fintype.sum_prod_type]
        have h1 : ∀ m2 : Fin M₂, ∑ x' : Fin n → X, ∑ y : Fin n → Y₁ × Y₂,
            (if (m1, x', fun i => (y i).1) = (m1, x, y1) then
              1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m1 m2).pmf x' * ∏ i, W.trans (x' i) (y i) else 0) =
            (1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m1 m2).pmf x) * ∏ i, ∑ y2 : Y₂, W.trans (x i) (y1 i, y2) := fun m2 => by
          rw [Finset.sum_eq_single x]
          · rw [← hsum_y, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
              by_cases hy : (fun i => (y i).1) = y1 <;> simp [hy]
          · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ => by
              have : (m1, x', fun i => (y i).1) ≠ (m1, x, y1) := fun h => hx' (Prod.mk.inj (Prod.mk.inj h).2).1
              simp [this]
          · simp
        simp_rw [h1, ← Finset.sum_mul]
      · intro m1' _ hm1'; refine Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun xy _ => by simp [hm1']
      · simp
    have hrhs : ∑ z : (Fin M₁ × (Fin n → X)) × (Fin n → Y₁),
          (if (z.1.1, z.1.2, z.2) = (m1, x, y1) then
            (∑ a : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
              if (a.1.1, a.2.1) = z.1 then
                1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc a.1.1 a.1.2).pmf a.2.1 * ∏ i, W.trans (a.2.1 i) (a.2.2 i) else 0) *
              ∏ i, ∑ b : Y₂, W.trans (z.1.2 i) (z.2 i, b) else 0) =
        (∑ m2 : Fin M₂, 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m1 m2).pmf x) *
          ∏ i, ∑ y2 : Y₂, W.trans (x i) (y1 i, y2) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m1]
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y1]
          · simp only [↓reduceIte]; congr 1
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m1]
            · refine Finset.sum_congr rfl fun m2 _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · simp only [↓reduceIte, ← Finset.mul_sum]
                have hW1 : ∑ y : Fin n → Y₁ × Y₂, ∏ i, W.trans (x i) (y i) = 1 := (W.power n).sum_one x
                rw [hW1, mul_one]
              · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ => by simp [hx']
              · simp
            · intro m1' _ hm1'; refine Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun xy _ => by simp [hm1']
            · simp
          · intro y1' _ hy1'; simp [hy1']
          · simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun y1' _ => by simp [hx']
        · simp
      · intro m1' _ hm1'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y1' _ => by simp [hm1']
      · simp
    convert hlhs.trans hrhs.symm
  have hmi := mi_aux_channel_eq_sub_sum ((marginalFst W).power n) PMX
  have h1 : J0.map (fun z => (z.1.1, fun i => (z.2.2 i).1)) =
      ((dmcPrecomp ((marginalFst W).power n) Prod.snd).joint PMX).map fun z => (z.1.1, z.2) := by
    have := congr_arg (ProbDist.map fun t : Fin M₁ × (Fin n → X) × (Fin n → Y₁) => (t.1, t.2.2)) hJMX
    rw [map_comp_eq, map_comp_eq] at this; exact this
  have h2 : PMX.snd = J0.map fun z => z.2.1 := by rw [probDist_snd_eq_map]; dsimp only [PMX]; rw [map_comp_eq]; rfl
  rw [h1, hXY1_eq, hmi, h2]
  have hsum_nn : 0 ≤ ∑ m1 : Fin M₁,
      if h : 0 < PMX.fst.pmf m1 then PMX.fst.pmf m1 * ((marginalFst W).power n).mutualInfo (condDist PMX m1 h) else 0 :=
    Finset.sum_nonneg fun m1 _ => by split_ifs with h; exact mul_nonneg (le_of_lt h) (mutualInfo_nonneg _); exact le_rfl
  unfold DMC.mutualInfo at *; linarith

/-- **Theorem 5(a) (`thm:impossibility`)**: Valid corner outer bound for any `K`-degraded
auxiliary receiver `WJ : DMC (RowClass W) J`:
`cornerCap W ≤ sSup { v | ∃ p ∈ capAchievingSet W, v = concaveEnv (GJFunc W WJ) p }`. -/
theorem k_degraded_outer_bound {X Y₁ Y₂ J : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) :
    cornerCap W ≤ sSup { v : ℝ | ∃ p ∈ capAchievingSet W, v = concaveEnv (GJFunc W WJ) p } := by
  classical
  -- Step 1: Compactness of capAchievingSet W and attainment of M_J := max_{p ∈ P₁*} Cav(G_J)(p)
  let S_cap : Set (X → ℝ) := { v ∈ simplex X | dmcMIVec (marginalFst W) v = C₁ W }
  have hS_closed : IsClosed S_cap :=
    (isCompact_simplex X).isClosed.inter (isClosed_eq (continuous_dmcMIVec _) continuous_const)
  have hS_comp : IsCompact S_cap := (isCompact_simplex X).of_isClosed_subset hS_closed (fun _ hv => hv.1)
  obtain ⟨p0, hp0⟩ := capAchievingSet_nonempty W
  have hS_ne : S_cap.Nonempty := ⟨toVec p0, toVec_mem_simplex p0, by rw [dmcMIVec_toVec]; exact hp0⟩
  have hcont_GJ := (continuousOn_concaveEnv_GJ W WJ).mono (t := S_cap) (fun _ hv => hv.1)
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont_GJ
  let pstar : ProbDist X := ofSimplex hvstar_mem.1
  have hpstar_cap : pstar ∈ capAchievingSet W := by
    change (marginalFst W).mutualInfo pstar = C₁ W
    rw [← dmcMIVec_toVec, toVec_ofSimplex]; exact hvstar_mem.2
  have hMJ_eq : sSup { v : ℝ | ∃ p ∈ capAchievingSet W, v = concaveEnv (GJFunc W WJ) p } =
      concaveEnv (GJFunc W WJ) pstar := by
    apply le_antisymm
    · refine csSup_le ⟨_, pstar, hpstar_cap, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hle := hvstar_max ⟨toVec_mem_simplex p, by rw [dmcMIVec_toVec]; exact hp⟩
      simp only [Set.mem_ofPred_eq, toVec_mem_simplex, hvstar_mem.1, ↓reduceDIte, ofSimplex_toVec] at hle; exact hle
    · refine le_csSup ⟨concaveEnv (GJFunc W WJ) pstar, ?_⟩ ⟨pstar, hpstar_cap, rfl⟩
      rintro _ ⟨p, hp, rfl⟩
      have hle := hvstar_max ⟨toVec_mem_simplex p, by rw [dmcMIVec_toVec]; exact hp⟩
      simp only [Set.mem_ofPred_eq, toVec_mem_simplex, hvstar_mem.1, ↓reduceDIte, ofSimplex_toVec] at hle; exact hle
  rw [hMJ_eq]
  -- Step 2: Bound any (C₁ W, R₂) ∈ bcCapacityRegion W by concaveEnv (GJFunc W WJ) pstar
  unfold cornerCap
  have hC1_nn : 0 ≤ C₁ W := by rw [← hp0]; exact mutualInfo_nonneg _
  have hC0 : (C₁ W, (0 : ℝ)) ∈ bcCapacityRegion W :=
    martonInnerBound_subset_bcCapacityRegion' W
      ((mk_zero_mem_martonInnerBound_iff W (C₁ W)).2 ⟨hC1_nn, le_rfl⟩)
  refine csSup_le ⟨0, le_rfl, hC0⟩ ?_
  rintro R₂ ⟨hR₂0, hmem⟩
  -- Show ∀ δ > 0, R₂ ≤ concaveEnv (GJFunc W WJ) pstar + δ
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- First pick δ' > 0 small enough that for any p with I_{Y₁}(p) ≥ C₁ W - δ',
  -- concaveEnv (GJFunc W WJ) p ≤ concaveEnv (GJFunc W WJ) pstar + δ / 4, and etaHat W δ' ≤ δ / 4
  have hopen : ∃ δ₁ > 0, ∀ p : ProbDist X, C₁ W - δ₁ ≤ (marginalFst W).mutualInfo p →
      concaveEnv (GJFunc W WJ) p ≤ concaveEnv (GJFunc W WJ) pstar + δ / 4 := by
    by_contra hno; push Not at hno
    have hseq : ∀ k : ℕ, ∃ p : ProbDist X, C₁ W - 1 / ((k : ℝ) + 1) ≤ (marginalFst W).mutualInfo p ∧
        concaveEnv (GJFunc W WJ) pstar + δ / 4 < concaveEnv (GJFunc W WJ) p := fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
    choose ps hps_mi hps_gt using hseq
    obtain ⟨vlim, hvlim_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_simplex X).tendsto_subseq (fun k => toVec_mem_simplex (ps k))
    let plim : ProbDist X := ofSimplex hvlim_mem
    have hmi_tend : Filter.Tendsto (fun k => (marginalFst W).mutualInfo (ps (φ k))) Filter.atTop
        (nhds ((marginalFst W).mutualInfo plim)) := by
      have h1 : (fun k => (marginalFst W).mutualInfo (ps (φ k))) = fun k => dmcMIVec (marginalFst W) (toVec (ps (φ k))) :=
        funext fun k => (dmcMIVec_toVec _ _).symm
      rw [h1, ← dmcMIVec_toVec, toVec_ofSimplex]; exact ((continuous_dmcMIVec _).tendsto vlim).comp hφ_tend
    have hlow_tend : Filter.Tendsto (fun k => C₁ W - 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds (C₁ W)) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub h0
    have hbdd_I1 : BddAbove { r : ℝ | ∃ p : ProbDist X, r = (marginalFst W).mutualInfo p } := by
      obtain ⟨M, hM⟩ := ((isCompact_simplex X).image_of_continuousOn (continuous_dmcMIVec (marginalFst W)).continuousOn).bddAbove
      exact ⟨M, by rintro _ ⟨p, rfl⟩; exact hM ⟨toVec p, toVec_mem_simplex p, dmcMIVec_toVec _ p⟩⟩
    have hplim_cap : plim ∈ capAchievingSet W := le_antisymm
      (le_csSup hbdd_I1 ⟨plim, rfl⟩)
      (le_of_tendsto_of_tendsto hlow_tend hmi_tend (Filter.Eventually.of_forall fun k => hps_mi (φ k)))
    have hGJ_tend : Filter.Tendsto (fun k => concaveEnv (GJFunc W WJ) (ps (φ k))) Filter.atTop
        (nhds (concaveEnv (GJFunc W WJ) plim)) := by
      have hw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Filter.Eventually.of_forall fun k => toVec_mem_simplex _)
      have hc := ((continuousOn_concaveEnv_GJ W WJ) vlim hvlim_mem).tendsto.comp hw
      simp only [Function.comp_def, toVec_mem_simplex, hvlim_mem, ↓reduceDIte, ofSimplex_toVec] at hc; exact hc
    have hge : concaveEnv (GJFunc W WJ) pstar + δ / 4 ≤ concaveEnv (GJFunc W WJ) plim :=
      ge_of_tendsto' hGJ_tend (fun k => (hps_gt (φ k)).le)
    have hle := hvstar_max ⟨toVec_mem_simplex plim, by rw [dmcMIVec_toVec]; exact hplim_cap⟩
    simp only [Set.mem_ofPred_eq, toVec_mem_simplex, hvstar_mem.1, ↓reduceDIte, ofSimplex_toVec] at hle
    linarith
  obtain ⟨δ₁, hδ₁, hnear_cap⟩ := hopen
  have heta0 := Metric.tendsto_nhdsWithin_nhds.1 (etaHat_tendsto_zero W) (δ / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, hnear_eta⟩ := heta0
  let ε := min (min (δ / 4) (δ₁ / 4)) (δ₂ / 4)
  have hε : 0 < ε := by positivity
  -- Pick achievable (R₁', R₂') within ε of (C₁ W, R₂)
  rw [bcCapacityRegion, Metric.mem_closure_iff] at hmem
  obtain ⟨⟨R₁', R₂'⟩, hach, hdist⟩ := hmem ε hε
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hR1_ge : C₁ W - ε ≤ R₁' := by have := (abs_lt.1 (Real.dist_eq _ _ ▸ hdist.1)).2; dsimp only at this; linarith
  have hR2_ge : R₂ - ε ≤ R₂' := by have := (abs_lt.1 (Real.dist_eq _ _ ▸ hdist.2)).2; dsimp only at this; linarith
  -- Choose error tolerance η small enough and blocklength n large enough
  let η := min (ε / (4 * (R₁' + R₂' + 2))) (1 / 2)
  have hη : 0 < η := by have := hach.1; have := hach.2.1; positivity
  obtain ⟨N₁, hN₁⟩ := hach.2.2 η hη
  let n := max (max N₁ 1) (Nat.ceil (8 / ε) + 1)
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₁ 1) (le_max_left _ _))
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ 1) (le_max_left _ _)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨enc, dec₁, dec₂, herr⟩ := hN₁ n hn1
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁')))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂')))
  have hM₁_pos : 0 < M₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have hM₂_pos : 0 < M₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  let code := detBCCode hM₁_pos hM₂_pos enc dec₁ dec₂
  have hPe_le : code.avgError W ≤ η := by
    have herr_eq : code.avgError W =
        ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
            if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
            then (W.power n).trans (enc m₁ m₂) y else 0 := by
      dsimp only [code, detBCCode]; unfold RandBCCode.avgError RandBCCode.joint ProbDist.delta
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (enc m₁ m₂)]
      · simp only [↓reduceIte, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
      · simp
    exact herr_eq ▸ herr
  -- Rate bounds: log2(M_i)/n ∈ [R_i' - 1/n, R_i'] and fanoTerm ≤ ε / 2
  have hrate_bounds : ∀ (R : ℝ), 0 ≤ R →
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      R - 1 / (n : ℝ) ≤ log2 (M : ℝ) / (n : ℝ) ∧ log2 (M : ℝ) / (n : ℝ) ≤ R := fun R hR => by
    intro M
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.one_le_rpow one_le_two (mul_nonneg hn_r.le hR)
    have hM_ge : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((2 : ℝ) ^ ((n : ℝ) * R))
      have hle_m : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_max_right 1 _
      have h1_m : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      have hcast : (M : ℝ) = max (1 : ℝ) (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) := by simp [M, Nat.cast_max]
      rw [hcast]; exact max_le h2ge1 (Nat.floor_le (by positivity))
    have hlog_ge : (n : ℝ) * R - 1 ≤ log2 (M : ℝ) := by
      have h1 : log2 ((2 : ℝ) ^ ((n : ℝ) * R) / 2) ≤ log2 (M : ℝ) := by
        unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hM_ge) (Real.log_pos one_lt_two).le
      have h2 : log2 ((2 : ℝ) ^ ((n : ℝ) * R) / 2) = (n : ℝ) * R - 1 := by
        rw [log2_div_pos (by positivity) (by norm_num)]; unfold log2
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hl]
      linarith
    have hlog_le : log2 (M : ℝ) ≤ (n : ℝ) * R := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
      have h1 : log2 (M : ℝ) ≤ log2 ((2 : ℝ) ^ ((n : ℝ) * R)) := by
        unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hMpos hM_le) (Real.log_pos one_lt_two).le
      have h2 : log2 ((2 : ℝ) ^ ((n : ℝ) * R)) = (n : ℝ) * R := by
        unfold log2; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hl]
      linarith
    constructor
    · have : ((n : ℝ) * R - 1) / (n : ℝ) = R - 1 / (n : ℝ) := by field_simp [hn_r.ne']
      rw [← this]; exact div_le_div_of_nonneg_right hlog_ge hn_r.le
    · exact (div_le_iff₀ hn_r).2 (by linarith)
  have ⟨hR1_low, hR1_up⟩ := hrate_bounds R₁' hach.1
  have ⟨hR2_low, hR2_up⟩ := hrate_bounds R₂' hach.2.1
  have h1n_le : 1 / (n : ℝ) ≤ ε / 8 := by
    have hn_ge : (8 / ε : ℝ) < (n : ℝ) := by
      have h1 : (Nat.ceil (8 / ε) + 1 : ℕ) ≤ n := le_max_right _ _
      have h2 : (8 / ε : ℝ) ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (8 / ε) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    rw [div_le_div_iff₀ hn_r (by norm_num : (0 : ℝ) < 8)]
    have := (div_lt_iff₀ hε).1 hn_ge; linarith
  have hbe_div : binaryEntropy (code.avgError W) / (n : ℝ) ≤ 1 / (n : ℝ) :=
    div_le_div_of_nonneg_right (binaryEntropy_le_one (code.avgError_nonneg W) (code.avgError_le_one W)) hn_r.le
  have hfano1_le : fanoTerm n M₁ (code.avgError W) ≤ ε / 2 := by
    unfold fanoTerm
    have hlog_nn : 0 ≤ log2 (M₁ : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁_pos)) (Real.log_pos one_lt_two).le
    have hpe_log : code.avgError W * log2 (M₁ : ℝ) / (n : ℝ) ≤ η * R₁' := by
      rw [mul_div_assoc]
      exact mul_le_mul hPe_le hR1_up (div_nonneg hlog_nn hn_r.le) hη.le
    have hηR : η * R₁' ≤ ε / 4 := by
      have h1 : η ≤ ε / (4 * (R₁' + R₂' + 2)) := min_le_left _ _
      have hden : 0 < 4 * (R₁' + R₂' + 2) := by have := hach.1; have := hach.2.1; positivity
      have h2 : η * (4 * (R₁' + R₂' + 2)) ≤ ε := (le_div_iff₀ hden).1 h1
      have := hach.1; have := hach.2.1; nlinarith
    rw [add_div]; linarith
  have hfano2_le : fanoTerm n M₂ (code.avgError W) ≤ ε / 2 := by
    unfold fanoTerm
    have hlog_nn : 0 ≤ log2 (M₂ : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂_pos)) (Real.log_pos one_lt_two).le
    have hpe_log : code.avgError W * log2 (M₂ : ℝ) / (n : ℝ) ≤ η * R₂' := by
      rw [mul_div_assoc]
      exact mul_le_mul hPe_le hR2_up (div_nonneg hlog_nn hn_r.le) hη.le
    have hηR : η * R₂' ≤ ε / 4 := by
      have h1 : η ≤ ε / (4 * (R₁' + R₂' + 2)) := min_le_left _ _
      have hden : 0 < 4 * (R₁' + R₂' + 2) := by have := hach.1; have := hach.2.1; positivity
      have h2 : η * (4 * (R₁' + R₂' + 2)) ≤ ε := (le_div_iff₀ hden).1 h1
      have := hach.1; have := hach.2.1; nlinarith
    rw [add_div]; linarith
  -- Extend code.joint W with J^n drawn independently from (chJ W WJ)^n given X^n
  let J0 := code.joint W
  let Jext := extCodeJoint W WJ code
  have hfano2 := code.fano_receiver2 W hn_pos
  have ⟨hgap_nn, _, _, _, hleakK⟩ := corner_structure W hn_pos code
  -- Data processing: I(M₂; J^n) ≤ I(M₂; K^n)
  have hdpi_n : mutualInfo (Jext.map fun z => (z.1.1.2, z.2)) ≤
      mutualInfo (J0.map fun z => (z.1.2, fun i => kappa W (z.2.1 i))) := by
    let PKn : ProbDist (Fin M₂ × (Fin n → RowClass W)) := J0.map fun z => (z.1.2, fun i => kappa W (z.2.1 i))
    have hmap : Jext.map (fun z => (z.1.1.2, z.2)) =
        ((dmcPrecomp (WJ.power n) Prod.snd).joint PKn).map fun z => (z.1.1, z.2) := by
      refine probDist_eq_of_toVec ?_; funext ⟨m2, jn⟩
      simp only [toVec, ProbDist.map, Jext, extCodeJoint, DMC.joint, dmcPrecomp, PKn, chJ, DMC.power]
      have hlhs : ∑ z : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) × (Fin n → J),
            (if (z.1.1.2, z.2) = (m2, jn) then J0.pmf z.1 * ∏ k, WJ.trans (kappa W (z.1.2.1 k)) (z.2 k) else 0) =
          ∑ t : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
            if t.1.2 = m2 then J0.pmf t * ∏ k, WJ.trans (kappa W (t.2.1 k)) (jn k) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single jn]
        · by_cases hm : t.1.2 = m2 <;> simp [hm]
        · intro j' _ hj'; simp [hj']
        · simp
      have hrhs : ∑ z : (Fin M₂ × (Fin n → RowClass W)) × (Fin n → J),
            (if (z.1.1, z.2) = (m2, jn) then
              (∑ t : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
                if (t.1.2, fun i => kappa W (t.2.1 i)) = z.1 then J0.pmf t else 0) *
                ∏ k, WJ.trans (z.1.2 k) (z.2 k) else 0) =
          ∑ t : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
            if t.1.2 = m2 then J0.pmf t * ∏ k, WJ.trans (kappa W (t.2.1 k)) (jn k) else 0 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m2]
        · have hinner : ∀ kn : Fin n → RowClass W,
              ∑ j' : Fin n → J, (if (m2, j') = (m2, jn) then
                (∑ t : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
                  if (t.1.2, fun i => kappa W (t.2.1 i)) = (m2, kn) then J0.pmf t else 0) *
                  ∏ k, WJ.trans (kn k) (j' k) else 0) =
              ∑ t : (Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂),
                if (t.1.2, fun i => kappa W (t.2.1 i)) = (m2, kn) then
                  J0.pmf t * ∏ k, WJ.trans (kappa W (t.2.1 k)) (jn k) else 0 := fun kn => by
            rw [Finset.sum_eq_single jn]
            · simp only [↓reduceIte, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases hc : (t.1.2, fun i => kappa W (t.2.1 i)) = (m2, kn)
              · have hk : (fun i => kappa W (t.2.1 i)) = kn := (Prod.mk.inj hc).2
                simp only [hc, ↓reduceIte]; congr 1
                exact Finset.prod_congr rfl fun k _ => by rw [← congr_fun hk k]
              · simp only [hc, ↓reduceIte, zero_mul]
            · intro j' _ hj'; simp [hj']
            · simp
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single (fun i => kappa W (t.2.1 i))]
          · by_cases hm : t.1.2 = m2 <;> simp [hm]
          · intro kn _ hkn; by_cases hc : (t.1.2, fun i => kappa W (t.2.1 i)) = (m2, kn)
            · exact (hkn (Prod.mk.inj hc).2.symm).elim
            · rw [ite_eq_right hc]
          · simp
        · intro m' _ hm'; refine Finset.sum_eq_zero fun kn _ => Finset.sum_eq_zero fun j' _ => by simp [hm']
        · simp
      convert hlhs.trans hrhs.symm
    rw [hmap]
    let JPK := (dmcPrecomp (WJ.power n) Prod.snd).joint PKn
    have hmarkov := condMutualInfo_channel_markov (WJ.power n) PKn
    have hnn := condMutualInfo_nonneg (JPK.map fun z => (z.1.1, z.1.2, z.2))
    have hPK_eq : PKn = JPK.map fun z => (z.1.1, z.1.2) := by
      refine probDist_eq_of_toVec ?_; funext ⟨m2, kn⟩
      simp only [toVec, ProbDist.map, JPK, DMC.joint, dmcPrecomp]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (m2, kn)]
      · simp [← Finset.mul_sum, (WJ.power n).sum_one]
      · intro mk _ hmk; refine Finset.sum_eq_zero fun jn _ => by simp [hmk]
      · simp
    change mutualInfo (JPK.map fun z => (z.1.1, z.2)) ≤ mutualInfo PKn
    rw [hPK_eq]; unfold mutualInfo; unfold condMutualInfo at hmarkov hnn
    simp only [probDist_fst_eq_map, probDist_snd_eq_map, map_comp_eq, Function.comp_def] at hmarkov hnn ⊢
    have e1 : shannonEntropy (JPK.map fun z => (z.1.1, z.2, z.1.2)) =
        shannonEntropy (JPK.map fun z => (z.1.1, z.1.2, z.2)) := by
      let e : Fin M₂ × (Fin n → J) × (Fin n → RowClass W) ≃ Fin M₂ × (Fin n → RowClass W) × (Fin n → J) :=
        { toFun := fun t => (t.1, t.2.2, t.2.1)
          invFun := fun t => (t.1, t.2.2, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e2 : shannonEntropy (JPK.map fun z => (z.2, z.1.2)) =
        shannonEntropy (JPK.map fun z => (z.1.2, z.2)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    linarith
  -- Step B: Csiszár-sum single-letterization on Jext
  let P_MYJ : ProbDist (Fin M₂ × (Fin n → Y₂) × (Fin n → J)) :=
    Jext.map fun z => (z.1.1.2, fun i => (z.1.2.2 i).2, z.2)
  have hY2_eq : P_MYJ.map (fun t => (t.1, t.2.1)) = J0.map (fun z => (z.1.2, fun i => (z.2.2 i).2)) := by
    unfold P_MYJ; rw [map_comp_eq]
    refine probDist_eq_of_toVec ?_; funext ⟨m2, y2⟩
    simp only [toVec, ProbDist.map, Function.comp_def, Jext, extCodeJoint]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : (t.1.2, fun i => (t.2.2 i).2) = (m2, y2)
    · simp only [hc, ↓reduceIte, ← Finset.mul_sum, ((chJ W WJ).power n).sum_one, mul_one]; rfl
    · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
  have hJ_eq : P_MYJ.map (fun t => (t.1, t.2.2)) = Jext.map (fun z => (z.1.1.2, z.2)) := by
    unfold P_MYJ; rw [map_comp_eq]; rfl
  have hcs := csiszar_diff_identity P_MYJ
  rw [hY2_eq, hJ_eq] at hcs
  -- For each i : Fin n, bound the i-th Csiszár term by a convex combination of GJFunc W WJ with mean P_{X_i}
  let PXi : Fin n → ProbDist X := fun i => J0.map fun z => z.2.1 i
  have hterm_le : ∀ i : Fin n,
      ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
        (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧ (∀ x, ∑ l, w l * (q l).pmf x = (PXi i).pmf x) ∧
        condMutualInfo (P_MYJ.map fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))) -
        condMutualInfo (P_MYJ.map fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2))) ≤
        ∑ l, w l * GJFunc W WJ (q l) := fun i => single_letter_csiszar_bound W WJ code i
  -- Step C: Average over i : Fin n with pBar = (1/n) ∑_i PXi i
  let pBar : ProbDist X :=
    { pmf := fun x => (1 / (n : ℝ)) * ∑ i : Fin n, (PXi i).pmf x
      nonneg := fun x => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (PXi i).nonneg x)
      sum_one := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [(PXi _).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_r.ne'] }
  -- Bound (1/n) * (I(M₂; Y₂^n) - I(M₂; J^n)) ≤ concaveEnv (GJFunc W WJ) pBar
  have havg_GJ : (1 / (n : ℝ)) * (mutualInfo (J0.map fun z => (z.1.2, fun i => (z.2.2 i).2)) -
      mutualInfo (Jext.map fun z => (z.1.1.2, z.2))) ≤ concaveEnv (GJFunc W WJ) pBar := by
    choose r w q hw0 hw1 hmean hle using hterm_le
    -- Combine the n finite convex decompositions into a single convex decomposition of pBar!
    let idxType := Σ i : Fin n, Fin (r i)
    let eI := Fintype.equivFin idxType
    let wAll : Fin (Fintype.card idxType) → ℝ := fun k => (1 / (n : ℝ)) * w (eI.symm k).1 (eI.symm k).2
    let qAll : Fin (Fintype.card idxType) → ProbDist X := fun k => q (eI.symm k).1 (eI.symm k).2
    have hbdd_GJ : BddAbove (Set.range (GJFunc W WJ)) := by
      obtain ⟨M, hM⟩ := ((isCompact_simplex X).image_of_continuousOn (continuousOn_GJFunc W WJ)).bddAbove
      exact ⟨M, by rintro _ ⟨u, rfl⟩; exact hM ⟨toVec u, toVec_mem_simplex u, by simp [toVec_mem_simplex, ofSimplex_toVec]⟩⟩
    have hcomb := convexComb_le_concaveEnv hbdd_GJ pBar wAll qAll
      (fun k => mul_nonneg (by positivity) (hw0 _ _))
      (by
        have h1 : ∑ k : Fin (Fintype.card idxType), wAll k = ∑ p : idxType, (1 / (n : ℝ)) * w p.1 p.2 :=
          Finset.sum_nbij (fun k => eI.symm k) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eI.symm.injective h) (fun p _ => ⟨eI p, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
        rw [h1, Fintype.sum_sigma]
        have h2 : ∀ i : Fin n, ∑ l : Fin (r i), (1 / (n : ℝ)) * w i l = 1 / (n : ℝ) := fun i => by
          rw [← Finset.mul_sum, hw1 i, mul_one]
        simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_r.ne'])
      (fun x => by
        have h1 : ∑ k : Fin (Fintype.card idxType), wAll k * (qAll k).pmf x =
            ∑ p : idxType, (1 / (n : ℝ)) * (w p.1 p.2 * (q p.1 p.2).pmf x) :=
          Finset.sum_nbij (fun k => eI.symm k) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eI.symm.injective h) (fun p _ => ⟨eI p, Finset.mem_univ _, by simp⟩) (fun _ _ => by ring)
        rw [h1, Fintype.sum_sigma]
        simp_rw [← Finset.mul_sum, hmean]; rfl)
    have hsum_all : ∑ k : Fin (Fintype.card idxType), wAll k * GJFunc W WJ (qAll k) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ l : Fin (r i), w i l * GJFunc W WJ (q i l) := by
      have h1 : ∑ k : Fin (Fintype.card idxType), wAll k * GJFunc W WJ (qAll k) =
          ∑ p : idxType, (1 / (n : ℝ)) * (w p.1 p.2 * GJFunc W WJ (q p.1 p.2)) :=
        Finset.sum_nbij (fun k => eI.symm k) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eI.symm.injective h) (fun p _ => ⟨eI p, Finset.mem_univ _, by simp⟩) (fun _ _ => by ring)
      rw [h1, Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hcs]
    have hle_sum : (1 / (n : ℝ)) * ∑ i : Fin n,
        (condMutualInfo (P_MYJ.map fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))) -
         condMutualInfo (P_MYJ.map fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2)))) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ l : Fin (r i), w i l * GJFunc W WJ (q i l) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hle i) (by positivity)
    linarith
  -- Step D: Lower bound I_{Y₁}(pBar) ≥ C₁ W - δ₁ using concavity of I_{Y₁} + Fano for receiver 1
  have hIY1_pBar : C₁ W - δ₁ ≤ (marginalFst W).mutualInfo pBar := by
    -- Concavity of I_{Y₁}: (1/n) ∑ I_{Y₁}(PXi i) ≤ I_{Y₁}(pBar) via mi_aux_channel_eq_sub_sum on uniform Q : Fin n
    let P_QX : ProbDist (Fin n × X) :=
      { pmf := fun ix => (1 / (n : ℝ)) * (PXi ix.1).pmf ix.2
        nonneg := fun ix => mul_nonneg (by positivity) ((PXi ix.1).nonneg ix.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have h2 : ∀ i : Fin n, ∑ x : X, (1 / (n : ℝ)) * (PXi i).pmf x = 1 / (n : ℝ) := fun i => by
            rw [← Finset.mul_sum, (PXi i).sum_one, mul_one]
          simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_r.ne'] }
    have hPQX_fst : ∀ i : Fin n, P_QX.fst.pmf i = 1 / (n : ℝ) := fun i => by
      simp only [ProbDist.fst, P_QX, ← Finset.mul_sum, (PXi i).sum_one, mul_one]
    have hPQX_snd : P_QX.snd = pBar := by
      refine probDist_eq_of_toVec ?_; funext x
      simp only [toVec, ProbDist.snd, P_QX, pBar, Finset.mul_sum]
    have hPQX_cond : ∀ i : Fin n, (hi : 0 < P_QX.fst.pmf i) → condDist P_QX i hi = PXi i := fun i hi => by
      refine probDist_eq_of_toVec ?_; funext x
      simp only [toVec, condDist, P_QX, hPQX_fst i]; field_simp [hn_r.ne']
    have hconc := mi_aux_channel_eq_sub_sum (marginalFst W) P_QX
    rw [hPQX_snd] at hconc
    have hnn_IQ := mutualInfo_nonneg (((dmcPrecomp (marginalFst W) Prod.snd).joint P_QX).map fun z => (z.1.1, z.2))
    have hsum_I1 : (1 / (n : ℝ)) * ∑ i : Fin n, (marginalFst W).mutualInfo (PXi i) ≤ (marginalFst W).mutualInfo pBar := by
      have heq : ∑ i : Fin n, (if h : 0 < P_QX.fst.pmf i then P_QX.fst.pmf i * (marginalFst W).mutualInfo (condDist P_QX i h) else 0) =
          (1 / (n : ℝ)) * ∑ i : Fin n, (marginalFst W).mutualInfo (PXi i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : 0 < P_QX.fst.pmf i := by rw [hPQX_fst i]; positivity
        rw [dite_eq_left hi, hPQX_cond i hi, hPQX_fst i]
      linarith
    -- Memoryless subadditivity: I(X^n; Y₁^n) ≤ ∑_i I(X_i; Y₁_i) and Fano: log₂ M₁ - n * fanoTerm ≤ I(M₁; Y₁^n) ≤ I(X^n; Y₁^n)
    have hfano1 : log2 (M₁ : ℝ) - mutualInfo (J0.map fun z => (z.1.1, fun i => (z.2.2 i).1)) ≤
        (n : ℝ) * fanoTerm n M₁ (code.avgError W) := by
      have hf := code.fano_joint_err W
      dsimp only at hf
      let P1 := J0.map fun z => (z.1.1, fun i => (z.2.2 i).1)
      have : Nonempty (Fin M₁) := ⟨⟨0, code.hM₁⟩⟩
      have hM₁_unif : P1.fst = ProbDist.uniform := by
        refine probDist_eq_of_toVec ?_; funext m₁
        rw [probDist_fst_eq_map]; dsimp only [P1]; rw [map_comp_eq]
        simp only [toVec, ProbDist.map, Function.comp_def, J0, RandBCCode.joint, ProbDist.uniform, Fintype.card_fin]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single m₁]
        · dsimp only
          trans (∑ _m₂ : Fin M₂, (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ))
          · refine Finset.sum_congr rfl fun m₂ _ => ?_
            simp only [↓reduceIte]
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one,
              ← Finset.mul_sum, (code.enc m₁ m₂).sum_one, mul_one]
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            have hM₁r : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr code.hM₁.ne'
            have hM₂r : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr code.hM₂.ne'
            field_simp [hM₁r, hM₂r]
        · intro m₁' _ hm₁'; refine Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun xy _ => by simp [hm₁']
        · simp
      have hH_M1 : shannonEntropy P1.fst = log2 (M₁ : ℝ) := by
        rw [hM₁_unif, shannonEntropy_uniform, Fintype.card_fin]
      have hmi_eq : log2 (M₁ : ℝ) - mutualInfo P1 = condEntropy P1 := by
        rw [← hH_M1]; unfold mutualInfo condEntropy; ring
      have hmul : (n : ℝ) * fanoTerm n M₁ (code.avgError W) =
          binaryEntropy (code.avgError W) + code.avgError W * log2 (M₁ : ℝ) := by
        unfold fanoTerm; exact mul_div_cancel₀ _ hn_r.ne'
      rw [hmul]; change log2 (M₁ : ℝ) - mutualInfo P1 ≤ _; rw [hmi_eq]; exact hf
    have hsubadd := dmcPower_mutualInfo_le_sum (marginalFst W) n (J0.map fun z => z.2.1)
    have hXY1_eq : J0.map (fun z => (z.2.1, fun i => (z.2.2 i).1)) =
        ((marginalFst W).power n).joint (J0.map fun z => z.2.1) := code.joint_X_Y1 W
    have hM1_le_X : mutualInfo (J0.map fun z => (z.1.1, fun i => (z.2.2 i).1)) ≤
        mutualInfo (J0.map fun z => (z.2.1, fun i => (z.2.2 i).1)) :=
      code_mi_M1_Y1_le_X_Y1 W code
    have hPX_i : ∀ i : Fin n, (J0.map fun z => z.2.1).map (fun x => x i) = PXi i := fun i => by
      unfold PXi; rw [map_comp_eq]; rfl
    have hsum_eq : ∑ i : Fin n, (marginalFst W).mutualInfo ((J0.map fun z => z.2.1).map fun x => x i) =
        ∑ i : Fin n, (marginalFst W).mutualInfo (PXi i) := Finset.sum_congr rfl fun i _ => by rw [hPX_i i]
    have hX_le : mutualInfo (J0.map fun z => (z.2.1, fun i => (z.2.2 i).1)) ≤
        ∑ i : Fin n, (marginalFst W).mutualInfo (PXi i) := by
      rw [hXY1_eq, ← hsum_eq]; exact hsubadd
    have hdiv : (log2 (M₁ : ℝ) - (n : ℝ) * fanoTerm n M₁ (code.avgError W)) / (n : ℝ) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, (marginalFst W).mutualInfo (PXi i) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hn_r.le
    have hleft : (log2 (M₁ : ℝ) - (n : ℝ) * fanoTerm n M₁ (code.avgError W)) / (n : ℝ) =
        log2 (M₁ : ℝ) / (n : ℝ) - fanoTerm n M₁ (code.avgError W) := by
      rw [sub_div, mul_div_cancel_left₀ _ hn_r.ne']
    have hε_le : ε ≤ δ₁ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  -- Step E: Combine everything!
  have hGJ_near : concaveEnv (GJFunc W WJ) pBar ≤ concaveEnv (GJFunc W WJ) pstar + δ / 4 :=
    hnear_cap pBar hIY1_pBar
  have hgap_lt : C₁ W - log2 (M₁ : ℝ) / (n : ℝ) + fanoTerm n M₁ (code.avgError W) < δ₂ := by
    have hε_le : ε ≤ δ₂ / 4 := min_le_right _ _
    linarith
  have heta_lt : etaHat W (C₁ W - log2 (M₁ : ℝ) / (n : ℝ) + fanoTerm n M₁ (code.avgError W)) < δ / 4 := by
    have hdist_eta := hnear_eta hgap_nn (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hgap_nn]; exact hgap_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (etaHat_nonneg W hgap_nn)] at hdist_eta
    exact hdist_eta
  have hR2_step : log2 (M₂ : ℝ) / (n : ℝ) - fanoTerm n M₂ (code.avgError W) ≤
      concaveEnv (GJFunc W WJ) pBar + etaHat W (C₁ W - log2 (M₁ : ℝ) / (n : ℝ) + fanoTerm n M₁ (code.avgError W)) := by
    have h1 : (log2 (M₂ : ℝ) - (n : ℝ) * fanoTerm n M₂ (code.avgError W)) / (n : ℝ) =
        log2 (M₂ : ℝ) / (n : ℝ) - fanoTerm n M₂ (code.avgError W) := by
      rw [sub_div, mul_div_cancel_left₀ _ hn_r.ne']
    rw [← h1, div_le_iff₀ hn_r]
    have h2 : mutualInfo (J0.map fun z => (z.1.2, fun i => (z.2.2 i).2)) -
        mutualInfo (Jext.map fun z => (z.1.1.2, z.2)) ≤ (n : ℝ) * concaveEnv (GJFunc W WJ) pBar := by
      have := mul_le_mul_of_nonneg_left havg_GJ hn_r.le
      rw [← mul_assoc, mul_one_div_cancel hn_r.ne', one_mul] at this
      exact this
    linarith
  have hε_le_δ : ε ≤ δ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  linarith

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
