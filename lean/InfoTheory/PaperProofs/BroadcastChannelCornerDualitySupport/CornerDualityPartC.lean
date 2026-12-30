import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CornerDualityPartB

/-!
# Theorem 2 (`thm:duality`, Parts (b) and (c)): UV Corner, Marton Corner Minimax, and Cardinality Bounds

Proves:
1. **Theorem 2(b)** (`corner_duality_part_b`): Exact UV outer bound corner
   `UV*(W) = max_{p ∈ P₁*} min { g(p), D(p) }`.
2. **Finite-dimensional Hahn–Banach minimax** (`mTilde_eq_mStar`) in `ℝ × ℝ`, avoiding
   weak-* topology and external Sion axioms.
3. **Direct Carathéodory boundary attainment** (`caratheodory_simplex_attained`,
   `caratheodory_pair_attained`) giving `|V| ≤ |X|` and `|W| ≤ |X| + 1`.
4. **Theorem 2(c)** (`corner_duality_part_c`): Exact Marton corner
   `R₂^M(W) = max_{p ∈ P₁*} m*(p)`, closure invariance, `U = K` WLOG, and attainment inside
   the pre-closure Marton region with `|U| = |K|`, `|W| ≤ |X| + 1`, `|V| ≤ |X|`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-! ### Helper: `P₁*` is nonempty and compact, and `I(X; Y₁ | U) = I(K; Y₁ | U)` -/

lemma capAchievingSet_nonempty {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) : (capAchievingSet W).Nonempty := by
  obtain ⟨v, hv, hvmax⟩ := (isCompact_simplex X).exists_isMaxOn (simplex_nonempty X)
    (continuous_dmcMIVec (marginalFst W)).continuousOn
  refine ⟨ofSimplex hv, ?_⟩
  unfold capAchievingSet C₁ DMC.capacity
  apply le_antisymm
  · exact dmc_mutualInfo_le_capacity _ _
  · refine csSup_le (capacity_set_nonempty (marginalFst W)) ?_
    rintro r ⟨p, rfl⟩
    rw [← dmcMIVec_toVec, ← dmcMIVec_toVec, toVec_ofSimplex]
    exact hvmax (toVec_mem_simplex p)

/-- For any `U - X - Y₁` Markov chain, `H(K | U) ≤ η̂(I(X; Y₁ | U))`. -/
lemma modulus_condEntropy_le_of_aux_X {U X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (U × X)) :
    let J := (dmcPrecomp (marginalFst W) Prod.snd).joint P
    condEntropy (P.map fun ux => (kappa W ux.2, ux.1)) ≤
      etaHat W (condMutualInfo (J.map fun z => (z.1.2, z.2, z.1.1))) := by
  classical
  intro J
  let P_UK : ProbDist (U × RowClass W) := P.map fun ux => (ux.1, kappa W ux.2)
  have hmod := modulus_condEntropy_le W P_UK
  have hswap : P_UK.map Prod.swap = P.map fun ux => (kappa W ux.2, ux.1) := by
    rw [map_comp_eq]; rfl
  rw [hswap] at hmod
  -- Show I(K; Y₁ | U) = I(X; Y₁ | U) using condMutualInfo_channel_eq_sum and marginalFst_mutualInfo_eq_reducedCh!
  have hMI_eq : condMutualInfo (((dmcPrecomp (reducedCh W) Prod.snd).joint P_UK).map fun z => (z.1.2, z.2, z.1.1)) =
      condMutualInfo (J.map fun z => (z.1.2, z.2, z.1.1)) := by
    rw [condMutualInfo_channel_eq_sum (reducedCh W) P_UK, condMutualInfo_channel_eq_sum (marginalFst W) P]
    have hfst : P_UK.fst = P.fst := by
      refine probDist_eq_of_toVec ?_; funext u
      simp only [toVec, ProbDist.fst, P_UK, ProbDist.map]; rw [Finset.sum_comm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (kappa W x)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
      · intro u' _ hu'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hu']
      · simp
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < P.fst.pmf u
    · have hu' : 0 < P_UK.fst.pmf u := by rwa [hfst]
      rw [dif_pos hu', dif_pos hu, hfst, marginalFst_mutualInfo_eq_reducedCh W (condDist P u hu)]
      congr 2
      refine probDist_eq_of_toVec ?_; funext k
      have hden : P_UK.fst.pmf u = P.fst.pmf u := congr_arg (fun Q => Q.pmf u) hfst
      simp only [toVec, condDist]
      rw [hden]
      simp only [ProbDist.map, P_UK]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u, Finset.sum_div]
      · refine Finset.sum_congr rfl fun x _ => by by_cases hk : kappa W x = k <;> simp [hk]
      · intro u' _ hu''; refine Finset.sum_eq_zero fun x _ => by simp [hu'']
      · simp
    · have hu' : ¬ 0 < P_UK.fst.pmf u := by rwa [hfst]
      rw [dif_neg hu', dif_neg hu]
  dsimp only at hmod
  rwa [hMI_eq] at hmod

/-! ### Theorem 2(b): Exact UV outer bound corner -/

/-- **Theorem 2(b) (`thm:duality`)**: Exact characterization of the Nair–El Gamal UV corner
as the endpoint minimum `UV*(W) = max_{p ∈ P₁*} min { g(p), D(p) }`. -/
theorem corner_duality_part_b {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    cornerUV W = sSup { v : ℝ | ∃ p ∈ capAchievingSet W, v = min (gFunc W p) (DFunc W p) } := by
  classical
  have hP1_ne := capAchievingSet_nonempty W
  have hUV_bdd_set : BddAbove { v : ℝ | ∃ p ∈ capAchievingSet W, v = min (gFunc W p) (DFunc W p) } := by
    obtain ⟨M, hM⟩ := (bddAbove_of_continuous_on_simplex (continuous_gVec W) (fun q => (gVec_toVec W q).symm)).1
    exact ⟨M, by rintro _ ⟨p, -, rfl⟩; exact (min_le_left _ _).trans (hM ⟨p, rfl⟩)⟩
  have hUV_ne_set : { v : ℝ | ∃ p ∈ capAchievingSet W, v = min (gFunc W p) (DFunc W p) }.Nonempty := by
    obtain ⟨p, hp⟩ := hP1_ne; exact ⟨min (gFunc W p) (DFunc W p), p, hp, rfl⟩
  have hC1_nn : 0 ≤ C₁ W := capacity_nonneg _
  have hg_nn : ∀ p : ProbDist X, 0 ≤ gFunc W p := fun p => condMutualInfo_nonneg _
  have hD_nn : ∀ p : ProbDist X, 0 ≤ DFunc W p := fun p => by
    unfold DFunc
    linarith [convexEnv_le (bddAbove_of_continuous_on_simplex (continuous_f12Vec W) (fun q => (f12Vec_toVec W q).symm)).2 p]
  -- Achievability: for any p ∈ P₁*, (C₁ W, min (gFunc W p) (DFunc W p)) ∈ uvOuterBound W
  have hach : ∀ p ∈ capAchievingSet W, (C₁ W, min (gFunc W p) (DFunc W p)) ∈ uvOuterBound W := by
    intro p hp
    apply subset_closure
    -- Attain Vex(f₁₂)(p) by a finite convex comb of size kV
    have hcont_neg : Continuous (fun v : X → ℝ => -f12Vec W v) := (continuous_f12Vec W).neg
    have heq_neg : ∀ q : ProbDist X, -f12Func W q = -f12Vec W (toVec q) := fun q => by rw [f12Vec_toVec]
    obtain ⟨kV, wV, qV, hwV0, hwV1, hmeanV, hvalV⟩ :=
      (mem_convexHull_graph_iff heq_neg p _).1 (concaveEnv_attained hcont_neg heq_neg p)
    let eK := Fintype.equivFin (RowClass W)
    let kU := Fintype.card (RowClass W)
    -- Choose U = eK (kappa W X) and V independent of U given X with P(v, x) = wV v * (qV v).pmf x
    let Puvx : ProbDist (Fin kU × Fin kV × X) :=
      { pmf := fun ⟨u, v, x⟩ => if eK (kappa W x) = u then wV v * (qV v).pmf x else 0
        nonneg := fun ⟨u, v, x⟩ => by
          dsimp only; split_ifs; exact mul_nonneg (hwV0 v) ((qV v).nonneg x); exact le_rfl
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          have h1 : ∀ v : Fin kV, ∑ u : Fin kU, ∑ x : X,
              (if eK (kappa W x) = u then wV v * (qV v).pmf x else 0) = wV v := fun v => by
            rw [Finset.sum_comm]
            have h2 : ∀ x : X, ∑ u : Fin kU, (if eK (kappa W x) = u then wV v * (qV v).pmf x else 0) =
                wV v * (qV v).pmf x := fun x => by simp
            simp_rw [h2, ← Finset.mul_sum, (qV v).sum_one, mul_one]
          simp_rw [h1, hwV1] }
    refine ⟨hC1_nn, le_min (hg_nn p) (hD_nn p), kU, kV, Puvx, ?_⟩
    intro joint IUY₁ IVY₂ IXY₁_V IXY₂_U
    -- Marginal of X is p
    have hPx : Puvx.map (fun t => t.2.2) = p := by
      refine probDist_eq_of_toVec ?_; funext x
      simp only [toVec, ProbDist.map, Puvx]
      rw [← hmeanV x]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ v : Fin kV, ∑ u : Fin kU, ∑ x' : X,
          (if x' = x then if eK (kappa W x') = u then wV v * (qV v).pmf x' else 0 else 0) =
          wV v * (qV v).pmf x := fun v => by
        rw [Finset.sum_comm, Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun u _ => by simp [hx']
        · simp
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => h1 v
    -- 1. I(U; Y₁) = I(K; Y₁) = I(X; Y₁) = C₁
    have hIUY1 : IUY₁ = C₁ W := by
      rw [← hp, marginalFst_mutualInfo_eq_reducedCh W p]
      unfold IUY₁ DMC.mutualInfo
      -- Map U = eK(K) back to K via eK.symm
      have heq_joint : (joint.map fun z => (z.1.1, z.2.1)).map (Prod.map eK.symm id) =
          (reducedCh W).joint (p.map (kappa W)) := by
        rw [map_comp_eq]
        refine probDist_eq_of_toVec ?_; funext ⟨k, y1⟩
        simp only [toVec, ProbDist.map, DMC.joint, Function.comp_def, Prod.map, Puvx, joint]
        conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hlhs : ∑ u : Fin kU, ∑ vx : Fin kV × X, ∑ y : Y₁ × Y₂,
            (if (eK.symm u, y.1) = (k, y1) then
              (if eK (kappa W vx.2) = u then wV vx.1 * (qV vx.1).pmf vx.2 else 0) * W.trans vx.2 y
            else 0) =
            (∑ x : X, if kappa W x = k then p.pmf x else 0) * (reducedCh W).trans k y1 := by
          rw [Finset.sum_eq_single (eK k)]
          · simp only [Equiv.symm_apply_apply]
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hk : kappa W x = k
            · simp only [hk, ↓reduceIte]
              have hW1 : ∑ y : Y₁ × Y₂, (if y.1 = y1 then W.trans x y else 0) = (reducedCh W).trans k y1 := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
                · simp only [↓reduceIte]; rw [← hk, reducedCh_trans_kappa]; rfl
                · intro y' _ hy; refine Finset.sum_eq_zero fun y2 _ => by simp [hy]
                · simp
              rw [← hmeanV x, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← hW1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by by_cases hy : y.1 = y1 <;> simp [hy]
            · have hne : eK (kappa W x) ≠ eK k := fun h => hk (eK.injective h)
              simp only [hk, hne, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun y _ => by simp
          · intro u _ hu
            refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => ?_
            have : eK.symm u ≠ k := fun h => hu (by rw [← h, Equiv.apply_symm_apply])
            simp [this]
          · simp
        exact hlhs
      have hinj : Function.Injective (Prod.map eK.symm (id : Y₁ → Y₁)) :=
        Function.Injective.prodMap eK.symm.injective Function.injective_id
      rw [← heq_joint]
      -- mutualInfo invariant under Prod.map equiv id
      have hmi_inv : mutualInfo ((joint.map fun z => (z.1.1, z.2.1)).map (Prod.map eK.symm id)) =
          mutualInfo (joint.map fun z => (z.1.1, z.2.1)) := by
        unfold mutualInfo
        rw [shannonEntropy_map_of_injective _ hinj]
        have hf : ((joint.map fun z => (z.1.1, z.2.1)).map (Prod.map eK.symm id)).fst =
            (joint.map fun z => (z.1.1, z.2.1)).fst.map eK.symm := by
          refine probDist_eq_of_toVec ?_; funext k
          simp only [toVec, ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hk : eK.symm u = k
          · simp only [hk, ↓reduceIte]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single y]; simp [hk]; intro y' _ hy; simp [Ne.symm hy]; simp
          · simp only [hk, ↓reduceIte]
            refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => by simp [hk]
        have hs : ((joint.map fun z => (z.1.1, z.2.1)).map (Prod.map eK.symm id)).snd =
            (joint.map fun z => (z.1.1, z.2.1)).snd := by
          refine probDist_eq_of_toVec ?_; funext y
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single (eK.symm u)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
          · intro y' _ hy; refine Finset.sum_eq_zero fun k _ => by simp [hy]
          · simp
        rw [hf, hs, shannonEntropy_map_of_injective _ eK.symm.injective]
      exact hmi_inv.symm
    -- 2. I(X; Y₂ | U) = I(X; Y₂ | K) = g(p)
    have hIXY2_U : IXY₂_U = gFunc W p := by
      unfold IXY₂_U gFunc
      have hmap : (joint.map fun z => (z.1.2.2, z.2.2, z.1.1)).map (fun t => (t.1, t.2.1, eK.symm t.2.2)) =
          ((marginalSnd W).joint p).map (fun xy => (xy.1, xy.2, kappa W xy.1)) := by
        rw [map_comp_eq]
        refine probDist_eq_of_toVec ?_; funext ⟨x, y2, k⟩
        simp only [toVec, ProbDist.map, DMC.joint, Function.comp_def, Puvx, joint, marginalSnd]
        conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (eK k)]
        · simp only [Equiv.symm_apply_apply]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
          · by_cases hk : kappa W x = k
            · simp only [hk, ↓reduceIte]
              conv_rhs => rw [Fintype.sum_prod_type]
              symm
              rw [Finset.sum_eq_single x]
              · rw [Finset.sum_eq_single y2]
                · simp only [Prod.mk.injEq, hk, ↓reduceIte, ← hmeanV x, Finset.sum_mul]
                  symm
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2]
                  · simp [Finset.mul_sum]
                  · intro y' _ hy; refine Finset.sum_eq_zero fun y1 _ => by simp [hy]
                  · simp
                · intro y' _ hy; simp [hy]
                · simp
              · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
              · simp
            · have hne : eK (kappa W x) ≠ eK k := fun h => hk (eK.injective h)
              have hL0 : ∑ v : Fin kV, ∑ y : Y₁ × Y₂,
                  (if (x, y.2, k) = (x, y2, k) then (if eK (kappa W x) = eK k then wV v * (qV v).pmf x else 0) * W.trans x y else 0) = 0 :=
                Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun y _ => by simp [hne]
              have hR0 : ∑ xy : X × Y₂, (if (xy.1, xy.2, kappa W xy.1) = (x, y2, k) then p.pmf xy.1 * ∑ y1 : Y₁, W.trans xy.1 (y1, xy.2) else 0) = 0 :=
                Finset.sum_eq_zero fun xy _ => by
                  by_cases hc : (xy.1, xy.2, kappa W xy.1) = (x, y2, k)
                  · simp only [Prod.mk.injEq] at hc; exact (hk (hc.1 ▸ hc.2.2)).elim
                  · simp [hc]
              trans (0 : ℝ)
              · convert hL0
              · convert hR0.symm
          · intro x' _ hx; refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun y _ => by simp [hx]
          · simp
        · intro u _ hu; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => ?_
          have : eK.symm u ≠ k := fun h => hu (by rw [← h, Equiv.apply_symm_apply])
          simp [this]
        · simp
      rw [← hmap]
      -- condMutualInfo invariant under injective relabeling of 3rd coordinate
      have hinj3 : Function.Injective (fun t : X × Y₂ × Fin kU => (t.1, t.2.1, eK.symm t.2.2)) :=
        fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
          (eK.symm.injective (Prod.mk.inj (Prod.mk.inj h).2).2))
      unfold condMutualInfo
      rw [shannonEntropy_map_of_injective _ hinj3]
      simp only [map_comp_eq, Function.comp_def]
      have h1 : (joint.map fun z => (z.1.2.2, eK.symm z.1.1)) =
          (joint.map fun z => (z.1.2.2, z.1.1)).map (Prod.map id eK.symm) := by rw [map_comp_eq]; rfl
      have h2 : (joint.map fun z => (z.2.2, eK.symm z.1.1)) =
          (joint.map fun z => (z.2.2, z.1.1)).map (Prod.map id eK.symm) := by rw [map_comp_eq]; rfl
      have h3 : (joint.map fun z => eK.symm z.1.1) =
          (joint.map fun z => z.1.1).map eK.symm := by rw [map_comp_eq]; rfl
      rw [h1, h2, h3,
          shannonEntropy_map_of_injective _ (Function.Injective.prodMap Function.injective_id eK.symm.injective),
          shannonEntropy_map_of_injective _ (Function.Injective.prodMap Function.injective_id eK.symm.injective),
          shannonEntropy_map_of_injective _ eK.symm.injective]
    -- 3. I(V; Y₂) + I(X; Y₁ | V) = C₁ + D(p) and I(V; Y₂) ≥ D(p)
    let P_VX : ProbDist (Fin kV × X) :=
      { pmf := fun vx => wV vx.1 * (qV vx.1).pmf vx.2
        nonneg := fun vx => mul_nonneg (hwV0 vx.1) ((qV vx.1).nonneg vx.2)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (qV _).sum_one, mul_one, hwV1] }
    have hPVX_snd : P_VX.snd = p := probDist_eq_of_toVec (funext fun x => hmeanV x)
    have hPVX_fst : ∀ v, P_VX.fst.pmf v = wV v := fun v => by
      simp only [ProbDist.fst, P_VX, ← Finset.mul_sum, (qV v).sum_one, mul_one]
    have hIVY2_eq : IVY₂ = mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint P_VX).map fun z => (z.1.1, z.2)) := by
      unfold IVY₂; congr 1
      refine probDist_eq_of_toVec ?_; funext ⟨v, y2⟩
      simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, Puvx, P_VX, joint, marginalSnd]
      have h1 : ∀ x : X, ∑ u : Fin kU, ∑ v' : Fin kV, ∑ y : Y₁ × Y₂,
          (if (v', y.2) = (v, y2) then
            (if eK (kappa W x) = u then wV v' * (qV v').pmf x else 0) * W.trans x y
          else 0) =
          wV v * (qV v).pmf x * ∑ y1 : Y₁, W.trans x (y1, y2) := fun x => by
        rw [Finset.sum_eq_single (eK (kappa W x))]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single v]
          · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2]
            · simp [Finset.mul_sum]
            · intro y' _ hy; refine Finset.sum_eq_zero fun y1 _ => by simp [hy]
            · simp
          · intro v' _ hv'; refine Finset.sum_eq_zero fun y _ => by simp [hv']
          · simp
        · intro u _ hu; refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hu]
        · simp
      have hlhs_rw : (∑ u : Fin kU, ∑ vx : Fin kV × X, ∑ y : Y₁ × Y₂,
          if (vx.1, y.2) = (v, y2) then
            (if eK (kappa W vx.2) = u then wV vx.1 * (qV vx.1).pmf vx.2 else 0) * W.trans vx.2 y
          else 0) =
          ∑ x : X, ∑ u : Fin kU, ∑ v' : Fin kV, ∑ y : Y₁ × Y₂,
            if (v', y.2) = (v, y2) then
              (if eK (kappa W x) = u then wV v' * (qV v').pmf x else 0) * W.trans x y
            else 0 := by
        have hstep1 : ∀ u : Fin kU, (∑ vx : Fin kV × X, ∑ y : Y₁ × Y₂,
            if (vx.1, y.2) = (v, y2) then
              (if eK (kappa W vx.2) = u then wV vx.1 * (qV vx.1).pmf vx.2 else 0) * W.trans vx.2 y
            else 0) =
            ∑ x : X, ∑ v' : Fin kV, ∑ y : Y₁ × Y₂,
              if (v', y.2) = (v, y2) then
                (if eK (kappa W x) = u then wV v' * (qV v').pmf x else 0) * W.trans x y
              else 0 := fun u => by rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [hstep1]
        exact Finset.sum_comm
      have hrhs_rw : (∑ x : X, ∑ v' : Fin kV, ∑ y : Y₂,
          if (v', y) = (v, y2) then wV v' * (qV v').pmf x * ∑ y1 : Y₁, W.trans x (y1, y) else 0) =
          ∑ x : X, wV v * (qV v).pmf x * ∑ y1 : Y₁, W.trans x (y1, y2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single y2]; simp; intro y' _ hy; simp [hy]; simp
        · intro v' _ hv'; refine Finset.sum_eq_zero fun y _ => by simp [hv']
        · simp
      have htot : (∑ u : Fin kU, ∑ vx : Fin kV × X, ∑ y : Y₁ × Y₂,
          if (vx.1, y.2) = (v, y2) then
            (if eK (kappa W vx.2) = u then wV vx.1 * (qV vx.1).pmf vx.2 else 0) * W.trans vx.2 y
          else 0) =
          ∑ vx : Fin kV × X, ∑ y : Y₂,
            if (vx.1, y) = (v, y2) then wV vx.1 * (qV vx.1).pmf vx.2 * ∑ y1 : Y₁, W.trans vx.2 (y1, y) else 0 := by
        rw [hlhs_rw]
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [hrhs_rw]
        exact Finset.sum_congr rfl fun x _ => h1 x
      conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      convert htot
    have hIXY1_V_eq : IXY₁_V = condMutualInfo (((dmcPrecomp (marginalFst W) Prod.snd).joint P_VX).map fun z => (z.1.2, z.2, z.1.1)) := by
      unfold IXY₁_V; congr 1
      refine probDist_eq_of_toVec ?_; funext ⟨x, y1, v⟩
      simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, Puvx, P_VX, joint, marginalFst]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single (eK (kappa W x))]
      · simp only [↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v, Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (v, x), Finset.sum_eq_single y1]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
            · simp [Finset.mul_sum]
            · intro y' _ hy; refine Finset.sum_eq_zero fun y2 _ => by simp [hy]
            · simp
          · intro y' _ hy; simp [hy]
          · simp
          · intro vx _ hvx; refine Finset.sum_eq_zero fun y' _ => ?_
            by_cases hc : (vx.2, y', vx.1) = (x, y1, v)
            · simp only [Prod.mk.injEq] at hc; exact (hvx (Prod.ext hc.2.2 hc.1)).elim
            · simp [hc]
          · simp
        · intro x' _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
        · simp
        · intro v' _ hv'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ => by simp [hv']
        · simp
      · intro u _ hu; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hc : (vx.2, y.1, vx.1) = (x, y1, v)
        · simp only [Prod.mk.injEq] at hc; rw [if_pos (Prod.ext hc.1 (Prod.ext hc.2.1 hc.2.2)), hc.1]; simp [Ne.symm hu]
        · simp [hc]
      · simp
    have hD_eval : IVY₂ + IXY₁_V = C₁ W + DFunc W p := by
      rw [hIVY2_eq, hIXY1_V_eq, mi_aux_channel_eq_sub_sum (marginalSnd W) P_VX,
        condMutualInfo_channel_eq_sum (marginalFst W) P_VX, hPVX_snd, ← hp]
      have hcond_eq : ∀ v (h : 0 < P_VX.fst.pmf v), condDist P_VX v h = qV v := fun v h => by
        refine probDist_eq_of_toVec ?_; funext x
        simp only [toVec, condDist, hPVX_fst, P_VX]
        exact mul_div_cancel_left₀ _ (by rw [← hPVX_fst v]; exact h.ne')
      have hsum_eq : (∑ v : Fin kV, if h : 0 < P_VX.fst.pmf v then P_VX.fst.pmf v * (marginalFst W).mutualInfo (condDist P_VX v h) else 0) -
          (∑ v : Fin kV, if h : 0 < P_VX.fst.pmf v then P_VX.fst.pmf v * (marginalSnd W).mutualInfo (condDist P_VX v h) else 0) =
          -∑ v : Fin kV, wV v * f12Func W (qV v) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : 0 < P_VX.fst.pmf v
        · rw [dif_pos h, dif_pos h, hcond_eq v h, hPVX_fst v]; unfold f12Func; ring
        · rw [dif_neg h, dif_neg h]
          have hw0 : wV v = 0 := by rw [← hPVX_fst v]; exact le_antisymm (not_lt.mp h) (P_VX.fst.nonneg v)
          simp [hw0]
      simp only [mul_neg, Finset.sum_neg_distrib] at hvalV
      unfold DFunc convexEnv
      have hf12 : f12Func W p = (marginalSnd W).mutualInfo p - (marginalFst W).mutualInfo p := rfl
      linarith
    have hIVY2_ge : DFunc W p ≤ IVY₂ := by
      have hle : IXY₁_V ≤ C₁ W := by
        rw [hIXY1_V_eq, condMutualInfo_channel_eq_sum (marginalFst W) P_VX]
        calc ∑ v : Fin kV, (if h : 0 < P_VX.fst.pmf v then P_VX.fst.pmf v * (marginalFst W).mutualInfo (condDist P_VX v h) else 0)
            ≤ ∑ v : Fin kV, P_VX.fst.pmf v * C₁ W := Finset.sum_le_sum fun v _ => by
              split_ifs with h
              · exact mul_le_mul_of_nonneg_left (dmc_mutualInfo_le_capacity _ _) h.le
              · have h0 : P_VX.fst.pmf v = 0 := le_antisymm (not_lt.mp h) (P_VX.fst.nonneg v)
                rw [h0, zero_mul]
          _ = C₁ W := by rw [← Finset.sum_mul, P_VX.fst.sum_one, one_mul]
      linarith
    exact ⟨by linarith, (min_le_right _ _).trans hIVY2_ge, by linarith [min_le_left (gFunc W p) (DFunc W p)],
      by linarith [min_le_right (gFunc W p) (DFunc W p)]⟩
  -- Converse: any (C₁ W, R₂) ∈ uvOuterBound W satisfies R₂ ≤ sSup_{p ∈ P₁*} min (g(p), D(p))
  have hconv : ∀ R₂ : ℝ, 0 ≤ R₂ → (C₁ W, R₂) ∈ uvOuterBound W →
      R₂ ≤ sSup { v : ℝ | ∃ p ∈ capAchievingSet W, v = min (gFunc W p) (DFunc W p) } := by
    intro R₂ hR₂0 hmem
    -- Extract sequence (R₁_n, R₂_n) in pre-closure UV region converging to (C₁ W, R₂)
    rw [uvOuterBound, Metric.mem_closure_iff] at hmem
    have hex : ∀ n : ℕ, ∃ (R₁' R₂' : ℝ) (kU kV : ℕ) (Puvx : ProbDist (Fin kU × Fin kV × X)),
        |R₁' - C₁ W| < 1 / ((n : ℝ) + 1) ∧ |R₂' - R₂| < 1 / ((n : ℝ) + 1) ∧
        let joint : ProbDist ((Fin kU × Fin kV × X) × (Y₁ × Y₂)) :=
          { pmf := fun z => Puvx.pmf z.1 * W.trans z.1.2.2 z.2
            nonneg := fun z => mul_nonneg (Puvx.nonneg z.1) (W.nonneg z.1.2.2 z.2)
            sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, W.sum_one, mul_one, Puvx.sum_one] }
        R₁' ≤ mutualInfo (joint.map fun z => (z.1.1, z.2.1)) ∧
        R₁' + R₂' ≤ mutualInfo (joint.map fun z => (z.1.1, z.2.1)) + condMutualInfo (joint.map fun z => (z.1.2.2, z.2.2, z.1.1)) ∧
        R₁' + R₂' ≤ mutualInfo (joint.map fun z => (z.1.2.1, z.2.2)) + condMutualInfo (joint.map fun z => (z.1.2.2, z.2.1, z.1.2.1)) := by
      intro n
      obtain ⟨⟨r1, r2⟩, ⟨_, _, kU, kV, Puvx, hc⟩, hd⟩ := hmem (1 / ((n : ℝ) + 1)) (by positivity)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
      exact ⟨r1, r2, kU, kV, Puvx, by rw [abs_sub_comm]; exact hd.1, by rw [abs_sub_comm]; exact hd.2, hc.1, hc.2.2.1, hc.2.2.2⟩
    choose R₁' R₂' kU kV Puvx hR1_d hR2_d hU1 hU3 hU4 using hex
    let px : ℕ → ProbDist X := fun n => (Puvx n).map fun t => t.2.2
    -- Extract convergent subsequence px (φ n) → p* ∈ simplex X
    obtain ⟨pvec, hpvec, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_simplex X).tendsto_subseq (fun n => toVec_mem_simplex (px n))
    let pstar := ofSimplex hpvec
    have hε_lim : Filter.Tendsto (fun n => (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    -- For each n: I(X; Y₁)_{px n} ≥ C₁ - ε_n, R₂'_n ≤ g(px n) + ε_n + η̂(ε_n), R₂'_n ≤ D(px n) + ε_n
    have hstep : ∀ n : ℕ,
        let ε := (1 : ℝ) / ((n : ℝ) + 1)
        C₁ W - ε ≤ (marginalFst W).mutualInfo (px n) ∧
        R₂' n ≤ gFunc W (px n) + ε + etaHat W ε ∧
        R₂' n ≤ DFunc W (px n) + ε := by
      intro n ε
      have hε_pos : 0 < ε := by positivity
      let joint : ProbDist ((Fin (kU n) × Fin (kV n) × X) × (Y₁ × Y₂)) :=
        { pmf := fun z => (Puvx n).pmf z.1 * W.trans z.1.2.2 z.2
          nonneg := fun z => mul_nonneg ((Puvx n).nonneg z.1) (W.nonneg z.1.2.2 z.2)
          sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, W.sum_one, mul_one, (Puvx n).sum_one] }
      have hR1_ge : C₁ W - ε ≤ R₁' n := by linarith [(abs_lt.mp (hR1_d n)).1]
      -- I(U; Y₁) ≤ I(X; Y₁)_{px n} ≤ C₁
      let P_UX : ProbDist (Fin (kU n) × X) := (Puvx n).map fun t => (t.1, t.2.2)
      have hPUX_snd : P_UX.snd = px n := by
        refine probDist_eq_of_toVec ?_; funext x
        simp only [toVec, ProbDist.snd, P_UX, px, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single t.1]; simp; intro u _ hu; simp [Ne.symm hu]; simp
      have hIUY1_eq : mutualInfo (joint.map fun z => (z.1.1, z.2.1)) =
          mutualInfo (((dmcPrecomp (marginalFst W) Prod.snd).joint P_UX).map fun z => (z.1.1, z.2)) := by
        congr 1; refine probDist_eq_of_toVec ?_; funext ⟨u, y1⟩
        simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, P_UX, joint, marginalFst]
        conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u]
        · symm; rw [Finset.sum_eq_single u]
          · symm
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            symm; rw [Finset.sum_eq_single y1]
            · symm
              have hpx_u : ∑ t : Fin (kU n) × Fin (kV n) × X, (if (t.1, t.2.2) = (u, x) then (Puvx n).pmf t else 0) =
                  ∑ v : Fin (kV n), (Puvx n).pmf (u, v, x) := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
                · rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
                · intro u' _ hu'; refine Finset.sum_eq_zero fun vx _ => by simp [hu']
                · simp
              simp only [↓reduceIte]
              refine (?_ : _ = (∑ v : Fin (kV n), (Puvx n).pmf (u, v, x)) * ∑ a : Y₂, W.trans x (y1, a)).trans
                (congr_arg (· * ∑ a : Y₂, W.trans x (y1, a)) (by convert hpx_u.symm))
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
              · simp [Finset.mul_sum]
              · intro y' _ hy; refine Finset.sum_eq_zero fun y2 _ => by simp [hy]
              · simp
            · intro y' _ hy; simp [hy]
            · simp
          · intro u' _ hu'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hu']
          · simp
        · intro u' _ hu'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hu']
        · simp
      have hIUY1_decomp := mi_aux_channel_eq_sub_sum (marginalFst W) P_UX
      rw [← condMutualInfo_channel_eq_sum (marginalFst W) P_UX, hPUX_snd] at hIUY1_decomp
      have hIXY1_U_nn := condMutualInfo_nonneg (((dmcPrecomp (marginalFst W) Prod.snd).joint P_UX).map fun z => (z.1.2, z.2, z.1.1))
      have hIXY1_le : (marginalFst W).mutualInfo (px n) ≤ C₁ W := dmc_mutualInfo_le_capacity _ _
      have hIXY1_ge : C₁ W - ε ≤ (marginalFst W).mutualInfo (px n) := by
        have := hU1 n; rw [hIUY1_eq, hIUY1_decomp] at this; linarith
      have hIXY1_U_le : condMutualInfo (((dmcPrecomp (marginalFst W) Prod.snd).joint P_UX).map fun z => (z.1.2, z.2, z.1.1)) ≤ ε := by
        have := hU1 n; rw [hIUY1_eq, hIUY1_decomp] at this; linarith
      -- Lemma 1(c): H(K | U) ≤ η̂(ε)
      have hHK_U : condEntropy (P_UX.map fun ux => (kappa W ux.2, ux.1)) ≤ etaHat W ε :=
        (modulus_condEntropy_le_of_aux_X W P_UX).trans (etaHat_mono W hIXY1_U_nn hIXY1_U_le)
      -- Bound I(X; Y₂ | U) ≤ H(K | U) + g(px n)
      have hIXY2_U_le : condMutualInfo (joint.map fun z => (z.1.2.2, z.2.2, z.1.1)) ≤
          condEntropy (P_UX.map fun ux => (kappa W ux.2, ux.1)) + gFunc W (px n) := by
        -- Let J2 = (dmcPrecomp (marginalSnd W) Prod.snd).joint P_UX
        let J2 := (dmcPrecomp (marginalSnd W) Prod.snd).joint P_UX
        have hJ2_eq : joint.map (fun z => (z.1.2.2, z.2.2, z.1.1)) = J2.map (fun z => (z.1.2, z.2, z.1.1)) := by
          refine probDist_eq_of_toVec ?_; funext ⟨x, y2, u⟩
          simp only [toVec, ProbDist.map, J2, DMC.joint, dmcPrecomp, P_UX, joint, marginalSnd]
          conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single u]
          · symm; rw [Finset.sum_eq_single (u, x), Finset.sum_eq_single y2]
            · symm; simp only [↓reduceIte]
              have hpx_u : ∑ t : Fin (kU n) × Fin (kV n) × X, (if (t.1, t.2.2) = (u, x) then (Puvx n).pmf t else 0) =
                  ∑ v : Fin (kV n), (Puvx n).pmf (u, v, x) := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
                · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun v _ => by
                    rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
                · intro u' _ hu'; refine Finset.sum_eq_zero fun vx _ => by simp [hu']
                · simp
              refine (?_ : _ = (∑ v : Fin (kV n), (Puvx n).pmf (u, v, x)) * ∑ a : Y₁, W.trans x (a, y2)).trans
                (congr_arg (· * ∑ a : Y₁, W.trans x (a, y2)) (by convert hpx_u.symm))
              rw [Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
              · refine Finset.sum_congr rfl fun v _ => ?_
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2]
                · simp [Finset.mul_sum]
                · intro y' _ hy; refine Finset.sum_eq_zero fun y1 _ => by simp [hy]
                · simp
              · intro x' _ hx; refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun y _ => by simp [hx]
              · simp
            · intro y' _ hy; simp [hy]
            · simp
            · intro ux _ hux; refine Finset.sum_eq_zero fun y' _ => ?_
              by_cases hc : (ux.2, y', ux.1) = (x, y2, u)
              · simp only [Prod.mk.injEq] at hc; exact (hux (Prod.ext hc.2.2 hc.1)).elim
              · simp [hc]
            · simp
          · intro u' _ hu'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hu']
          · simp
        rw [hJ2_eq]
        -- I(X; Y₂ | U) = I(K; Y₂ | U) + I(X; Y₂ | K, U) ≤ H(K | U) + I(X; Y₂ | K) = H(K | U) + g(px n)!
        -- Because I(K; Y₂ | U) ≤ H(K | U) (since H(K | U, Y₂) ≥ 0) and
        -- I(X; Y₂ | K, U) = H(Y₂ | K, U) - H(Y₂ | X) ≤ H(Y₂ | K) - H(Y₂ | X) = g(px n) (since I(U; Y₂ | K) ≥ 0 and U - X - Y₂)!
        have h1 : 0 ≤ condEntropy (J2.map fun z => (kappa W z.1.2, (z.1.1, z.2))) := condEntropy_nonneg _
        have h2 : 0 ≤ condMutualInfo (J2.map fun z => (z.1.1, z.2, kappa W z.1.2)) := condMutualInfo_nonneg _
        have hmarkov : condMutualInfo (J2.map fun z => (z.1.1, z.2, z.1.2)) = 0 :=
          condMutualInfo_channel_markov (marginalSnd W) P_UX
        -- Express gFunc W (px n) in terms of J2
        have hg_J2 : gFunc W (px n) = condMutualInfo (J2.map fun z => (z.1.2, z.2, kappa W z.1.2)) := by
          unfold gFunc; congr 1
          rw [← hPUX_snd]
          refine probDist_eq_of_toVec ?_; funext ⟨x, y, k⟩
          simp only [toVec, ProbDist.map, DMC.joint, ProbDist.snd, J2, dmcPrecomp]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single y]
            · by_cases hk : kappa W x = k
              · simp only [Prod.mk.injEq, hk, ↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_eq_single x]
                · rw [Finset.sum_eq_single y]; simp [hk]; intro y' _ hy; simp [hy]; simp
                · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
                · simp
              · simp only [Prod.mk.injEq, hk, and_false, ↓reduceIte]
                symm
                refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
                by_cases hx' : x' = x
                · subst hx'; simp [hk]
                · simp [hx']
            · intro y' _ hy; simp [hy]
            · simp
          · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
          · simp
        rw [hg_J2]
        -- Combine entropy terms: I(X; Y₂ | U) - H(K | U) - I(X; Y₂ | K)
        -- = -H(K | U, Y₂) - I(U; Y₂ | K) + I(U; Y₂ | X) ≤ 0!
        have hKU_eq : P_UX.map (fun ux => (kappa W ux.2, ux.1)) = J2.map (fun z => (kappa W z.1.2, z.1.1)) := by
          refine probDist_eq_of_toVec ?_; funext ⟨k, u⟩
          simp only [toVec, ProbDist.map, J2, DMC.joint, dmcPrecomp]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ux _ => ?_
          by_cases hc : (kappa W ux.2, ux.1) = (k, u)
          · simp [hc, ← Finset.mul_sum, (marginalSnd W).sum_one]
          · simp [hc]
        rw [hKU_eq]
        unfold condMutualInfo at h2 hmarkov ⊢
        unfold condEntropy at h1 ⊢
        simp only [map_comp_eq, Function.comp_def] at h1 h2 hmarkov ⊢
        -- Align all entropy terms via bijections/injections
        have hi1 : shannonEntropy (J2.map fun z => (z.1.2, kappa W z.1.2)) = shannonEntropy (J2.map fun z => z.1.2) := by
          have hinj : Function.Injective (fun x : X => (x, kappa W x)) := fun a b h => (Prod.mk.inj h).1
          have hmap : J2.map (fun z => (z.1.2, kappa W z.1.2)) = (J2.map fun z => z.1.2).map (fun x => (x, kappa W x)) := by
            rw [map_comp_eq]; rfl
          rw [hmap, shannonEntropy_map_of_injective _ hinj]
        have hi2 : shannonEntropy (J2.map fun z => (z.1.2, z.2, kappa W z.1.2)) = shannonEntropy (J2.map fun z => (z.2, z.1.2)) := by
          let f : Y₂ × X → X × Y₂ × RowClass W := fun p => (p.2, p.1, kappa W p.2)
          have hinj : Function.Injective f := fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1
          have hmap : J2.map (fun z => (z.1.2, z.2, kappa W z.1.2)) = (J2.map fun z => (z.2, z.1.2)).map f := by
            rw [map_comp_eq]; rfl
          rw [hmap, shannonEntropy_map_of_injective _ hinj]
        have e1 : shannonEntropy (J2.map fun z => (z.1.2, z.1.1)) = shannonEntropy (J2.map fun z => (z.1.1, z.1.2)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        have e2 : shannonEntropy (J2.map fun z => (z.1.2, z.2, z.1.1)) = shannonEntropy (J2.map fun z => (z.1.1, z.2, z.1.2)) := by
          let e : X × Y₂ × Fin (kU n) ≃ Fin (kU n) × Y₂ × X :=
            { toFun := fun t => (t.2.2, t.2.1, t.1)
              invFun := fun t => (t.2.2, t.2.1, t.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have e3 : shannonEntropy (J2.map fun z => (kappa W z.1.2, z.1.1, z.2)) =
            shannonEntropy (J2.map fun z => (z.1.1, z.2, kappa W z.1.2)) := by
          let e : RowClass W × Fin (kU n) × Y₂ ≃ Fin (kU n) × Y₂ × RowClass W :=
            { toFun := fun t => (t.2.1, t.2.2, t.1)
              invFun := fun t => (t.2.2, t.1, t.2.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
        have e4 : shannonEntropy (J2.map fun z => (kappa W z.1.2, z.1.1)) =
            shannonEntropy (J2.map fun z => (z.1.1, kappa W z.1.2)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        have hs1 : (J2.map fun z => (kappa W z.1.2, z.1.1, z.2)).snd = J2.map fun z => (z.1.1, z.2) := by
          refine probDist_eq_of_toVec ?_; funext uy
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (kappa W z.1.2)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
        have hs2 : (J2.map fun z => (kappa W z.1.2, z.1.1)).snd = J2.map fun z => z.1.1 := by
          refine probDist_eq_of_toVec ?_; funext u
          simp only [toVec, ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (kappa W z.1.2)]; simp; intro k _ hk; simp [Ne.symm hk]; simp
        have e5 : shannonEntropy (J2.map fun z => (z.2, z.1.1)) = shannonEntropy (J2.map fun z => (z.1.1, z.2)) := by
          rw [← shannonEntropy_swap, map_comp_eq]; rfl
        simp only [hi1, hi2, e1, e2, e3, e4, e5, hs1, hs2] at h1 h2 hmarkov ⊢
        linarith
      -- Bound R₂'_n ≤ g(px n) + ε + η̂(ε) from (eq:uv3)
      have hR2_g : R₂' n ≤ gFunc W (px n) + ε + etaHat W ε := by
        have h3 := hU3 n
        have hIU_le : mutualInfo (joint.map fun z => (z.1.1, z.2.1)) ≤ C₁ W := by
          rw [hIUY1_eq, hIUY1_decomp]; linarith
        linarith
      -- Bound R₂'_n ≤ D(px n) + ε from (eq:uv4)
      have hR2_D : R₂' n ≤ DFunc W (px n) + ε := by
        let P_VX : ProbDist (Fin (kV n) × X) := (Puvx n).map fun t => (t.2.1, t.2.2)
        have hPVX_snd : P_VX.snd = px n := by
          refine probDist_eq_of_toVec ?_; funext x
          simp only [toVec, ProbDist.snd, P_VX, px, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hx : t.2.2 = x
          · simp only [hx, ↓reduceIte]
            rw [Finset.sum_eq_single t.2.1]; simp; intro v _ hv; simp [Ne.symm hv]; simp
          · simp only [hx, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => by simp [Prod.ext_iff, hx]
        have hD_le := variational_f12_le_DFunc W P_VX
        rw [hPVX_snd] at hD_le
        -- Rewrite I(V; Y₂) + I(X; Y₁ | V) = I(V; Y₂) - I(V; Y₁) + I(X; Y₁) ≤ D(px n) + C₁
        have hJ_VX_Y2 : joint.map (fun z => (z.1.2.1, z.2.2)) =
            ((dmcPrecomp W Prod.snd).joint P_VX).map (fun z => (z.1.1, z.2.2)) := by
          refine probDist_eq_of_toVec ?_; funext ⟨v, y2⟩
          simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, P_VX, joint]
          conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          symm; rw [Finset.sum_eq_single v]
          · symm
            have h1 : ∀ x : X, ∑ t : Fin (kU n) × Fin (kV n) × X, (if (t.2.1, t.2.2) = (v, x) then (Puvx n).pmf t else 0) =
                ∑ u : Fin (kU n), (Puvx n).pmf (u, v, x) := fun x => by
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
              · rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
              · intro v' _ hv'; refine Finset.sum_eq_zero fun x' _ => by simp [hv']
              · simp
            have hL : (∑ u : Fin (kU n), ∑ vx : Fin (kV n) × X, ∑ y : Y₁ × Y₂,
                if (vx.1, y.2) = (v, y2) then (Puvx n).pmf (u, vx) * W.trans vx.2 y else 0) =
                ∑ x : X, (∑ u : Fin (kU n), (Puvx n).pmf (u, v, x)) * ∑ y : Y₁ × Y₂, (if y.2 = y2 then W.trans x y else 0) := by
              have hstep1 : ∀ u : Fin (kU n), (∑ vx : Fin (kV n) × X, ∑ y : Y₁ × Y₂,
                  if (vx.1, y.2) = (v, y2) then (Puvx n).pmf (u, vx) * W.trans vx.2 y else 0) =
                  ∑ x : X, (Puvx n).pmf (u, v, x) * ∑ y : Y₁ × Y₂, (if y.2 = y2 then W.trans x y else 0) := fun u => by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
                · refine Finset.sum_congr rfl fun x _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by by_cases hy : y.2 = y2 <;> simp [hy]
                · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hv']
                · simp
              simp_rw [hstep1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
            have hR : (∑ x : X, ∑ y : Y₁ × Y₂,
                if (v, y.2) = (v, y2) then (∑ t : Fin (kU n) × Fin (kV n) × X, if (t.2.1, t.2.2) = (v, x) then (Puvx n).pmf t else 0) * W.trans x y else 0) =
                ∑ x : X, (∑ u : Fin (kU n), (Puvx n).pmf (u, v, x)) * ∑ y : Y₁ × Y₂, (if y.2 = y2 then W.trans x y else 0) := by
              refine Finset.sum_congr rfl fun x _ => by
                rw [h1 x, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by by_cases hy : y.2 = y2 <;> simp [hy]
            refine (?_ : _ = ∑ x : X, (∑ u : Fin (kU n), (Puvx n).pmf (u, v, x)) *
                ∑ y : Y₁ × Y₂, (if y.2 = y2 then W.trans x y else 0)).trans ?_
            · convert hL
            · convert hR.symm
          · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hv']
          · simp
        have hJ_VX_XY1 : condMutualInfo (joint.map fun z => (z.1.2.2, z.2.1, z.1.2.1)) =
            (marginalFst W).mutualInfo (px n) -
            mutualInfo (((dmcPrecomp W Prod.snd).joint P_VX).map fun z => (z.1.1, z.2.1)) := by
          have h1 := mi_aux_channel_eq_sub_sum (marginalFst W) P_VX
          rw [← condMutualInfo_channel_eq_sum (marginalFst W) P_VX, hPVX_snd] at h1
          have hJ1_eq : ((dmcPrecomp W Prod.snd).joint P_VX).map (fun z => (z.1.1, z.2.1)) =
              ((dmcPrecomp (marginalFst W) Prod.snd).joint P_VX).map (fun z => (z.1.1, z.2)) := by
            have h := joint_map_fst_eq W P_VX Prod.snd ((dmcPrecomp W Prod.snd).joint P_VX) (fun _ => rfl)
            have h1' : (((dmcPrecomp W Prod.snd).joint P_VX).map fun z => (z.1.1, z.2.1)) =
                (((dmcPrecomp W Prod.snd).joint P_VX).map fun z => (z.1, z.2.1)).map (Prod.map Prod.fst id) := by
              rw [map_comp_eq]; rfl
            rw [h1', h]; rfl
          have hJ1_cmi : joint.map (fun z => (z.1.2.2, z.2.1, z.1.2.1)) =
              ((dmcPrecomp (marginalFst W) Prod.snd).joint P_VX).map (fun z => (z.1.2, z.2, z.1.1)) := by
            refine probDist_eq_of_toVec ?_; funext ⟨x, y1, v⟩
            simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, P_VX, joint, marginalFst]
            conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            conv_rhs => rw [Fintype.sum_prod_type]
            symm; rw [Finset.sum_eq_single (v, x), Finset.sum_eq_single y1]
            · symm; simp only [↓reduceIte]
              have h1' : ∑ t : Fin (kU n) × Fin (kV n) × X, (if (t.2.1, t.2.2) = (v, x) then (Puvx n).pmf t else 0) =
                  ∑ u : Fin (kU n), (Puvx n).pmf (u, v, x) := by
                rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => ?_
                rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
                · rw [Finset.sum_eq_single x]; simp; intro x' _ hx; simp [hx]; simp
                · intro v' _ hv'; refine Finset.sum_eq_zero fun x' _ => by simp [hv']
                · simp
              refine (?_ : _ = (∑ u : Fin (kU n), (Puvx n).pmf (u, v, x)) * ∑ a : Y₂, W.trans x (y1, a)).trans
                (congr_arg (· * ∑ a : Y₂, W.trans x (y1, a)) (by convert h1'.symm))
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
              · rw [Finset.sum_eq_single x]
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
                  · simp [Finset.mul_sum]
                  · intro y' _ hy; refine Finset.sum_eq_zero fun y2 _ => by simp [hy]
                  · simp
                · intro x' _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
                · simp
              · intro v' _ hv'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ => by simp [hv']
              · simp
            · intro y' _ hy; simp [hy]
            · simp
            · intro vx _ hvx; refine Finset.sum_eq_zero fun y' _ => ?_
              by_cases hc : (vx.2, y', vx.1) = (x, y1, v)
              · simp only [Prod.mk.injEq] at hc; exact (hvx (Prod.ext hc.2.2 hc.1)).elim
              · simp [hc]
            · simp
          rw [hJ1_cmi, hJ1_eq]; linarith
        have h4 := hU4 n
        rw [hJ_VX_Y2, hJ_VX_XY1] at h4
        linarith
      exact ⟨hIXY1_ge, hR2_g, hR2_D⟩
    -- Take limits along subsequence φ n: pstar ∈ P₁*, R₂ ≤ g(pstar), R₂ ≤ D(pstar)
    have hpstar_P1 : pstar ∈ capAchievingSet W := by
      unfold capAchievingSet
      apply le_antisymm (dmc_mutualInfo_le_capacity _ _)
      have hmi_lim : Filter.Tendsto (fun n => dmcMIVec (marginalFst W) (toVec (px (φ n))))
          Filter.atTop (𝓝 (dmcMIVec (marginalFst W) pvec)) :=
        (continuous_dmcMIVec (marginalFst W)).continuousAt.tendsto.comp hφ_lim
      have hlhs_lim : Filter.Tendsto (fun n => C₁ W - (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1))
          Filter.atTop (𝓝 (C₁ W)) := by simpa using (tendsto_const_nhds (x := C₁ W)).sub hε_lim
      have hle := le_of_tendsto_of_tendsto hlhs_lim hmi_lim (Filter.Eventually.of_forall fun n => by
        dsimp only; rw [dmcMIVec_toVec]; exact (hstep (φ n)).1)
      change C₁ W ≤ (marginalFst W).mutualInfo pstar
      rwa [← dmcMIVec_toVec, toVec_ofSimplex]
    have hR2_lim : Filter.Tendsto (fun n => R₂' (φ n)) Filter.atTop (𝓝 R₂) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_lim δ hδ
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 := hR2_d (φ n)
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      linarith
    have hR2_le_g : R₂ ≤ gFunc W pstar := by
      have hg_lim : Filter.Tendsto (fun n => gVec W (toVec (px (φ n)))) Filter.atTop (𝓝 (gVec W pvec)) :=
        (continuous_gVec W).continuousAt.tendsto.comp hφ_lim
      have heta_lim : Filter.Tendsto (fun n => etaHat W (1 / (((φ n : ℕ) : ℝ) + 1))) Filter.atTop (𝓝 0) :=
        (etaHat_tendsto_zero W).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
          (Filter.Eventually.of_forall fun _ => show (0 : ℝ) ≤ 1 / (((φ _ : ℕ) : ℝ) + 1) by positivity))
      have hrhs_lim : Filter.Tendsto (fun n => gVec W (toVec (px (φ n))) +
          1 / (((φ n : ℕ) : ℝ) + 1) + etaHat W (1 / (((φ n : ℕ) : ℝ) + 1)))
          Filter.atTop (𝓝 (gVec W pvec)) := by
        simpa using (hg_lim.add hε_lim).add heta_lim
      have hle := le_of_tendsto_of_tendsto hR2_lim hrhs_lim (Filter.Eventually.of_forall fun n => by
        dsimp only; rw [gVec_toVec]; exact (hstep (φ n)).2.1)
      rwa [← gVec_toVec, toVec_ofSimplex]
    have hR2_le_D : R₂ ≤ DFunc W pstar := by
      have hcont_D : ContinuousOn (fun v : X → ℝ => if h : v ∈ simplex X then DFunc W (ofSimplex h) else 0) (simplex X) := by
        have h1 := continuousOn_concaveEnv (f := fun q => -f12Func W q) (fvec := fun v => -f12Vec W v)
          (continuous_f12Vec W).neg (fun q => by rw [f12Vec_toVec])
        have h2 : ContinuousOn (f12Vec W) (simplex X) := (continuous_f12Vec W).continuousOn
        refine (h2.add h1).congr fun v hv => ?_
        simp only [Pi.add_apply, hv, ↓reduceDIte, DFunc, convexEnv]
        rw [← f12Vec_toVec, toVec_ofSimplex]; ring
      have hD_lim : Filter.Tendsto (fun n => DFunc W (px (φ n))) Filter.atTop (𝓝 (DFunc W pstar)) := by
        have h1 := (hcont_D pvec hpvec).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Filter.Eventually.of_forall fun n => toVec_mem_simplex (px (φ n))))
        simpa [Function.comp_def, toVec_mem_simplex, ofSimplex_toVec, hpvec, pstar] using h1
      have hrhs_lim : Filter.Tendsto (fun n => DFunc W (px (φ n)) + 1 / (((φ n : ℕ) : ℝ) + 1))
          Filter.atTop (𝓝 (DFunc W pstar)) := by simpa using hD_lim.add hε_lim
      exact le_of_tendsto_of_tendsto hR2_lim hrhs_lim (Filter.Eventually.of_forall fun n => (hstep (φ n)).2.2)
    exact (le_min hR2_le_g hR2_le_D).trans (le_csSup hUV_bdd_set ⟨pstar, hpstar_P1, rfl⟩)
  -- Conclude equality
  have hUV_ne : { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ uvOuterBound W }.Nonempty := by
    obtain ⟨p, hp⟩ := hP1_ne
    exact ⟨min (gFunc W p) (DFunc W p), le_min (hg_nn p) (hD_nn p), hach p hp⟩
  have hUV_bdd : BddAbove { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ uvOuterBound W } := by
    refine ⟨sSup { v : ℝ | ∃ p ∈ capAchievingSet W, v = min (gFunc W p) (DFunc W p) }, ?_⟩
    rintro r ⟨hr0, hrmem⟩; exact hconv r hr0 hrmem
  apply le_antisymm
  · exact csSup_le hUV_ne fun r ⟨hr0, hrmem⟩ => hconv r hr0 hrmem
  · refine csSup_le hUV_ne_set ?_
    rintro v ⟨p, hp, rfl⟩
    exact le_csSup hUV_bdd ⟨le_min (hg_nn p) (hD_nn p), hach p hp⟩

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
