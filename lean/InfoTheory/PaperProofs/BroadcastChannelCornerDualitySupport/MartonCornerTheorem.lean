import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCornerConverse

/-!
# Theorem 2(c) (`thm:duality`): Exact Marton Corner, Closure Invariance, and Carathéodory Bounds

Completes Theorem 2(c):
- `marton_corner_converse`: every `(C₁ W, R₂) ∈ martonInnerBound W` satisfies `R₂ ≤ mStar W pstar`.
- `marton_corner_achievability`: constructs explicit `Pwuvx` with `|W| ≤ |X| + 1`, `|U| = |K|`,
  `|V| ≤ |X|`, and `U = e_K (kappa W X)` achieving `(C₁ W, mStar W pstar) ∈ martonPreClosure W`.
- `corner_duality_part_c`: exact Marton corner value, closure invariance, `U = K` WLOG, and
  Carathéodory cardinality bounds.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Helper: pad a Carathéodory representation of length `s ≤ |X|` to length `|X|`. -/
private lemma caratheodory_GK_padded {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (q : ProbDist X) :
    ∃ (α : Fin (Fintype.card X) → ℝ) (r : Fin (Fintype.card X) → ProbDist X),
      (∀ v, 0 ≤ α v) ∧ (∑ v, α v = 1) ∧
      (∀ x, ∑ v, α v * (r v).pmf x = q.pmf x) ∧
      GKFunc W q = f2KFunc W q - ∑ v, α v * f2KFunc W (r v) := by
  classical
  have hneg_cont : Continuous (fun v : X → ℝ => -f2KVec W v) := (continuous_f2KVec W).neg
  have hneg_eq : ∀ u : ProbDist X, -f2KFunc W u = -f2KVec W (toVec u) := fun u => by rw [f2KVec_toVec]
  obtain ⟨s, α0, r0, hs_le, hα0_nn, hα0_sum, hα0_mean, hα0_env⟩ :=
    caratheodory_concaveEnv_card hneg_cont hneg_eq q
  let α : Fin (Fintype.card X) → ℝ := fun v => if h : v.1 < s then α0 ⟨v.1, h⟩ else 0
  let r : Fin (Fintype.card X) → ProbDist X := fun v => if h : v.1 < s then r0 ⟨v.1, h⟩ else q
  have hsum_pad : ∀ (g : Fin s → ℝ) (g' : Fin (Fintype.card X) → ℝ),
      (∀ v : Fin (Fintype.card X), g' v = if h : v.1 < s then g ⟨v.1, h⟩ else 0) →
      ∑ v : Fin (Fintype.card X), g' v = ∑ v : Fin s, g v := fun g g' hg => by
    have hsub : ∑ v : Fin (Fintype.card X), g' v =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (Fintype.card X) => v.1 < s), g' v := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hg v, dite_eq_right hv]
    rw [hsub]
    refine Finset.sum_bij (fun v hv => ⟨v.1, (Finset.mem_filter.1 hv).2⟩) ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_univ _
    · intro v1 _ v2 _ heq; exact Fin.ext (congr_arg (Fin.val : Fin s → ℕ) heq)
    · intro u _
      refine ⟨⟨u.1, lt_of_lt_of_le u.2 hs_le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩, rfl⟩
    · intro v hv
      have hlt : v.1 < s := (Finset.mem_filter.1 hv).2
      rw [hg v, dite_eq_left hlt]
  refine ⟨α, r, fun v => by dsimp only [α]; split_ifs with h; exact hα0_nn _; exact le_rfl, ?_, ?_, ?_⟩
  · rw [hsum_pad α0 α (fun _ => rfl), hα0_sum]
  · intro x
    rw [hsum_pad (fun u => α0 u * (r0 u).pmf x) (fun v => α v * (r v).pmf x) (fun v => by
      dsimp only [α, r]; split_ifs <;> simp)]
    exact hα0_mean x
  · have hGK_eq : GKFunc W q = f2KFunc W q + concaveEnv (fun u => -f2KFunc W u) q := by
      unfold GKFunc convexEnv; ring
    rw [hGK_eq, hα0_env]
    have hpad : ∑ v : Fin (Fintype.card X), α v * f2KFunc W (r v) = ∑ u : Fin s, α0 u * f2KFunc W (r0 u) :=
      hsum_pad (fun u => α0 u * f2KFunc W (r0 u)) (fun v => α v * f2KFunc W (r v)) (fun v => by
        dsimp only [α, r]; split_ifs <;> simp)
    rw [hpad]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring

/-- Achievability for Theorem 2(c): given `pstar ∈ capAchievingSet W`, construct explicit `Pwuvx`
with `kW ≤ |X| + 1`, `kU = |K|`, `kV = |X|`, `X`-marginal `pstar`, and `U = eK (kappa W X)`
satisfying all four Marton rate inequalities directly for `(C₁ W, mStar W pstar)` (and hence
`(C₁ W, mStar W pstar) ∈ martonPreClosure W`). -/
lemma marton_corner_achievability {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {pstar : ProbDist X} (hpstar_cap : pstar ∈ capAchievingSet W) :
    ∃ (kW kV : ℕ) (Pwuvx : ProbDist (Fin kW × Fin (Fintype.card (RowClass W)) × Fin kV × X)),
      kW ≤ Fintype.card X + 1 ∧ kV ≤ Fintype.card X ∧
      (Pwuvx.map fun t => t.2.2.2) = pstar ∧
      (∀ t, 0 < Pwuvx.pmf t → t.2.1 = Fintype.equivFin (RowClass W) (kappa W t.2.2.2)) ∧
      (let joint := bcJoint W (fun t => t.2.2.2) Pwuvx
       let IWU_Y1 := mutualInfo (joint.map fun z => ((z.1.1, z.1.2.1), z.2.1))
       let IWV_Y2 := mutualInfo (joint.map fun z => ((z.1.1, z.1.2.2.1), z.2.2))
       let IU_Y1_W := condMutualInfo (joint.map fun z => (z.1.2.1, z.2.1, z.1.1))
       let IV_Y2_W := condMutualInfo (joint.map fun z => (z.1.2.2.1, z.2.2, z.1.1))
       let IUV_W := condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1))
       C₁ W ≤ IWU_Y1 ∧
       mStar W pstar ≤ IWV_Y2 ∧
       C₁ W + mStar W pstar ≤ IWU_Y1 + IV_Y2_W - IUV_W ∧
       C₁ W + mStar W pstar ≤ IU_Y1_W + IWV_Y2 - IUV_W) ∧
      (C₁ W, mStar W pstar) ∈ martonPreClosure W := by
  classical
  obtain ⟨_, kW, w, q, hkW_le, hw0, hw1, hmean, hm_le1, hm_le2⟩ := mTilde_eq_mStar_and_card W pstar
  have hGK_att : ∀ j : Fin kW, _ := fun j => caratheodory_GK_padded W (q j)
  choose α r hα0 hα1 hαmean hαGK using hGK_att
  let eK := Fintype.equivFin (RowClass W)
  let kV := Fintype.card X
  let Pwuvx : ProbDist (Fin kW × Fin (Fintype.card (RowClass W)) × Fin kV × X) :=
    { pmf := fun t => w t.1 * α t.1 t.2.2.1 * (r t.1 t.2.2.1).pmf t.2.2.2 *
        (if t.2.1 = eK (kappa W t.2.2.2) then 1 else 0)
      nonneg := fun t => by
        refine mul_nonneg (mul_nonneg (mul_nonneg (hw0 t.1) (hα0 t.1 t.2.2.1)) ((r t.1 t.2.2.1).nonneg t.2.2.2)) ?_
        split_ifs <;> norm_num
      sum_one := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ j : Fin kW, ∑ uvx : Fin (Fintype.card (RowClass W)) × Fin kV × X,
            w j * α j uvx.2.1 * (r j uvx.2.1).pmf uvx.2.2 * (if uvx.1 = eK (kappa W uvx.2.2) then 1 else 0) = w j := fun j => by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          have h2 : ∀ vx : Fin kV × X, ∑ u : Fin (Fintype.card (RowClass W)),
              w j * α j vx.1 * (r j vx.1).pmf vx.2 * (if u = eK (kappa W vx.2) then 1 else 0) =
              w j * α j vx.1 * (r j vx.1).pmf vx.2 := fun vx => by
            rw [Finset.sum_eq_single (eK (kappa W vx.2))]
            · simp
            · intro u _ hu; simp [hu]
            · simp
          simp_rw [h2, Fintype.sum_prod_type]
          have h3 : ∀ v : Fin kV, ∑ x : X, w j * α j v * (r j v).pmf x = w j * α j v := fun v => by
            rw [← Finset.mul_sum, (r j v).sum_one, mul_one]
          simp_rw [h3]; rw [← Finset.mul_sum, hα1 j, mul_one]
        simp_rw [h1]; exact hw1 }
  have hPwuvx_X : (Pwuvx.map fun t => t.2.2.2) = pstar := by
    refine probDist_eq_of_toVec ?_; funext x
    simp only [toVec, ProbDist.map, Pwuvx]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ j : Fin kW, ∑ uvx : Fin (Fintype.card (RowClass W)) × Fin kV × X,
        (if uvx.2.2 = x then w j * α j uvx.2.1 * (r j uvx.2.1).pmf uvx.2.2 *
          (if uvx.1 = eK (kappa W uvx.2.2) then 1 else 0) else 0) = w j * (q j).pmf x := fun j => by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      have h2 : ∀ v : Fin kV, ∑ x' : X, ∑ u : Fin (Fintype.card (RowClass W)),
          (if x' = x then w j * α j v * (r j v).pmf x' * (if u = eK (kappa W x') then 1 else 0) else 0) =
          w j * α j v * (r j v).pmf x := fun v => by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (eK (kappa W x))]; simp; intro u _ hu; simp [hu]; simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun u _ => by simp [hx']
        · simp
      simp_rw [h2]
      rw [← hαmean j x, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [h1]; exact hmean x
  have hPwuvx_det : ∀ t, 0 < Pwuvx.pmf t → t.2.1 = eK (kappa W t.2.2.2) := fun t ht => by
    by_contra hne; simp only [Pwuvx, hne, ↓reduceIte, mul_zero] at ht; exact lt_irrefl 0 ht
  refine ⟨kW, kV, Pwuvx, hkW_le, le_rfl, hPwuvx_X, hPwuvx_det, ?_⟩
  have hC1_nn : 0 ≤ C₁ W := by rw [← hpstar_cap]; exact mutualInfo_nonneg _
  let joint := bcJoint W (fun t : Fin kW × Fin (Fintype.card (RowClass W)) × Fin kV × X => t.2.2.2) Pwuvx
  -- 1. I(W, U; Y₁) = C₁ W
  have hIWU_Y1 : mutualInfo (joint.map fun z => ((z.1.1, z.1.2.1), z.2.1)) = C₁ W := by
    rw [← hpstar_cap]
    let P_WUX : ProbDist ((Fin kW × Fin (Fintype.card (RowClass W))) × X) :=
      Pwuvx.map fun t => ((t.1, t.2.1), t.2.2.2)
    have hPWUX_snd : P_WUX.snd = pstar := by
      rw [← hPwuvx_X, probDist_snd_eq_map]; dsimp only [P_WUX]; rw [map_comp_eq]; rfl
    rw [bcJoint_map_y1 W (fun t => t.2.2.2) Pwuvx (fun t => (t.1, t.2.1)), mi_aux_channel_eq_sub_sum, hPWUX_snd]
    have hzero : ∑ wu : Fin kW × Fin (Fintype.card (RowClass W)),
        (if h : 0 < P_WUX.fst.pmf wu then P_WUX.fst.pmf wu * (marginalFst W).mutualInfo (condDist P_WUX wu h) else 0) = 0 := by
      refine Finset.sum_eq_zero fun wu _ => ?_
      by_cases h : 0 < P_WUX.fst.pmf wu
      · rw [dite_eq_left h]
        have hmi0 : (marginalFst W).mutualInfo (condDist P_WUX wu h) = 0 := by
          rw [marginalFst_mutualInfo_eq_reducedCh]
          have hpoint : ((condDist P_WUX wu h).map (kappa W)).pmf (eK.symm wu.2) = 1 := by
            rw [← ((condDist P_WUX wu h).map (kappa W)).sum_one]
            symm; refine Finset.sum_eq_single (eK.symm wu.2) (fun k _ hk => ?_) (by simp)
            simp only [ProbDist.map, condDist]
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hkx : kappa W x = k
            · simp only [hkx, ↓reduceIte]
              have hnum0 : P_WUX.pmf (wu, x) = 0 := by
                simp only [P_WUX, ProbDist.map]
                refine Finset.sum_eq_zero fun t _ => ?_
                by_cases ht : ((t.1, t.2.1), t.2.2.2) = (wu, x)
                · simp only [ht, ↓reduceIte]
                  have htx : t.2.2.2 = x := congr_arg Prod.snd ht
                  have htu : t.2.1 = wu.2 := congr_arg (fun s => s.1.2) ht
                  have hne : t.2.1 ≠ eK (kappa W t.2.2.2) := by
                    rw [htu, htx, hkx]; intro heq; exact hk (eK.injective (by simpa using heq.symm))
                  simp [Pwuvx, hne]
                · simp [ht]
              rw [hnum0, zero_div]
            · simp [hkx]
          have hH0 : shannonEntropy ((condDist P_WUX wu h).map (kappa W)) = 0 := by
            unfold shannonEntropy
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : k = eK.symm wu.2
            · subst hk; rw [hpoint]; simp [negPLogP, log2]
            · have hp0 : ((condDist P_WUX wu h).map (kappa W)).pmf k = 0 := by
                have hsum := ((condDist P_WUX wu h).map (kappa W)).sum_one
                have hle : ((condDist P_WUX wu h).map (kappa W)).pmf k +
                    ((condDist P_WUX wu h).map (kappa W)).pmf (eK.symm wu.2) ≤
                    ∑ k' : RowClass W, ((condDist P_WUX wu h).map (kappa W)).pmf k' :=
                  Finset.add_le_sum (fun k' _ => ((condDist P_WUX wu h).map (kappa W)).nonneg k')
                    (Finset.mem_univ k) (Finset.mem_univ _) hk
                linarith [((condDist P_WUX wu h).map (kappa W)).nonneg k]
              simp [hp0, negPLogP]
          have hle := mutualInfo_le_entropy_fst ((reducedCh W).joint ((condDist P_WUX wu h).map (kappa W)))
          rw [dmc_joint_fst, hH0] at hle
          exact le_antisymm hle (mutualInfo_nonneg _)
        rw [hmi0, mul_zero]
      · rw [dite_eq_right h]
    rw [hzero, sub_zero]
  -- Marginals and conditionals of P_WVX and P_WX
  have hP_W : (Pwuvx.map Prod.fst).pmf = w := by
    funext j; simp only [ProbDist.map, Pwuvx]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      have h2 : ∀ v : Fin kV, ∑ x : X, ∑ u : Fin (Fintype.card (RowClass W)),
          w j * α j v * (r j v).pmf x * (if u = eK (kappa W x) then 1 else 0) = w j * α j v := fun v => by
        have h3 : ∀ x : X, ∑ u : Fin (Fintype.card (RowClass W)),
            w j * α j v * (r j v).pmf x * (if u = eK (kappa W x) then 1 else 0) =
            w j * α j v * (r j v).pmf x := fun x => by
          rw [Finset.sum_eq_single (eK (kappa W x))]; simp; intro u _ hu; simp [hu]; simp
        simp_rw [h3]; rw [← Finset.mul_sum, (r j v).sum_one, mul_one]
      simp_rw [h2]; rw [← Finset.mul_sum, hα1 j, mul_one]
    · intro j' _ hj'; refine Finset.sum_eq_zero fun uvx _ => by simp [hj']
    · simp
  let P_WVX : ProbDist (Fin kW × Fin kV × X) := Pwuvx.map fun t => (t.1, t.2.2.1, t.2.2.2)
  have hPWVX_fst : P_WVX.fst.pmf = w := by
    have : P_WVX.fst = Pwuvx.map Prod.fst := by rw [probDist_fst_eq_map]; dsimp only [P_WVX]; rw [map_comp_eq]; rfl
    rw [this, hP_W]
  have hcond_WVX : ∀ j : Fin kW, (hj : 0 < P_WVX.fst.pmf j) →
      ∀ vx : Fin kV × X, (condDist P_WVX j hj).pmf vx = α j vx.1 * (r j vx.1).pmf vx.2 := fun j hj ⟨v, x⟩ => by
    simp only [condDist]
    rw [congr_fun hPWVX_fst j]
    simp only [P_WVX, ProbDist.map, Pwuvx]
    have hwj : 0 < w j := congr_fun hPWVX_fst j ▸ hj
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (eK (kappa W x))]
          · simp only [↓reduceIte, mul_one]; field_simp [ne_of_gt hwj]
          · intro u _ hu; simp [hu]
          · simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun u _ => by simp [hx']
        · simp
      · intro v' _ hv'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun u _ => by simp [hv']
      · simp
    · intro j' _ hj'; refine Finset.sum_eq_zero fun uvx _ => by simp [hj']
    · simp
  -- 2. I(V; Y₂ | W) - I(U; V | W) = ∑_j w_j G_K(q_j)
  have hIUV_eq : condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1)) =
      condMutualInfo (Pwuvx.map fun t => (t.2.2.1, kappa W t.2.2.2, t.1)) := by
    let e : Fin kV × RowClass W × Fin kW ≃ Fin (Fintype.card (RowClass W)) × Fin kV × Fin kW :=
      { toFun := fun s => (eK s.2.1, s.1, s.2.2), invFun := fun s => (s.2.1, eK.symm s.1, s.2.2)
        left_inv := fun _ => by simp, right_inv := fun _ => by simp }
    have hmap : Pwuvx.map (fun t => (t.2.1, t.2.2.1, t.1)) =
        (Pwuvx.map fun t => (t.2.2.1, kappa W t.2.2.2, t.1)).map e := by
      refine probDist_eq_of_toVec ?_; funext ⟨u, v, j⟩
      rw [map_comp_eq]; simp only [toVec, ProbDist.map, Function.comp_def, e]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : (t.2.1, t.2.2.1, t.1) = (u, v, j)
      · have h2 : (eK (kappa W t.2.2.2), t.2.2.1, t.1) = (u, v, j) ↔ t.2.1 = eK (kappa W t.2.2.2) := by
          rw [Prod.mk.injEq, Prod.mk.injEq] at h1 ⊢
          exact ⟨fun h => h1.1.trans h.1.symm, fun h => ⟨h.symm.trans h1.1, h1.2.1, h1.2.2⟩⟩
        by_cases hdet : t.2.1 = eK (kappa W t.2.2.2)
        · simp [h1, h2.2 hdet]
        · simp [h1, h2, hdet, Pwuvx]
      · by_cases h2 : (eK (kappa W t.2.2.2), t.2.2.1, t.1) = (u, v, j)
        · have hne : t.2.1 ≠ eK (kappa W t.2.2.2) := fun heq => h1 (by rw [heq]; exact h2)
          simp [h1, h2, Pwuvx, hne]
        · simp [h1, h2]
    rw [hmap]; unfold condMutualInfo
    simp only [map_comp_eq, Function.comp_def, e, Equiv.coe_fn_mk]
    let e1 : RowClass W × Fin kW ≃ Fin (Fintype.card (RowClass W)) × Fin kW :=
      { toFun := fun p => (eK p.1, p.2), invFun := fun p => (eK.symm p.1, p.2)
        left_inv := fun _ => by simp, right_inv := fun _ => by simp }
    have h1 : shannonEntropy (Pwuvx.map fun x => (eK (kappa W x.2.2.2), x.1)) =
        shannonEntropy (Pwuvx.map fun x => (kappa W x.2.2.2, x.1)) := by
      have hm : (Pwuvx.map fun x => (eK (kappa W x.2.2.2), x.1)) =
          (Pwuvx.map fun x => (kappa W x.2.2.2, x.1)).map e1 := by rw [map_comp_eq]; rfl
      rw [hm, shannonEntropy_map_equiv e1]
    have h2 : shannonEntropy (Pwuvx.map fun x => (eK (kappa W x.2.2.2), x.2.2.1, x.1)) =
        shannonEntropy (Pwuvx.map fun x => (x.2.2.1, kappa W x.2.2.2, x.1)) := by
      have hm : (Pwuvx.map fun x => (eK (kappa W x.2.2.2), x.2.2.1, x.1)) =
          (Pwuvx.map fun x => (x.2.2.1, kappa W x.2.2.2, x.1)).map e := by rw [map_comp_eq]; rfl
      rw [hm, shannonEntropy_map_equiv e]
    rw [h1, h2]; ring
  have hIV_diff : condMutualInfo (joint.map fun z => (z.1.2.2.1, z.2.2, z.1.1)) -
      condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1)) =
      ∑ j : Fin kW, w j * GKFunc W (q j) := by
    rw [hIUV_eq,
        bcJoint_cmi_V_Y2_W W Pwuvx (fun t => t.1) (fun t => t.2.2.1) (fun t => t.2.2.2),
        cmi_V_K_W_eq_sum W Pwuvx (fun t => t.1) (fun t => t.2.2.1) (fun t => t.2.2.2),
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < P_WVX.fst.pmf j
    · rw [dite_eq_left hj, dite_eq_left hj, congr_fun hPWVX_fst j, ← mul_sub]
      congr 1
      let Rj : ProbDist (Fin kV × X) := condDist P_WVX j hj
      have hRj_fst : Rj.fst.pmf = α j := by
        funext v; simp only [ProbDist.fst, Rj, hcond_WVX j hj, ← Finset.mul_sum, (r j v).sum_one, mul_one]
      have hRj_snd : Rj.snd = q j := by
        refine probDist_eq_of_toVec ?_; funext x
        simp only [toVec, ProbDist.snd, Rj, hcond_WVX j hj]; exact hαmean j x
      have hRj_cond : ∀ v : Fin kV, (hv : 0 < Rj.fst.pmf v) → condDist Rj v hv = r j v := fun v hv => by
        refine probDist_eq_of_toVec ?_; funext x
        have hαv : 0 < α j v := congr_fun hRj_fst v ▸ hv
        simp only [toVec, condDist]; rw [congr_fun hRj_fst v]; simp only [Rj, hcond_WVX j hj]
        field_simp [ne_of_gt hαv]
      have hmi1 : mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint Rj).map fun z => (z.1.1, z.2)) =
          (marginalSnd W).mutualInfo (q j) - ∑ v : Fin kV, α j v * (marginalSnd W).mutualInfo (r j v) := by
        rw [mi_aux_channel_eq_sub_sum, hRj_snd]
        congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : 0 < Rj.fst.pmf v
        · rw [dite_eq_left hv, hRj_cond v hv, congr_fun hRj_fst v]
        · have hα0v : α j v = 0 := le_antisymm (not_lt.1 (congr_fun hRj_fst v ▸ hv)) (hα0 j v)
          rw [dite_eq_right hv, hα0v, zero_mul]
      have hmi2 : mutualInfo (Rj.map fun t => (t.1, kappa W t.2)) =
          shannonEntropy ((q j).map (kappa W)) - ∑ v : Fin kV, α j v * shannonEntropy ((r j v).map (kappa W)) := by
        have hI : mutualInfo (Rj.map fun t => (t.1, kappa W t.2)) =
            shannonEntropy ((Rj.map fun t => (t.1, kappa W t.2)).snd) -
            condEntropy ((Rj.map fun t => (t.1, kappa W t.2)).map Prod.swap) := by
          unfold mutualInfo condEntropy; rw [shannonEntropy_swap, snd_map_swap]; ring
        rw [hI, condEntropy_eq_sum_condDist]
        have hsndK : (Rj.map fun t => (t.1, kappa W t.2)).snd = (q j).map (kappa W) := by
          rw [← hRj_snd, probDist_snd_eq_map, probDist_snd_eq_map, map_comp_eq, map_comp_eq]; rfl
        have hfstK : (Rj.map fun t => (t.1, kappa W t.2)).fst = Rj.fst := by
          rw [probDist_fst_eq_map, probDist_fst_eq_map, map_comp_eq]; rfl
        rw [hsndK]; congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : 0 < Rj.fst.pmf v
        · have hv' : 0 < (Rj.map fun t => (t.1, kappa W t.2)).fst.pmf v := hfstK ▸ hv
          rw [dite_eq_left hv', hfstK, congr_fun hRj_fst v]; congr 2
          refine probDist_eq_of_toVec ?_; funext k
          simp only [toVec, condDist]
          rw [hfstK, congr_fun hRj_fst v]
          simp only [ProbDist.map]
          rw [Finset.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single v]
          · refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hk : kappa W x = k
            · simp only [hk, ↓reduceIte, Rj, hcond_WVX j hj]
              have hαv : 0 < α j v := congr_fun hRj_fst v ▸ hv
              field_simp [ne_of_gt hαv]
            · simp [hk]
          · intro v' _ hv''; refine Finset.sum_eq_zero fun x _ => by simp [hv'']
          · simp
        · have hv' : ¬ 0 < (Rj.map fun t => (t.1, kappa W t.2)).fst.pmf v := fun h => hv (hfstK ▸ h)
          have hα0v : α j v = 0 := le_antisymm (not_lt.1 (congr_fun hRj_fst v ▸ hv)) (hα0 j v)
          rw [dite_eq_right hv', hα0v, zero_mul]
      rw [hmi1, hmi2, hαGK j]; unfold f2KFunc
      have hsub : ∑ v : Fin kV, α j v * ((marginalSnd W).mutualInfo (r j v) - shannonEntropy ((r j v).map (kappa W))) =
          (∑ v : Fin kV, α j v * (marginalSnd W).mutualInfo (r j v)) -
          ∑ v : Fin kV, α j v * shannonEntropy ((r j v).map (kappa W)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
      linarith
    · have hw0j : w j = 0 := le_antisymm (not_lt.1 (congr_fun hPWVX_fst j ▸ hj)) (hw0 j)
      rw [dite_eq_right hj, dite_eq_right hj, hw0j, zero_mul, sub_self]
  -- 3. I(W; Y₂) - I(W; Y₁) = f12(pstar) - ∑_j w_j f12(q_j)
  let P_WX : ProbDist (Fin kW × X) := Pwuvx.map fun t => (t.1, t.2.2.2)
  have hPWX_fst : P_WX.fst.pmf = w := by
    have : P_WX.fst = Pwuvx.map Prod.fst := by rw [probDist_fst_eq_map]; dsimp only [P_WX]; rw [map_comp_eq]; rfl
    rw [this, hP_W]
  have hPWX_snd : P_WX.snd = pstar := by
    rw [← hPwuvx_X, probDist_snd_eq_map]; dsimp only [P_WX]; rw [map_comp_eq]; rfl
  have hPWX_cond : ∀ j : Fin kW, (hj : 0 < P_WX.fst.pmf j) → condDist P_WX j hj = q j := fun j hj => by
    refine probDist_eq_of_toVec ?_; funext x
    have hwj : 0 < w j := congr_fun hPWX_fst j ▸ hj
    simp only [toVec, condDist]
    rw [congr_fun hPWX_fst j]
    simp only [P_WX, ProbDist.map, Pwuvx]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      have h1 : ∀ v : Fin kV, ∑ x' : X, ∑ u : Fin (Fintype.card (RowClass W)),
          (if (j, x') = (j, x) then w j * α j v * (r j v).pmf x' * (if u = eK (kappa W x') then 1 else 0) else 0) =
          w j * α j v * (r j v).pmf x := fun v => by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (eK (kappa W x))]; simp; intro u _ hu; simp [hu]; simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun u _ => by simp [hx']
        · simp
      simp_rw [h1]
      have h2 : ∑ v : Fin kV, w j * α j v * (r j v).pmf x = w j * (q j).pmf x := by
        rw [← hαmean j x, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [h2]; field_simp [ne_of_gt hwj]
    · intro j' _ hj'; refine Finset.sum_eq_zero fun uvx _ => by simp [hj']
    · simp
  have hIW_Y1 : mutualInfo (joint.map fun z => (z.1.1, z.2.1)) =
      (marginalFst W).mutualInfo pstar - ∑ j : Fin kW, w j * (marginalFst W).mutualInfo (q j) := by
    rw [bcJoint_map_y1 W (fun t => t.2.2.2) Pwuvx Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < P_WX.fst.pmf j
    · rw [dite_eq_left hj, hPWX_cond j hj, congr_fun hPWX_fst j]
    · have hw0j : w j = 0 := le_antisymm (not_lt.1 (congr_fun hPWX_fst j ▸ hj)) (hw0 j)
      rw [dite_eq_right hj, hw0j, zero_mul]
  have hIW_Y2 : mutualInfo (joint.map fun z => (z.1.1, z.2.2)) =
      (marginalSnd W).mutualInfo pstar - ∑ j : Fin kW, w j * (marginalSnd W).mutualInfo (q j) := by
    rw [bcJoint_map_y2 W (fun t => t.2.2.2) Pwuvx Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 < P_WX.fst.pmf j
    · rw [dite_eq_left hj, hPWX_cond j hj, congr_fun hPWX_fst j]
    · have hw0j : w j = 0 := le_antisymm (not_lt.1 (congr_fun hPWX_fst j ▸ hj)) (hw0 j)
      rw [dite_eq_right hj, hw0j, zero_mul]
  have hcr1 := condMutualInfo_eq_mi_sub joint (fun z => z.1.1) (fun z => z.1.2.1) (fun z => z.2.1)
  have hcr2 := condMutualInfo_eq_mi_sub joint (fun z => z.1.1) (fun z => z.1.2.2.1) (fun z => z.2.2)
  have hsum_f12 : ∑ j : Fin kW, w j * (GKFunc W (q j) - f12Func W (q j)) =
      (∑ j : Fin kW, w j * GKFunc W (q j)) - (∑ j : Fin kW, w j * (marginalSnd W).mutualInfo (q j)) +
      (∑ j : Fin kW, w j * (marginalFst W).mutualInfo (q j)) := by
    have h1 : ∀ j : Fin kW, w j * (GKFunc W (q j) - f12Func W (q j)) =
        w j * GKFunc W (q j) - w j * (marginalSnd W).mutualInfo (q j) + w j * (marginalFst W).mutualInfo (q j) := fun j => by
      unfold f12Func; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hIUV_nn : 0 ≤ condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1)) := condMutualInfo_nonneg _
  have hIW2_nn : 0 ≤ mutualInfo (joint.map fun z => (z.1.1, z.2.2)) := mutualInfo_nonneg _
  have h4ineq :
      C₁ W ≤ mutualInfo (joint.map fun z => ((z.1.1, z.1.2.1), z.2.1)) ∧
      mStar W pstar ≤ mutualInfo (joint.map fun z => ((z.1.1, z.1.2.2.1), z.2.2)) ∧
      C₁ W + mStar W pstar ≤ mutualInfo (joint.map fun z => ((z.1.1, z.1.2.1), z.2.1)) +
        condMutualInfo (joint.map fun z => (z.1.2.2.1, z.2.2, z.1.1)) -
        condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1)) ∧
      C₁ W + mStar W pstar ≤ condMutualInfo (joint.map fun z => (z.1.2.1, z.2.1, z.1.1)) +
        mutualInfo (joint.map fun z => ((z.1.1, z.1.2.2.1), z.2.2)) -
        condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1)) := by
    refine ⟨by linarith, ?_, by linarith, ?_⟩
    · linarith
    · unfold f12Func at hm_le2 hsum_f12; linarith
  exact ⟨h4ineq, ⟨hC1_nn, mStar_nonneg W pstar, kW, Fintype.card (RowClass W), kV, Pwuvx, h4ineq⟩⟩

private lemma marton_preClosure_mem_rate_le {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {R₁ R₂ : ℝ} (hmem : (R₁, R₂) ∈ martonPreClosure W) :
    ∃ px : ProbDist X,
      R₁ ≤ (marginalFst W).mutualInfo px ∧
      0 ≤ C₁ W - R₁ ∧
      R₂ ≤ (C₁ W - R₁) + etaHat W (C₁ W - R₁) + mStar W px := by
  obtain ⟨_, _, kWn, kUn, kVn, Pn, h1, _, h3, h4⟩ := hmem
  have htrans : ∀ (J : ProbDist ((Fin kWn × Fin kUn × Fin kVn × X) × (Y₁ × Y₂))),
      R₁ ≤ mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.1)) →
      R₁ + R₂ ≤ mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.1)) +
        condMutualInfo (J.map fun z => (z.1.2.2.1, z.2.2, z.1.1)) -
        condMutualInfo (Pn.map fun t => (t.2.1, t.2.2.1, t.1)) →
      R₁ + R₂ ≤ condMutualInfo (J.map fun z => (z.1.2.1, z.2.1, z.1.1)) +
        mutualInfo (J.map fun z => ((z.1.1, z.1.2.2.1), z.2.2)) -
        condMutualInfo (Pn.map fun t => (t.2.1, t.2.2.1, t.1)) →
      J = bcJoint W (fun t => t.2.2.2) Pn →
      ∃ px : ProbDist X,
        R₁ ≤ (marginalFst W).mutualInfo px ∧
        0 ≤ C₁ W - R₁ ∧
        R₂ ≤ (C₁ W - R₁) + etaHat W (C₁ W - R₁) + mStar W px := by
    rintro J h1' h3' h4' rfl
    let px : ProbDist X := Pn.map fun t => t.2.2.2
    have hbd := marton_preClosure_rate_le W Pn h1' h3' h4'
    have hmi : R₁ ≤ (marginalFst W).mutualInfo px := by
      let P_WUX : ProbDist ((Fin kWn × Fin kUn) × X) := Pn.map fun t => ((t.1, t.2.1), t.2.2.2)
      have hPWUX_snd : P_WUX.snd = px := by
        rw [probDist_snd_eq_map]; dsimp only [P_WUX, px]; rw [map_comp_eq]; rfl
      have hIWU : mutualInfo ((bcJoint W (fun t => t.2.2.2) Pn).map fun z => ((z.1.1, z.1.2.1), z.2.1)) =
          mutualInfo (((dmcPrecomp (marginalFst W) Prod.snd).joint P_WUX).map fun z => (z.1.1, z.2)) :=
        congr_arg mutualInfo (bcJoint_map_y1 W (fun t => t.2.2.2) Pn (fun t => (t.1, t.2.1)))
      rw [hIWU, mi_aux_channel_eq_sub_sum, hPWUX_snd] at h1'
      refine le_trans h1' (sub_le_self _ (Finset.sum_nonneg fun wu _ => ?_))
      split_ifs with h
      · exact mul_nonneg (le_of_lt h) (mutualInfo_nonneg _)
      · exact le_rfl
    exact ⟨px, hmi, hbd.1, hbd.2⟩
  exact htrans {
    pmf := fun z => Pn.pmf z.1 * W.trans z.1.2.2.2 z.2
    nonneg := fun z => mul_nonneg (Pn.nonneg z.1) (W.nonneg z.1.2.2.2 z.2)
    sum_one := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, W.sum_one, mul_one, Pn.sum_one] } h1 h3 h4 (probDist_eq_of_toVec rfl)

open Classical in
/-- **Theorem 2(c) (`thm:duality`)**: Exact Marton corner value, closure invariance,
`U = K` without loss of generality, and Carathéodory cardinality bounds
`|W| ≤ |X| + 1`, `|U| = |K|`, `|V| ≤ |X|`. -/
theorem corner_duality_part_c {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    cornerMarton W = sSup { v : ℝ | ∃ p ∈ capAchievingSet W, v = mStar W p } ∧
    ∃ (p : ProbDist X) (kW kV : ℕ)
      (Pwuvx : ProbDist (Fin kW × Fin (Fintype.card (RowClass W)) × Fin kV × X)),
      p ∈ capAchievingSet W ∧
      kW ≤ Fintype.card X + 1 ∧
      kV ≤ Fintype.card X ∧
      (Pwuvx.map fun t => t.2.2.2) = p ∧
      (∀ t, 0 < Pwuvx.pmf t → t.2.1 = Fintype.equivFin (RowClass W) (kappa W t.2.2.2)) ∧
      cornerMarton W = mStar W p ∧
      ((let joint := bcJoint W (fun t => t.2.2.2) Pwuvx
        let IWU_Y1 := mutualInfo (joint.map fun z => ((z.1.1, z.1.2.1), z.2.1))
        let IWV_Y2 := mutualInfo (joint.map fun z => ((z.1.1, z.1.2.2.1), z.2.2))
        let IU_Y1_W := condMutualInfo (joint.map fun z => (z.1.2.1, z.2.1, z.1.1))
        let IV_Y2_W := condMutualInfo (joint.map fun z => (z.1.2.2.1, z.2.2, z.1.1))
        let IUV_W := condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1))
        C₁ W ≤ IWU_Y1 ∧
        cornerMarton W ≤ IWV_Y2 ∧
        C₁ W + cornerMarton W ≤ IWU_Y1 + IV_Y2_W - IUV_W ∧
        C₁ W + cornerMarton W ≤ IU_Y1_W + IWV_Y2 - IUV_W) ∧
       (C₁ W, cornerMarton W) ∈ martonPreClosure W) := by
  -- Step 1: Compactness of simplex X (in the local normed topology) and capAchievingSet W
  have hcomp_simp : IsCompact (simplex X) := by
    have hbox : IsCompact (Set.univ.pi fun _ : X => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hcl : IsClosed (simplex X) := by
      have heq : simplex X = (⋂ x : X, { v : X → ℝ | 0 ≤ v x }) ∩ { v : X → ℝ | ∑ x : X, v x = 1 } := by
        ext v; simp [simplex]
      rw [heq]
      exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine hbox.of_isClosed_subset hcl fun v hv x _ => ⟨hv.1 x, ?_⟩
    rw [← hv.2]; exact Finset.single_le_sum (fun x' _ => hv.1 x') (Finset.mem_univ x)
  let S_cap : Set (X → ℝ) := { v ∈ simplex X | dmcMIVec (marginalFst W) v = C₁ W }
  have hS_closed : IsClosed S_cap :=
    hcomp_simp.isClosed.inter (isClosed_eq (continuous_dmcMIVec _) continuous_const)
  have hS_comp : IsCompact S_cap := hcomp_simp.of_isClosed_subset hS_closed (fun _ hv => hv.1)
  obtain ⟨p0, hp0⟩ := capAchievingSet_nonempty W
  have hS_ne : S_cap.Nonempty := ⟨toVec p0, toVec_mem_simplex p0, by rw [dmcMIVec_toVec]; exact hp0⟩
  have hcont_m := (continuousOn_mStar W).mono (show S_cap ⊆ simplex X from fun _ hv => hv.1)
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont_m
  let pstar : ProbDist X := ofSimplex hvstar_mem.1
  have hpstar_cap : pstar ∈ capAchievingSet W := by
    show (marginalFst W).mutualInfo pstar = C₁ W
    rw [← dmcMIVec_toVec (marginalFst W) pstar, toVec_ofSimplex]; exact hvstar_mem.2
  have hmstar_sup : sSup { v : ℝ | ∃ p ∈ capAchievingSet W, v = mStar W p } = mStar W pstar := by
    apply le_antisymm
    · refine csSup_le ⟨mStar W pstar, pstar, hpstar_cap, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hv : toVec p ∈ S_cap := ⟨toVec_mem_simplex p, by rw [dmcMIVec_toVec]; exact hp⟩
      have hle : (if h : toVec p ∈ simplex X then mStar W (ofSimplex h) else 0) ≤
          (if h : vstar ∈ simplex X then mStar W (ofSimplex h) else 0) := hvstar_max hv
      rw [dite_eq_left (toVec_mem_simplex p), dite_eq_left hvstar_mem.1, ofSimplex_toVec] at hle
      exact hle
    · refine le_csSup ⟨mStar W pstar, ?_⟩ ⟨pstar, hpstar_cap, rfl⟩
      rintro _ ⟨p, hp, rfl⟩
      have hv : toVec p ∈ S_cap := ⟨toVec_mem_simplex p, by rw [dmcMIVec_toVec]; exact hp⟩
      have hle : (if h : toVec p ∈ simplex X then mStar W (ofSimplex h) else 0) ≤
          (if h : vstar ∈ simplex X then mStar W (ofSimplex h) else 0) := hvstar_max hv
      rw [dite_eq_left (toVec_mem_simplex p), dite_eq_left hvstar_mem.1, ofSimplex_toVec] at hle
      exact hle
  -- Step 2: Achievability
  obtain ⟨kW, kV, Pwuvx, hkW_le, hkV_le, hPwuvx_X, hPwuvx_det, h4ineq, hpre_mem⟩ :=
    marton_corner_achievability W hpstar_cap
  -- Step 3: Converse via marton_preClosure_rate_le + compactness of simplex X
  have hconv : ∀ R₂ : ℝ, (C₁ W, R₂) ∈ martonInnerBound W → R₂ ≤ mStar W pstar := fun R₂ hmem => by
    rw [martonInnerBound_eq_closure_preClosure, mem_closure_iff_seq_limit] at hmem
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := hmem
    have hdata : ∀ n, ∃ px : ProbDist X,
        (seq n).1 ≤ (marginalFst W).mutualInfo px ∧
        0 ≤ C₁ W - (seq n).1 ∧
        (seq n).2 ≤ (C₁ W - (seq n).1) + etaHat W (C₁ W - (seq n).1) + mStar W px :=
      fun n => marton_preClosure_mem_rate_le W (hseq_mem n)
    choose px hpx_mi hpx_gap hpx_le using hdata
    obtain ⟨vlim, hvlim_mem, φ, hφ_mono, hφ_lim⟩ :=
      hcomp_simp.tendsto_subseq (fun n => toVec_mem_simplex (px n))
    let plim : ProbDist X := ofSimplex hvlim_mem
    have hR1_lim : Filter.Tendsto (fun n => (seq (φ n)).1) Filter.atTop (𝓝 (C₁ W)) :=
      (continuous_fst.continuousAt.tendsto.comp hseq_tend).comp hφ_mono.tendsto_atTop
    have hR2_lim : Filter.Tendsto (fun n => (seq (φ n)).2) Filter.atTop (𝓝 R₂) :=
      (continuous_snd.continuousAt.tendsto.comp hseq_tend).comp hφ_mono.tendsto_atTop
    have hplim_cap : plim ∈ capAchievingSet W := by
      have hmi_lim : Filter.Tendsto (fun n => (marginalFst W).mutualInfo (px (φ n))) Filter.atTop
          (𝓝 ((marginalFst W).mutualInfo plim)) := by
        have hc := (continuous_dmcMIVec (marginalFst W)).continuousAt.tendsto.comp hφ_lim
        simp only [Function.comp_def, dmcMIVec_toVec] at hc
        rwa [← dmcMIVec_toVec (marginalFst W) plim, toVec_ofSimplex]
      have hge : C₁ W ≤ (marginalFst W).mutualInfo plim :=
        le_of_tendsto_of_tendsto hR1_lim hmi_lim (Filter.Eventually.of_forall fun n => hpx_mi (φ n))
      obtain ⟨M, hM⟩ := (bddAbove_of_continuous_on_simplex (continuous_dmcMIVec (marginalFst W))
        (fun q => (dmcMIVec_toVec (marginalFst W) q).symm)).1
      have hle : (marginalFst W).mutualInfo plim ≤ C₁ W :=
        le_csSup ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q, rfl⟩⟩ ⟨plim, rfl⟩
      exact le_antisymm hle hge
    have hgap_lim : Filter.Tendsto (fun n => C₁ W - (seq (φ n)).1) Filter.atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C₁ W)).sub hR1_lim
      simpa using h
    have heta_lim : Filter.Tendsto (fun n => etaHat W (C₁ W - (seq (φ n)).1)) Filter.atTop (𝓝 0) :=
      (etaHat_tendsto_zero W).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgap_lim
          (Filter.Eventually.of_forall fun n => hpx_gap (φ n)))
    have hm_lim : Filter.Tendsto (fun n => mStar W (px (φ n))) Filter.atTop (𝓝 (mStar W plim)) := by
      have hcont := (continuousOn_mStar W vlim hvlim_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
          (Filter.Eventually.of_forall fun n => toVec_mem_simplex (px (φ n))))
      have heq_f : ((fun v => if hv : v ∈ simplex X then mStar W (ofSimplex hv) else 0) ∘
          (fun n => toVec (px n)) ∘ φ) = fun n => mStar W (px (φ n)) := by
        funext n; simp only [Function.comp_def, toVec_mem_simplex, ↓reduceDIte, ofSimplex_toVec]
      rw [heq_f, dite_eq_left hvlim_mem] at hcont
      exact hcont
    have hrhs_lim : Filter.Tendsto (fun n => (C₁ W - (seq (φ n)).1) + etaHat W (C₁ W - (seq (φ n)).1) +
        mStar W (px (φ n))) Filter.atTop (𝓝 (mStar W plim)) := by
      simpa using (hgap_lim.add heta_lim).add hm_lim
    have hR2_le_plim : R₂ ≤ mStar W plim :=
      le_of_tendsto_of_tendsto hR2_lim hrhs_lim (Filter.Eventually.of_forall fun n => hpx_le (φ n))
    have hplim_le_pstar : mStar W plim ≤ mStar W pstar := by
      have hv : toVec plim ∈ S_cap := ⟨toVec_mem_simplex plim, by rw [dmcMIVec_toVec]; exact hplim_cap⟩
      have hle : (if h : toVec plim ∈ simplex X then mStar W (ofSimplex h) else 0) ≤
          (if h : vstar ∈ simplex X then mStar W (ofSimplex h) else 0) := hvstar_max hv
      rw [dite_eq_left (toVec_mem_simplex plim), dite_eq_left hvstar_mem.1, ofSimplex_toVec] at hle
      exact hle
    exact hR2_le_plim.trans hplim_le_pstar
  -- Step 4: Conclude cornerMarton W = mStar W pstar
  have hmem_inner : (C₁ W, mStar W pstar) ∈ martonInnerBound W := subset_closure hpre_mem
  have hcorner_eq : cornerMarton W = mStar W pstar := by
    apply le_antisymm
    · exact csSup_le ⟨mStar W pstar, mStar_nonneg W pstar, hmem_inner⟩ (fun R₂ hR₂ => hconv R₂ hR₂.2)
    · exact le_csSup ⟨mStar W pstar, fun R₂ hR₂ => hconv R₂ hR₂.2⟩ ⟨mStar_nonneg W pstar, hmem_inner⟩
  exact ⟨hcorner_eq.trans hmstar_sup.symm, pstar, kW, kV, Pwuvx, hpstar_cap, hkW_le, hkV_le,
    hPwuvx_X, hPwuvx_det, hcorner_eq, ⟨hcorner_eq.symm ▸ h4ineq, hcorner_eq.symm ▸ hpre_mem⟩⟩

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
