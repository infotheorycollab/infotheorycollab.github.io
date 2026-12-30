import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Tightness

/-!
# Theorem 3(c) (`thm:tightness`): Fixed-`p` Tightness Criterion

Proves `corner_tightness_c`:
For any `p : ProbDist X`, `mStar W p = min (gFunc W p) (DFunc W p)` if and only if either:
- (i) `gFunc W p ≤ DFunc W p` and there is a finite convex decomposition `∑ w_j q_j = p` achieving
  `∑ w_j G_K(q_j) = gFunc W p` with `∑ w_j f12(q_j) ≤ f12(p)`; or
- (ii) `DFunc W p ≤ gFunc W p` and there exists a finite pair `(W₀, V)` with `(W₀, V) - X - (Y₁, Y₂)`
  and `P_X = p` achieving `I(W₀, V; Y₂) - I(W₀, V; Y₁) = DFunc W p` with `I(W₀; Y₂) ≤ I(W₀; Y₁)`
  and `I(V; K | W₀, Y₁) = 0`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Helper: pad Carathéodory attainment of `GKFunc W q` to length `|X|`. -/
private lemma caratheodory_GK_pad {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (q : ProbDist X) :
    ∃ (α : Fin (Fintype.card X) → ℝ) (rr : Fin (Fintype.card X) → ProbDist X),
      (∀ v, 0 ≤ α v) ∧ (∑ v, α v = 1) ∧
      (∀ x, ∑ v, α v * (rr v).pmf x = q.pmf x) ∧
      GKFunc W q = f2KFunc W q - ∑ v, α v * f2KFunc W (rr v) := by
  classical
  obtain ⟨s, α0, r0, hs_le, hα0_nn, hα0_sum, hα0_mean, hα0_env⟩ :=
    caratheodory_concaveEnv_card (f := fun u => -f2KFunc W u) (continuous_f2KVec W).neg
      (fun u => by simp [f2KVec_toVec]) q
  let α : Fin (Fintype.card X) → ℝ := fun v => if h : v.1 < s then α0 ⟨v.1, h⟩ else 0
  let rr : Fin (Fintype.card X) → ProbDist X := fun v => if h : v.1 < s then r0 ⟨v.1, h⟩ else q
  have hsum_pad : ∀ (g : Fin s → ℝ) (g' : Fin (Fintype.card X) → ℝ),
      (∀ v : Fin (Fintype.card X), g' v = if h : v.1 < s then g ⟨v.1, h⟩ else 0) →
      ∑ v : Fin (Fintype.card X), g' v = ∑ v : Fin s, g v := fun g g' hg => by
    have hsub : ∑ v : Fin (Fintype.card X), g' v =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (Fintype.card X) => v.1 < s), g' v := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hg v, dite_eq_right hv]
    rw [hsub]
    refine Finset.sum_bij (fun v hv => ⟨v.1, (Finset.mem_filter.1 hv).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (congr_arg (Fin.val : Fin s → ℕ) heq))
      (fun u _ => ⟨⟨u.1, lt_of_lt_of_le u.2 hs_le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun v hv => by have hlt : v.1 < s := (Finset.mem_filter.1 hv).2; rw [hg v, dite_eq_left hlt])
  refine ⟨α, rr, fun v => by dsimp only [α]; split_ifs with h; exact hα0_nn _; exact le_rfl,
    by rw [hsum_pad α0 α (fun _ => rfl), hα0_sum],
    fun x => by rw [hsum_pad (fun u => α0 u * (r0 u).pmf x) _ (fun v => by dsimp only [α, rr]; split_ifs <;> simp)]; exact hα0_mean x, ?_⟩
  have hGK_eq : GKFunc W q = f2KFunc W q + concaveEnv (fun u => -f2KFunc W u) q := by
    unfold GKFunc convexEnv; ring
  rw [hGK_eq, hα0_env, hsum_pad (fun u => α0 u * f2KFunc W (r0 u)) (fun v => α v * f2KFunc W (rr v))
    (fun v => by dsimp only [α, rr]; split_ifs <;> simp)]
  simp_rw [mul_neg, Finset.sum_neg_distrib]; ring

/-- Helper: `(dmcPrecomp W (fun t => t.2.2)).joint P = bcJoint W (fun t => t.2.2) P`. -/
private lemma dmcPrecomp_joint_eq_bcJoint {W₀ V X Y₁ Y₂ : Type*}
    [Fintype W₀] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (W₀ × V × X)) :
    (dmcPrecomp W (fun t : W₀ × V × X => t.2.2)).joint P = bcJoint W (fun t => t.2.2) P :=
  probDist_eq_of_toVec rfl

/-- **Theorem 3(c) (Fixed-`p` tightness criterion)**:
For any `p : ProbDist X`, `mStar W p = min (gFunc W p) (DFunc W p)` if and only if either
(i) `gFunc W p ≤ DFunc W p` with an optimal convex decomposition satisfying `I(W; Y₂) ≥ I(W; Y₁)`, or
(ii) `DFunc W p ≤ gFunc W p` with a finite `(W₀, V)` achieving `DFunc W p`, `I(W₀; Y₂) ≤ I(W₀; Y₁)`,
and `I(V; K | W₀, Y₁) = 0`. -/
theorem corner_tightness_c {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    mStar W p = min (gFunc W p) (DFunc W p) ↔
    (gFunc W p ≤ DFunc W p ∧
      ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
        ∑ j, w j * GKFunc W (q j) = gFunc W p ∧
        ∑ j, w j * f12Func W (q j) ≤ f12Func W p) ∨
    (DFunc W p ≤ gFunc W p ∧
      ∃ (kW kV : ℕ) (P : ProbDist (Fin kW × Fin kV × X)),
        let J := (dmcPrecomp W (fun t : Fin kW × Fin kV × X => t.2.2)).joint P
        (P.map fun t => t.2.2) = p ∧
        mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.2)) -
          mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.1)) = DFunc W p ∧
        mutualInfo (J.map fun z => (z.1.1, z.2.2)) ≤ mutualInfo (J.map fun z => (z.1.1, z.2.1)) ∧
        condMutualInfo (J.map fun z => (z.1.2.1, kappa W z.1.2.2, (z.1.1, z.2.1))) = 0) := by
  classical
  have hm_le_uv := mStar_le_min_g_D W p
  constructor
  · intro heq
    obtain ⟨_, r, w, q, _, hw0, hw1, hmean, hm1, hm2⟩ := mTilde_eq_mStar_and_card W p
    rcases le_total (gFunc W p) (DFunc W p) with hle | hle
    · left
      refine ⟨hle, r, w, q, hw0, hw1, hmean, ?_, ?_⟩
      · have hmin : min (gFunc W p) (DFunc W p) = gFunc W p := min_eq_left hle
        rw [heq, hmin] at hm1
        have hup : ∑ j, w j * GKFunc W (q j) ≤ gFunc W p :=
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (GKFunc_le_gFunc W (q j)) (hw0 j)).trans
            (gFunc_concave_sum W w q p hw0 hw1 hmean)
        exact le_antisymm hup hm1
      · have hmin : min (gFunc W p) (DFunc W p) = gFunc W p := min_eq_left hle
        rw [heq, hmin] at hm2
        have hup : ∑ j, w j * GKFunc W (q j) ≤ gFunc W p :=
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (GKFunc_le_gFunc W (q j)) (hw0 j)).trans
            (gFunc_concave_sum W w q p hw0 hw1 hmean)
        have hsplit : ∑ j, w j * (GKFunc W (q j) - f12Func W (q j)) =
            (∑ j, w j * GKFunc W (q j)) - (∑ j, w j * f12Func W (q j)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        linarith
    · right
      have hmin : min (gFunc W p) (DFunc W p) = DFunc W p := min_eq_right hle
      rw [heq, hmin] at hm1 hm2
      have hGK_att : ∀ j : Fin r, _ := fun j => caratheodory_GK_pad W (q j)
      choose α rr hα0 hα1 hαmean hαGK using hGK_att
      let kV := Fintype.card X
      let P : ProbDist (Fin r × Fin kV × X) :=
        { pmf := fun t => w t.1 * α t.1 t.2.1 * (rr t.1 t.2.1).pmf t.2.2
          nonneg := fun t => mul_nonneg (mul_nonneg (hw0 t.1) (hα0 t.1 t.2.1)) ((rr t.1 t.2.1).nonneg _)
          sum_one := by
            rw [Fintype.sum_prod_type]
            have h1 : ∀ j, ∑ vx : Fin kV × X, w j * α j vx.1 * (rr j vx.1).pmf vx.2 = w j := fun j => by
              rw [Fintype.sum_prod_type]
              have h2 : ∀ v, ∑ x : X, w j * α j v * (rr j v).pmf x = w j * α j v := fun v => by
                rw [← Finset.mul_sum, (rr j v).sum_one, mul_one]
              simp_rw [h2]; rw [← Finset.mul_sum, hα1 j, mul_one]
            simp_rw [h1]; exact hw1 }
      have hPX : (P.map fun t => t.2.2) = p := by
        refine probDist_eq_of_toVec ?_; funext x
        simp only [toVec, ProbDist.map, P]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ j, ∑ vx : Fin kV × X, (if vx.2 = x then w j * α j vx.1 * (rr j vx.1).pmf vx.2 else 0) = w j * (q j).pmf x := fun j => by
          rw [Fintype.sum_prod_type]
          have h2 : ∀ v, ∑ x' : X, (if x' = x then w j * α j v * (rr j v).pmf x' else 0) = w j * α j v * (rr j v).pmf x := fun v => by
            rw [Finset.sum_eq_single x]; · simp
            · intro x' _ hx'; simp [hx']
            · simp
          simp_rw [h2]; rw [← hαmean j x, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        simp_rw [h1]; exact hmean x
      have hid := lambda1_exact_identity W P
      dsimp only at hid
      let J := (dmcPrecomp W (fun t : Fin r × Fin kV × X => t.2.2)).joint P
      have hJ_eq : J = bcJoint W (fun t => t.2.2) P := dmcPrecomp_joint_eq_bcJoint W P
      let PWX : ProbDist (Fin r × X) := P.map fun t => (t.1, t.2.2)
      have hP_fst : P.fst.pmf = w := by
        funext j; simp only [ProbDist.fst, P]
        rw [Fintype.sum_prod_type]
        have h2 : ∀ v, ∑ x : X, w j * α j v * (rr j v).pmf x = w j * α j v := fun v => by
          rw [← Finset.mul_sum, (rr j v).sum_one, mul_one]
        simp_rw [h2]; rw [← Finset.mul_sum, hα1 j, mul_one]
      have hPWX_fst : PWX.fst.pmf = w := by
        have : PWX.fst = P.fst := by rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [PWX]; rw [map_comp_eq]; rfl
        rw [this, hP_fst]
      have hPWX_snd : PWX.snd = p := by
        rw [← hPX, probDist_snd_eq_map]; dsimp only [PWX]; rw [map_comp_eq]; rfl
      have hPWX_cond : ∀ j, (hj : 0 < PWX.fst.pmf j) → condDist PWX j hj = q j := fun j hj => by
        refine probDist_eq_of_toVec ?_; funext x
        have hwj : 0 < w j := congr_fun hPWX_fst j ▸ hj
        simp only [toVec, condDist]; rw [congr_fun hPWX_fst j]; simp only [PWX, ProbDist.map, P]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · rw [Fintype.sum_prod_type]
          have h1 : ∀ v, ∑ x' : X, (if (j, x') = (j, x) then w j * α j v * (rr j v).pmf x' else 0) = w j * α j v * (rr j v).pmf x := fun v => by
            rw [Finset.sum_eq_single x]; · simp
            · intro x' _ hx'; simp [hx']
            · simp
          simp_rw [h1]
          have h2 : ∑ v : Fin kV, w j * α j v * (rr j v).pmf x = w j * (q j).pmf x := by
            rw [← hαmean j x, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          rw [h2]; field_simp [ne_of_gt hwj]
        · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => by simp [hj']
        · simp
      have hB_eq : mutualInfo (J.map fun z => (z.1.1, z.2.2)) - mutualInfo (J.map fun z => (z.1.1, z.2.1)) =
          f12Func W p - ∑ j, w j * f12Func W (q j) := by
        have hW2 : mutualInfo (J.map fun z => (z.1.1, z.2.2)) =
            (marginalSnd W).mutualInfo p - ∑ j, w j * (marginalSnd W).mutualInfo (q j) := by
          rw [hJ_eq, bcJoint_map_y2 W (fun t => t.2.2) P Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : 0 < PWX.fst.pmf j
          · rw [dite_eq_left hj, hPWX_cond j hj, congr_fun hPWX_fst j]
          · have hw0j : w j = 0 := le_antisymm (not_lt.1 (congr_fun hPWX_fst j ▸ hj)) (hw0 j)
            rw [dite_eq_right hj, hw0j, zero_mul]
        have hW1 : mutualInfo (J.map fun z => (z.1.1, z.2.1)) =
            (marginalFst W).mutualInfo p - ∑ j, w j * (marginalFst W).mutualInfo (q j) := by
          rw [hJ_eq, bcJoint_map_y1 W (fun t => t.2.2) P Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : 0 < PWX.fst.pmf j
          · rw [dite_eq_left hj, hPWX_cond j hj, congr_fun hPWX_fst j]
          · have hw0j : w j = 0 := le_antisymm (not_lt.1 (congr_fun hPWX_fst j ▸ hj)) (hw0 j)
            rw [dite_eq_right hj, hw0j, zero_mul]
        rw [hW2, hW1]; unfold f12Func
        have hsub : ∑ j, w j * ((marginalSnd W).mutualInfo (q j) - (marginalFst W).mutualInfo (q j)) =
            (∑ j, w j * (marginalSnd W).mutualInfo (q j)) - (∑ j, w j * (marginalFst W).mutualInfo (q j)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hA_eq : condMutualInfo (J.map fun z => (z.1.2.1, z.2.2, z.1.1)) -
          condMutualInfo (P.map fun t => (t.2.1, kappa W t.2.2, t.1)) = ∑ j, w j * GKFunc W (q j) := by
        rw [hJ_eq, bcJoint_cmi_V_Y2_W W P Prod.fst (fun t => t.2.1) (fun t => t.2.2),
            cmi_V_K_W_eq_sum W P Prod.fst (fun t => t.2.1) (fun t => t.2.2), ← Finset.sum_sub_distrib]
        have hPid : (P.map fun t : Fin r × Fin kV × X => (t.1, t.2.1, t.2.2)) = P := by
          refine probDist_eq_of_toVec ?_; funext t
          simp only [toVec, ProbDist.map]; rw [Finset.sum_eq_single t]; · simp
          · intro t' _ ht'; simp [ht']
          · simp
        rw [hPid]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : 0 < P.fst.pmf j
        · rw [dite_eq_left hj, dite_eq_left hj, congr_fun hP_fst j, ← mul_sub]; congr 1
          let Rj : ProbDist (Fin kV × X) := condDist P j hj
          have hRj_pmf : ∀ vx : Fin kV × X, Rj.pmf vx = α j vx.1 * (rr j vx.1).pmf vx.2 := fun ⟨v, x⟩ => by
            have hwj : 0 < w j := congr_fun hP_fst j ▸ hj
            simp only [Rj, condDist]; rw [congr_fun hP_fst j]; simp only [P]; field_simp [ne_of_gt hwj]
          have hRj_fst : Rj.fst.pmf = α j := by
            funext v; simp only [ProbDist.fst, hRj_pmf, ← Finset.mul_sum, (rr j v).sum_one, mul_one]
          have hRj_snd : Rj.snd = q j := by
            refine probDist_eq_of_toVec ?_; funext x; simp only [toVec, ProbDist.snd, hRj_pmf]; exact hαmean j x
          have hRj_cond : ∀ v, (hv : 0 < Rj.fst.pmf v) → condDist Rj v hv = rr j v := fun v hv => by
            refine probDist_eq_of_toVec ?_; funext x
            have hαv : 0 < α j v := congr_fun hRj_fst v ▸ hv
            simp only [toVec, condDist]; rw [congr_fun hRj_fst v, hRj_pmf]; field_simp [ne_of_gt hαv]
          have hmi1 : mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint Rj).map fun z => (z.1.1, z.2)) =
              (marginalSnd W).mutualInfo (q j) - ∑ v, α j v * (marginalSnd W).mutualInfo (rr j v) := by
            rw [mi_aux_channel_eq_sub_sum, hRj_snd]
            congr 1; refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : 0 < Rj.fst.pmf v
            · rw [dite_eq_left hv, hRj_cond v hv, congr_fun hRj_fst v]
            · have hα0v : α j v = 0 := le_antisymm (not_lt.1 (congr_fun hRj_fst v ▸ hv)) (hα0 j v)
              rw [dite_eq_right hv, hα0v, zero_mul]
          have hmi2 : mutualInfo (Rj.map fun t => (t.1, kappa W t.2)) =
              shannonEntropy ((q j).map (kappa W)) - ∑ v, α j v * shannonEntropy ((rr j v).map (kappa W)) := by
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
              simp only [toVec, condDist]; rw [hfstK, congr_fun hRj_fst v]; simp only [ProbDist.map]
              rw [Finset.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single v]
              · refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hk : kappa W x = k
                · simp only [hk, ↓reduceIte, hRj_pmf]; have hαv : 0 < α j v := congr_fun hRj_fst v ▸ hv; field_simp [ne_of_gt hαv]
                · simp [hk]
              · intro v' _ hv''; refine Finset.sum_eq_zero fun x _ => by simp [hv'']
              · simp
            · have hv' : ¬ 0 < (Rj.map fun t => (t.1, kappa W t.2)).fst.pmf v := fun h => hv (hfstK ▸ h)
              have hα0v : α j v = 0 := le_antisymm (not_lt.1 (congr_fun hRj_fst v ▸ hv)) (hα0 j v)
              rw [dite_eq_right hv', hα0v, zero_mul]
          rw [hmi1, hmi2, hαGK j]; unfold f2KFunc
          have hsub : ∑ v, α j v * ((marginalSnd W).mutualInfo (rr j v) - shannonEntropy ((rr j v).map (kappa W))) =
              (∑ v, α j v * (marginalSnd W).mutualInfo (rr j v)) - ∑ v, α j v * shannonEntropy ((rr j v).map (kappa W)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
          linarith
        · have hw0j : w j = 0 := le_antisymm (not_lt.1 (congr_fun hP_fst j ▸ hj)) (hw0 j)
          rw [dite_eq_right hj, dite_eq_right hj, hw0j, zero_mul, sub_self]
      have hWV_le_D : mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.2)) -
          mutualInfo (J.map fun z => ((z.1.1, z.1.2.1), z.2.1)) ≤ DFunc W p := by
        let PWVX : ProbDist ((Fin r × Fin kV) × X) := P.map fun t => ((t.1, t.2.1), t.2.2)
        have hPWVX_snd : PWVX.snd = p := by rw [← hPX, probDist_snd_eq_map]; dsimp only [PWVX]; rw [map_comp_eq]; rfl
        have hvar := variational_f12_le_DFunc W PWVX
        rw [hPWVX_snd] at hvar
        dsimp only at hvar
        have hPWVX_id : PWVX.map (fun t => (t.1, t.2)) = PWVX := by
          refine probDist_eq_of_toVec ?_; funext a
          simp only [toVec, ProbDist.map]; rw [Finset.sum_eq_single a]; · simp
          · intro b _ hb; simp [hb]
          · simp
        change mutualInfo ((bcJoint W Prod.snd PWVX).map fun z => (z.1.1, z.2.2)) -
            mutualInfo ((bcJoint W Prod.snd PWVX).map fun z => (z.1.1, z.2.1)) ≤ DFunc W p at hvar
        rw [bcJoint_map_y2 W Prod.snd PWVX Prod.fst, bcJoint_map_y1 W Prod.snd PWVX Prod.fst, hPWVX_id] at hvar
        rw [hJ_eq, bcJoint_map_y2 W (fun t => t.2.2) P (fun t => (t.1, t.2.1)),
            bcJoint_map_y1 W (fun t => t.2.2) P (fun t => (t.1, t.2.1))]
        exact hvar
      have hnn := condMutualInfo_nonneg (J.map fun z => (z.1.2.1, kappa W z.1.2.2, (z.1.1, z.2.1)))
      have hsplit : ∑ j, w j * (GKFunc W (q j) - f12Func W (q j)) =
          (∑ j, w j * GKFunc W (q j)) - (∑ j, w j * f12Func W (q j)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      refine ⟨hle, r, kV, P, hPX, by linarith, by linarith, by linarith⟩
  · -- Reverse direction
    rintro (⟨hle, r, w, q, hw0, hw1, hmean, hG, hF⟩ | ⟨hle, kW, kV, P, hPX, hD, hB, hZ⟩)
    · apply le_antisymm hm_le_uv
      rw [min_eq_left hle, ← (mTilde_eq_mStar_and_card W p).1]
      have hmem : (gFunc W p, gFunc W p - ∑ j, w j * f12Func W (q j)) ∈ pairSlice W p := by
        rw [mem_pairSlice_iff]
        refine ⟨r, w, q, hw0, hw1, hmean, hG.symm, ?_⟩
        dsimp only; rw [← hG, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      have hcomp_ch := isCompact_convexHull_pairGraph W
      have hK_comp : IsCompact (pairSlice W p) :=
        IsCompact.of_isClosed_subset (hcomp_ch.image continuous_snd)
          (hcomp_ch.isClosed.preimage (continuous_const.prodMk continuous_id))
          (fun y hy => ⟨(toVec p, y), hy, rfl⟩)
      obtain ⟨ystar, _, hystar_max⟩ := hK_comp.exists_isMaxOn ⟨_, hmem⟩
        (continuous_fst.min (continuous_snd.add continuous_const)).continuousOn
      have hle_sup : min (gFunc W p) (gFunc W p - ∑ j, w j * f12Func W (q j) + f12Func W p) ≤ mTilde W p :=
        le_csSup ⟨min ystar.1 (ystar.2 + f12Func W p), by rintro _ ⟨y, hy, rfl⟩; exact hystar_max hy⟩
          ⟨_, hmem, rfl⟩
      exact (le_min le_rfl (by linarith)).trans hle_sup
    · apply le_antisymm hm_le_uv
      rw [min_eq_right hle, ← (mTilde_eq_mStar_and_card W p).1]
      let J := (dmcPrecomp W (fun t : Fin kW × Fin kV × X => t.2.2)).joint P
      have hJ_eq : J = bcJoint W (fun t => t.2.2) P := dmcPrecomp_joint_eq_bcJoint W P
      have hid := lambda1_exact_identity W P
      dsimp only at hid
      let PWX : ProbDist (Fin kW × X) := P.map fun t => (t.1, t.2.2)
      have hPWX_fst : PWX.fst = P.fst := by
        rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [PWX]; rw [map_comp_eq]; rfl
      have hPWX_snd : PWX.snd = p := by
        rw [← hPX, probDist_snd_eq_map]; dsimp only [PWX]; rw [map_comp_eq]; rfl
      have hIV_le : condMutualInfo (J.map fun z => (z.1.2.1, z.2.2, z.1.1)) -
          condMutualInfo (P.map fun t => (t.2.1, kappa W t.2.2, t.1)) ≤
          ∑ w : Fin kW, if h : 0 < PWX.fst.pmf w then PWX.fst.pmf w * GKFunc W (condDist PWX w h) else 0 := by
        rw [hJ_eq, bcJoint_cmi_V_Y2_W W P Prod.fst (fun t => t.2.1) (fun t => t.2.2),
            cmi_V_K_W_eq_sum W P Prod.fst (fun t => t.2.1) (fun t => t.2.2), ← Finset.sum_sub_distrib]
        have hPid : (P.map fun t : Fin kW × Fin kV × X => (t.1, t.2.1, t.2.2)) = P := by
          refine probDist_eq_of_toVec ?_; funext t
          simp only [toVec, ProbDist.map]; rw [Finset.sum_eq_single t]; · simp
          · intro t' _ ht'; simp [ht']
          · simp
        rw [hPid]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : 0 < P.fst.pmf j
        · have hjX : 0 < PWX.fst.pmf j := hPWX_fst ▸ hj
          rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hjX, hPWX_fst, ← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hj)
          have hQsnd : (condDist P j hj).snd = condDist PWX j hjX := by
            refine probDist_eq_of_toVec ?_; funext x
            simp only [toVec, ProbDist.snd, condDist]; rw [hPWX_fst, ← Finset.sum_div]; congr 1
            simp only [PWX, ProbDist.map]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
            · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_eq_single x]; · simp
              · intro x' _ hx'; simp [hx']
              · simp
            · intro j' _ hj'; refine Finset.sum_eq_zero fun vx _ => by simp [hj']
            · simp
          rw [← hQsnd]; exact variational_f2K_le_GKFunc W (condDist P j hj)
        · have hjX : ¬ 0 < PWX.fst.pmf j := fun h => hj (hPWX_fst ▸ h)
          rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hjX]; ring_nf; exact le_rfl
      have hB_eq : mutualInfo (J.map fun z => (z.1.1, z.2.2)) - mutualInfo (J.map fun z => (z.1.1, z.2.1)) =
          f12Func W p - ∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * f12Func W (condDist PWX j h) else 0 := by
        have hW2 : mutualInfo (J.map fun z => (z.1.1, z.2.2)) = (marginalSnd W).mutualInfo p -
            ∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * (marginalSnd W).mutualInfo (condDist PWX j h) else 0 := by
          rw [hJ_eq, bcJoint_map_y2 W (fun t => t.2.2) P Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
        have hW1 : mutualInfo (J.map fun z => (z.1.1, z.2.1)) = (marginalFst W).mutualInfo p -
            ∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * (marginalFst W).mutualInfo (condDist PWX j h) else 0 := by
          rw [hJ_eq, bcJoint_map_y1 W (fun t => t.2.2) P Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
        rw [hW2, hW1]; unfold f12Func
        have hsub : ∑ j : Fin kW, (if h : 0 < PWX.fst.pmf j then
              PWX.fst.pmf j * ((marginalSnd W).mutualInfo (condDist PWX j h) - (marginalFst W).mutualInfo (condDist PWX j h)) else 0) =
            (∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * (marginalSnd W).mutualInfo (condDist PWX j h) else 0) -
            (∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * (marginalFst W).mutualInfo (condDist PWX j h) else 0) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by by_cases hj : 0 < PWX.fst.pmf j <;> simp [hj, mul_sub]
        linarith
      have hmem : (∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * GKFunc W (condDist PWX j h) else 0,
          ∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then
            PWX.fst.pmf j * (GKFunc W (condDist PWX j h) - f12Func W (condDist PWX j h)) else 0) ∈ pairSlice W p := by
        rw [mem_pairSlice_iff]
        let q : Fin kW → ProbDist X := fun j => if h : 0 < PWX.fst.pmf j then condDist PWX j h else p
        refine ⟨kW, fun j => PWX.fst.pmf j, q, fun j => PWX.fst.nonneg j, PWX.fst.sum_one, ?_, ?_, ?_⟩
        · intro x; rw [← hPWX_snd]; unfold ProbDist.snd; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : 0 < PWX.fst.pmf j
          · simp only [q, hj, ↓reduceDIte, condDist]; field_simp [ne_of_gt hj]
          · have hw0 : PWX.fst.pmf j = 0 := le_antisymm (not_lt.1 hj) (PWX.fst.nonneg j)
            have hwx0 : PWX.pmf (j, x) = 0 := by
              have hle : PWX.pmf (j, x) ≤ PWX.fst.pmf j := by
                unfold ProbDist.fst; exact Finset.single_le_sum (fun x' _ => PWX.nonneg _) (Finset.mem_univ x)
              linarith [PWX.nonneg (j, x)]
            simp [hw0, hwx0]
        · dsimp only; refine Finset.sum_congr rfl fun j _ => by
            by_cases hj : 0 < PWX.fst.pmf j
            · simp [q, hj]
            · have hw0 : PWX.fst.pmf j = 0 := le_antisymm (not_lt.1 hj) (PWX.fst.nonneg j); simp [hw0]
        · dsimp only; refine Finset.sum_congr rfl fun j _ => by
            by_cases hj : 0 < PWX.fst.pmf j
            · simp [q, hj]
            · have hw0 : PWX.fst.pmf j = 0 := le_antisymm (not_lt.1 hj) (PWX.fst.nonneg j); simp [hw0]
      have hcomp_ch := isCompact_convexHull_pairGraph W
      have hK_comp : IsCompact (pairSlice W p) :=
        IsCompact.of_isClosed_subset (hcomp_ch.image continuous_snd)
          (hcomp_ch.isClosed.preimage (continuous_const.prodMk continuous_id))
          (fun y hy => ⟨(toVec p, y), hy, rfl⟩)
      obtain ⟨ystar, _, hystar_max⟩ := hK_comp.exists_isMaxOn ⟨_, hmem⟩
        (continuous_fst.min (continuous_snd.add continuous_const)).continuousOn
      have hle_sup : min
          (∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * GKFunc W (condDist PWX j h) else 0)
          ((∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then
              PWX.fst.pmf j * (GKFunc W (condDist PWX j h) - f12Func W (condDist PWX j h)) else 0) + f12Func W p) ≤
          mTilde W p :=
        le_csSup ⟨min ystar.1 (ystar.2 + f12Func W p), by rintro _ ⟨y, hy, rfl⟩; exact hystar_max hy⟩
          ⟨_, hmem, rfl⟩
      have hsplit : ∑ j : Fin kW, (if h : 0 < PWX.fst.pmf j then
            PWX.fst.pmf j * (GKFunc W (condDist PWX j h) - f12Func W (condDist PWX j h)) else 0) =
          (∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * GKFunc W (condDist PWX j h) else 0) -
          (∑ j : Fin kW, if h : 0 < PWX.fst.pmf j then PWX.fst.pmf j * f12Func W (condDist PWX j h) else 0) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by by_cases hj : 0 < PWX.fst.pmf j <;> simp [hj, mul_sub]
      exact (le_min (by linarith) (by linarith)).trans hle_sup

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
