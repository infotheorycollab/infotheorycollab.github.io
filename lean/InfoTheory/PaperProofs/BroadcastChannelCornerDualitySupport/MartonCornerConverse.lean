import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCornerHelpers

/-!
# Converse Bound for Theorem 2(c) (`thm:duality`): Single-Letter Marton Pre-Closure Bound

Small, modular converse file proving `marton_preClosure_rate_le`:
for any Marton pre-closure auxiliary distribution `Pwuvx` and rate pair `(R₁, R₂)` satisfying
Marton's inequalities,
`0 ≤ C₁ W - R₁` and `R₂ ≤ (C₁ W - R₁) + etaHat W (C₁ W - R₁) + mStar W P_X`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Chain rule for mutual information: `I(A; B | W) = I((W, A); B) - I(W; B)`. -/
lemma condMutualInfo_eq_mi_sub {Z W₀ A B : Type*} [Fintype Z] [Fintype W₀] [Fintype A] [Fintype B]
    (P : ProbDist Z) (fW : Z → W₀) (fA : Z → A) (fB : Z → B) :
    condMutualInfo (P.map fun z => (fA z, fB z, fW z)) =
      mutualInfo (P.map fun z => ((fW z, fA z), fB z)) - mutualInfo (P.map fun z => (fW z, fB z)) := by
  unfold condMutualInfo mutualInfo
  simp only [probDist_fst_eq_map, probDist_snd_eq_map, map_comp_eq, Function.comp_def]
  have e1 : shannonEntropy (P.map fun z => (fA z, fW z)) =
      shannonEntropy (P.map fun z => (fW z, fA z)) := by rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e2 : shannonEntropy (P.map fun z => (fB z, fW z)) =
      shannonEntropy (P.map fun z => (fW z, fB z)) := by rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e3 : shannonEntropy (P.map fun z => (fA z, fB z, fW z)) =
      shannonEntropy (P.map fun z => ((fW z, fA z), fB z)) := by
    let e : A × B × W₀ ≃ (W₀ × A) × B :=
      { toFun := fun t => ((t.2.2, t.1), t.2.1)
        invFun := fun t => (t.1.2, t.2, t.1.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
  rw [e1, e2, e3]; ring

/-- Data-processing / chain-rule bound: `I(V; K | W) - I(U; V | W) ≤ H(K | W, U)`. -/
lemma cmi_VK_sub_UV_le_condEntropy {Z W₀ U V K : Type*}
    [Fintype Z] [Fintype W₀] [Fintype U] [Fintype V] [Fintype K]
    (P : ProbDist Z) (fW : Z → W₀) (fU : Z → U) (fV : Z → V) (fK : Z → K) :
    condMutualInfo (P.map fun t => (fV t, fK t, fW t)) -
      condMutualInfo (P.map fun t => (fU t, fV t, fW t)) ≤
      condEntropy (P.map fun t => (fK t, (fW t, fU t))) := by
  have h1_nn : 0 ≤ condMutualInfo (P.map fun t => (fU t, fV t, (fW t, fK t))) := condMutualInfo_nonneg _
  have h2_nn : 0 ≤ condEntropy (P.map fun t => (fK t, (fW t, fU t, fV t))) := condEntropy_nonneg _
  unfold condMutualInfo at h1_nn ⊢
  unfold condEntropy at h2_nn ⊢
  simp only [probDist_snd_eq_map, map_comp_eq, Function.comp_def] at h1_nn h2_nn ⊢
  have e1 : shannonEntropy (P.map fun t => (fV t, fW t)) = shannonEntropy (P.map fun t => (fW t, fV t)) := by
    rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e2 : shannonEntropy (P.map fun t => (fU t, fV t, fW t)) =
      shannonEntropy (P.map fun t => (fW t, fU t, fV t)) := by
    let e : U × V × W₀ ≃ W₀ × U × V :=
      { toFun := fun s => (s.2.2, s.1, s.2.1), invFun := fun s => (s.2.1, s.2.2, s.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
  have e3 : shannonEntropy (P.map fun t => (fU t, fW t)) = shannonEntropy (P.map fun t => (fW t, fU t)) := by
    rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e4 : shannonEntropy (P.map fun t => (fK t, fW t)) = shannonEntropy (P.map fun t => (fW t, fK t)) := by
    rw [← shannonEntropy_swap, map_comp_eq]; rfl
  have e5 : shannonEntropy (P.map fun t => (fU t, fW t, fK t)) =
      shannonEntropy (P.map fun t => (fK t, fW t, fU t)) := by
    let e : U × W₀ × K ≃ K × W₀ × U :=
      { toFun := fun s => (s.2.2, s.2.1, s.1), invFun := fun s => (s.2.2, s.2.1, s.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
  have e6 : shannonEntropy (P.map fun t => (fV t, fW t, fK t)) =
      shannonEntropy (P.map fun t => (fV t, fK t, fW t)) := by
    let e : V × W₀ × K ≃ V × K × W₀ :=
      { toFun := fun s => (s.1, s.2.2, s.2.1), invFun := fun s => (s.1, s.2.2, s.2.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
  have e7 : shannonEntropy (P.map fun t => (fU t, fV t, fW t, fK t)) =
      shannonEntropy (P.map fun t => (fK t, fW t, fU t, fV t)) := by
    let e : U × V × W₀ × K ≃ K × W₀ × U × V :=
      { toFun := fun s => (s.2.2.2, s.2.2.1, s.1, s.2.1), invFun := fun s => (s.2.2.1, s.2.2.2, s.2.1, s.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
  linarith

/-- Conditional decomposition of `I(V; Y₂ | W) = ∑_{w : P(w) > 0} P(w) I(V; Y₂ | W = w)` for `bcJoint`. -/
lemma bcJoint_cmi_V_Y2_W {Z W₀ V X Y₁ Y₂ : Type*}
    [Fintype Z] [Fintype W₀] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist Z)
    (fW : Z → W₀) (fV : Z → V) (fX : Z → X) :
    let P_WVX : ProbDist (W₀ × V × X) := P.map fun t => (fW t, fV t, fX t)
    condMutualInfo ((bcJoint W fX P).map fun z => (fV z.1, z.2.2, fW z.1)) =
      ∑ w : W₀, if hw : 0 < P_WVX.fst.pmf w then
        P_WVX.fst.pmf w * mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint (condDist P_WVX w hw)).map
          fun z => (z.1.1, z.2))
      else 0 := by
  classical
  intro P_WVX
  let Q : ProbDist (W₀ × V × Y₂) :=
    ((dmcPrecomp (marginalSnd W) (fun t : W₀ × V × X => t.2.2)).joint P_WVX).map
      fun z => (z.1.1, z.1.2.1, z.2)
  have hJ2 : (bcJoint W fX P).map (fun z => (fV z.1, z.2.2, fW z.1)) = Q.map fun t => (t.2.1, t.2.2, t.1) := by
    have hproj := bcJoint_map_y2 W fX P (fun t => (fW t, fV t))
    let e : (W₀ × V) × Y₂ ≃ V × Y₂ × W₀ :=
      { toFun := fun s => (s.1.2, s.2, s.1.1), invFun := fun s => ((s.2.2, s.1), s.2.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hlhs : (bcJoint W fX P).map (fun z => (fV z.1, z.2.2, fW z.1)) =
        ((bcJoint W fX P).map fun z => ((fW z.1, fV z.1), z.2.2)).map e := by rw [map_comp_eq]; rfl
    rw [hlhs, hproj, map_comp_eq]
    dsimp only [Q]; rw [map_comp_eq]
    refine probDist_eq_of_toVec ?_; funext ⟨v, y2, w⟩
    simp only [toVec, ProbDist.map, Function.comp_def, e, DMC.joint, dmcPrecomp, P_WVX, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single v]
      · symm
        rw [Finset.sum_eq_single w]
        · rw [Finset.sum_eq_single v]
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single y2]
            · symm
              rw [Finset.sum_eq_single y2]
              · simp only [Equiv.coe_fn_mk, ↓reduceIte]
                congr 1; refine Finset.sum_congr rfl fun t _ => by
                  by_cases h : (fW t, fV t, fX t) = (w, v, x)
                  · simp only [Prod.mk.injEq] at h ⊢; simp [h]
                  · have h' : ((fW t, fV t), fX t) ≠ ((w, v), x) := fun heq => by
                      simp only [Prod.mk.injEq] at heq; exact h (by simp [heq])
                    simp [h, h']
              · intro y' _ hy'; simp [hy']
              · simp
            · intro y' _ hy'; simp [hy']
            · simp
          · intro v' _ hv'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => by simp [hv']
          · simp
        · intro w' _ hw'; refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => by simp [hw']
        · simp
      · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hv']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hw']
    · simp
  rw [hJ2, condMutualInfo_eq_sum_condDist Q]
  have hQfst : Q.fst = P_WVX.fst := by
    refine probDist_eq_of_toVec ?_; funext w
    rw [probDist_fst_eq_map, probDist_fst_eq_map]
    dsimp only [Q]; rw [map_comp_eq]
    simp only [toVec, ProbDist.map, Function.comp_def, DMC.joint, dmcPrecomp]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [↓reduceIte, ← Finset.mul_sum, (marginalSnd W).sum_one, mul_one]
      symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
      · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => by simp [hw']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y _ => by simp [hw']
    · simp
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : 0 < P_WVX.fst.pmf w
  · have hw' : 0 < Q.fst.pmf w := hQfst ▸ hw
    rw [dite_eq_left hw', dite_eq_left hw, hQfst]
    congr 2
    refine probDist_eq_of_toVec ?_; funext ⟨v, y2⟩
    simp only [toVec, condDist]
    rw [hQfst]
    simp only [Q, ProbDist.map, DMC.joint, dmcPrecomp]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
      · rw [Finset.sum_div, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single y2]
          · simp [div_mul_eq_mul_div]
          · intro y' _ hy'; simp [hy']
          · simp
        · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hv']
        · simp
      · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hv']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => Finset.sum_eq_zero fun y' _ => by simp [hw']
    · simp
  · have hw' : ¬ 0 < Q.fst.pmf w := fun h => hw (hQfst ▸ h)
    rw [dite_eq_right hw', dite_eq_right hw]

/-- Conditional decomposition `I(V; K | W) = ∑_{w : P(w) > 0} P(w) I(V; K | W = w)`. -/
lemma cmi_V_K_W_eq_sum {Z W₀ V X Y₁ Y₂ : Type*}
    [Fintype Z] [Fintype W₀] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist Z)
    (fW : Z → W₀) (fV : Z → V) (fX : Z → X) :
    let P_WVX : ProbDist (W₀ × V × X) := P.map fun t => (fW t, fV t, fX t)
    condMutualInfo (P.map fun t => (fV t, kappa W (fX t), fW t)) =
      ∑ w : W₀, if hw : 0 < P_WVX.fst.pmf w then
        P_WVX.fst.pmf w * mutualInfo ((condDist P_WVX w hw).map fun t => (t.1, kappa W t.2))
      else 0 := by
  classical
  intro P_WVX
  let Q : ProbDist (W₀ × V × RowClass W) := P_WVX.map fun t => (t.1, t.2.1, kappa W t.2.2)
  have hmap : P.map (fun t => (fV t, kappa W (fX t), fW t)) = Q.map fun t => (t.2.1, t.2.2, t.1) := by
    dsimp only [Q, P_WVX]; rw [map_comp_eq, map_comp_eq]; rfl
  rw [hmap, condMutualInfo_eq_sum_condDist Q]
  have hQfst : Q.fst = P_WVX.fst := by
    rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [Q]; rw [map_comp_eq]; rfl
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : 0 < P_WVX.fst.pmf w
  · have hw' : 0 < Q.fst.pmf w := hQfst ▸ hw
    rw [dite_eq_left hw', dite_eq_left hw, hQfst]
    congr 2
    refine probDist_eq_of_toVec ?_; funext ⟨v, k⟩
    simp only [toVec, condDist]
    rw [hQfst]
    simp only [Q, ProbDist.map]
    rw [Finset.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun x _ => by by_cases hk : kappa W x = k <;> simp [hk]
        · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => by simp [hv']
        · simp
      · intro v' _ hv'; refine Finset.sum_eq_zero fun x _ => by simp [hv']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun vx _ => by simp [hw']
    · simp
  · have hw' : ¬ 0 < Q.fst.pmf w := fun h => hw (hQfst ▸ h)
    rw [dite_eq_right hw', dite_eq_right hw]

/-- Key Marton converse bound for any single pre-closure auxiliary distribution `Pwuvx`:
if `(R₁, R₂)` satisfies Marton's inequalities under `Pwuvx`, then
`0 ≤ C₁ W - R₁` and `R₂ ≤ (C₁ W - R₁) + etaHat W (C₁ W - R₁) + mStar W P_X`. -/
lemma marton_preClosure_rate_le {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {kW kU kV : ℕ}
    (Pwuvx : ProbDist (Fin kW × Fin kU × Fin kV × X)) {R₁ R₂ : ℝ}
    (h1 : R₁ ≤ mutualInfo ((bcJoint W (fun t => t.2.2.2) Pwuvx).map fun z => ((z.1.1, z.1.2.1), z.2.1)))
    (h3 : R₁ + R₂ ≤
      mutualInfo ((bcJoint W (fun t => t.2.2.2) Pwuvx).map fun z => ((z.1.1, z.1.2.1), z.2.1)) +
      condMutualInfo ((bcJoint W (fun t => t.2.2.2) Pwuvx).map fun z => (z.1.2.2.1, z.2.2, z.1.1)) -
      condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1)))
    (h4 : R₁ + R₂ ≤
      condMutualInfo ((bcJoint W (fun t => t.2.2.2) Pwuvx).map fun z => (z.1.2.1, z.2.1, z.1.1)) +
      mutualInfo ((bcJoint W (fun t => t.2.2.2) Pwuvx).map fun z => ((z.1.1, z.1.2.2.1), z.2.2)) -
      condMutualInfo (Pwuvx.map fun t => (t.2.1, t.2.2.1, t.1))) :
    let px : ProbDist X := Pwuvx.map fun t => t.2.2.2
    0 ≤ C₁ W - R₁ ∧ R₂ ≤ (C₁ W - R₁) + etaHat W (C₁ W - R₁) + mStar W px := by
  classical
  intro px
  let joint := bcJoint W (fun t : Fin kW × Fin kU × Fin kV × X => t.2.2.2) Pwuvx
  let P_WUX : ProbDist ((Fin kW × Fin kU) × X) := Pwuvx.map fun t => ((t.1, t.2.1), t.2.2.2)
  let P_WVX : ProbDist (Fin kW × Fin kV × X) := Pwuvx.map fun t => (t.1, t.2.2.1, t.2.2.2)
  let P_WX : ProbDist (Fin kW × X) := Pwuvx.map fun t => (t.1, t.2.2.2)
  have hPWUX_snd : P_WUX.snd = px := by rw [probDist_snd_eq_map]; dsimp only [P_WUX, px]; rw [map_comp_eq]; rfl
  have hPWX_snd : P_WX.snd = px := by rw [probDist_snd_eq_map]; dsimp only [P_WX, px]; rw [map_comp_eq]; rfl
  have hIWU_Y1 : mutualInfo (joint.map fun z => ((z.1.1, z.1.2.1), z.2.1)) =
      mutualInfo (((dmcPrecomp (marginalFst W) Prod.snd).joint P_WUX).map fun z => (z.1.1, z.2)) :=
    congr_arg mutualInfo (bcJoint_map_y1 W (fun t => t.2.2.2) Pwuvx (fun t => (t.1, t.2.1)))
  have hmi_decomp := mi_aux_channel_eq_sub_sum (marginalFst W) P_WUX
  have hIX_le_C1 : (marginalFst W).mutualInfo px ≤ C₁ W := by
    obtain ⟨M, hM⟩ := (bddAbove_of_continuous_on_simplex (continuous_dmcMIVec (marginalFst W))
      (fun q => (dmcMIVec_toVec (marginalFst W) q).symm)).1
    exact le_csSup ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q, rfl⟩⟩ ⟨px, rfl⟩
  have hsum_nn : 0 ≤ ∑ wu : Fin kW × Fin kU,
      if h : 0 < P_WUX.fst.pmf wu then P_WUX.fst.pmf wu * (marginalFst W).mutualInfo (condDist P_WUX wu h) else 0 :=
    Finset.sum_nonneg fun wu _ => by split_ifs with h; exact mul_nonneg (le_of_lt h) (mutualInfo_nonneg _); exact le_rfl
  have hIWU_le_C1 : mutualInfo (joint.map fun z => ((z.1.1, z.1.2.1), z.2.1)) ≤ C₁ W := by
    rw [hIWU_Y1, hmi_decomp, hPWUX_snd]; linarith
  have hgap_nonneg : 0 ≤ C₁ W - R₁ := by linarith
  refine ⟨hgap_nonneg, ?_⟩
  -- H(K | W, U) ≤ etaHat W (C₁ W - R₁) by Lemma 1(c)
  have hHK_le : condEntropy (Pwuvx.map fun t => (kappa W t.2.2.2, (t.1, t.2.1))) ≤ etaHat W (C₁ W - R₁) := by
    have hmap : Pwuvx.map (fun t => (kappa W t.2.2.2, (t.1, t.2.1))) = P_WUX.map fun p => (kappa W p.2, p.1) := by
      dsimp only [P_WUX]; rw [map_comp_eq]; rfl
    rw [hmap]
    have hcond_le : condMutualInfo (((dmcPrecomp (marginalFst W) Prod.snd).joint P_WUX).map
        fun z => (z.1.2, z.2, z.1.1)) ≤ C₁ W - R₁ := by
      rw [condMutualInfo_channel_eq_sum]
      rw [hIWU_Y1, hmi_decomp, hPWUX_snd] at h1; linarith
    exact (modulus_condEntropy_le_of_aux_X W P_WUX).trans (etaHat_mono W (condMutualInfo_nonneg _) hcond_le)
  have hIUV_ge := cmi_VK_sub_UV_le_condEntropy Pwuvx (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => kappa W t.2.2.2)
  -- Bound I(V; Y₂ | W) - I(V; K | W) ≤ ∑_w P(w) G_K(q_w)
  have hPw : P_WVX.fst = P_WX.fst := by
    rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [P_WVX, P_WX]; rw [map_comp_eq, map_comp_eq]; rfl
  have hIV_bound : condMutualInfo (joint.map fun z => (z.1.2.2.1, z.2.2, z.1.1)) -
      condMutualInfo (Pwuvx.map fun t => (t.2.2.1, kappa W t.2.2.2, t.1)) ≤
      ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * GKFunc W (condDist P_WX w h) else 0 := by
    rw [bcJoint_cmi_V_Y2_W W Pwuvx (fun t => t.1) (fun t => t.2.2.1) (fun t => t.2.2.2),
        cmi_V_K_W_eq_sum W Pwuvx (fun t => t.1) (fun t => t.2.2.1) (fun t => t.2.2.2), ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : 0 < P_WVX.fst.pmf w
    · have hw' : 0 < P_WX.fst.pmf w := hPw ▸ hw
      rw [dite_eq_left hw, dite_eq_left hw, dite_eq_left hw', ← mul_sub, hPw]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hw')
      have hQsnd : (condDist P_WVX w hw).snd = condDist P_WX w hw' := by
        refine probDist_eq_of_toVec ?_; funext x
        simp only [toVec, ProbDist.snd, condDist]
        rw [hPw, ← Finset.sum_div]; congr 1
        simp only [P_WVX, P_WX, ProbDist.map]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single t.2.2.1]
        · by_cases hc : t.1 = w ∧ t.2.2.2 = x
          · simp [hc.1, hc.2]
          · simp only [Prod.mk.injEq, true_and, hc, ↓reduceIte]
        · intro v' _ hv'; by_cases hc : (t.1, t.2.2.1, t.2.2.2) = (w, v', x)
          · simp only [Prod.mk.injEq] at hc; exact (hv' hc.2.1.symm).elim
          · simp [hc]
        · simp
      rw [← hQsnd]; exact variational_f2K_le_GKFunc W (condDist P_WVX w hw)
    · have hw' : ¬ 0 < P_WX.fst.pmf w := fun h => hw (hPw ▸ h)
      rw [dite_eq_right hw, dite_eq_right hw, dite_eq_right hw']; ring_nf; exact le_rfl
  -- Form the convex combination in pairSlice W px
  have hpair_mem : (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * GKFunc W (condDist P_WX w h) else 0,
      ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then
        P_WX.fst.pmf w * (GKFunc W (condDist P_WX w h) - f12Func W (condDist P_WX w h)) else 0) ∈ pairSlice W px := by
    rw [mem_pairSlice_iff]
    let q : Fin kW → ProbDist X := fun w => if h : 0 < P_WX.fst.pmf w then condDist P_WX w h else px
    refine ⟨kW, fun w => P_WX.fst.pmf w, q, fun w => P_WX.fst.nonneg w, P_WX.fst.sum_one, ?_, ?_, ?_⟩
    · intro x; rw [← hPWX_snd]; unfold ProbDist.snd
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : 0 < P_WX.fst.pmf w
      · simp only [q, hw, ↓reduceDIte, condDist]; field_simp [ne_of_gt hw]
      · have hw0 : P_WX.fst.pmf w = 0 := le_antisymm (not_lt.1 hw) (P_WX.fst.nonneg w)
        have hwx0 : P_WX.pmf (w, x) = 0 := by
          have hle : P_WX.pmf (w, x) ≤ P_WX.fst.pmf w := by
            unfold ProbDist.fst; exact Finset.single_le_sum (fun x' _ => P_WX.nonneg (w, x')) (Finset.mem_univ x)
          linarith [P_WX.nonneg (w, x)]
        simp [hw0, hwx0]
    · dsimp only; refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : 0 < P_WX.fst.pmf w; simp [q, hw]
      have hw0 : P_WX.fst.pmf w = 0 := le_antisymm (not_lt.1 hw) (P_WX.fst.nonneg w); simp [hw0]
    · dsimp only; refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : 0 < P_WX.fst.pmf w; simp [q, hw]
      have hw0 : P_WX.fst.pmf w = 0 := le_antisymm (not_lt.1 hw) (P_WX.fst.nonneg w); simp [hw0]
  have hR2_le1 : R₂ ≤ (C₁ W - R₁) + etaHat W (C₁ W - R₁) +
      ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * GKFunc W (condDist P_WX w h) else 0 := by
    linarith
  have hR2_le2 : R₂ ≤ (C₁ W - R₁) + etaHat W (C₁ W - R₁) +
      (f12Func W px + ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then
        P_WX.fst.pmf w * (GKFunc W (condDist P_WX w h) - f12Func W (condDist P_WX w h)) else 0) := by
    have hcr1 := condMutualInfo_eq_mi_sub joint (fun z => z.1.1) (fun z => z.1.2.1) (fun z => z.2.1)
    have hcr2 := condMutualInfo_eq_mi_sub joint (fun z => z.1.1) (fun z => z.1.2.2.1) (fun z => z.2.2)
    have hIW_Y1 : mutualInfo (joint.map fun z => (z.1.1, z.2.1)) =
        (marginalFst W).mutualInfo px -
        ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * (marginalFst W).mutualInfo (condDist P_WX w h) else 0 := by
      rw [bcJoint_map_y1 W (fun t => t.2.2.2) Pwuvx Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
    have hIW_Y2 : mutualInfo (joint.map fun z => (z.1.1, z.2.2)) =
        (marginalSnd W).mutualInfo px -
        ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * (marginalSnd W).mutualInfo (condDist P_WX w h) else 0 := by
      rw [bcJoint_map_y2 W (fun t => t.2.2.2) Pwuvx Prod.fst, mi_aux_channel_eq_sub_sum, hPWX_snd]
    have hdiff_W : mutualInfo (joint.map fun z => (z.1.1, z.2.2)) - mutualInfo (joint.map fun z => (z.1.1, z.2.1)) =
        f12Func W px - ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then
          P_WX.fst.pmf w * f12Func W (condDist P_WX w h) else 0 := by
      rw [hIW_Y2, hIW_Y1]; unfold f12Func
      have hsub : (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * (marginalSnd W).mutualInfo (condDist P_WX w h) else 0) -
          (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * (marginalFst W).mutualInfo (condDist P_WX w h) else 0) =
          ∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then
            P_WX.fst.pmf w * ((marginalSnd W).mutualInfo (condDist P_WX w h) - (marginalFst W).mutualInfo (condDist P_WX w h)) else 0 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : 0 < P_WX.fst.pmf w <;> simp [h, mul_sub]
      linarith
    have hsum_split : (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then
          P_WX.fst.pmf w * (GKFunc W (condDist P_WX w h) - f12Func W (condDist P_WX w h)) else 0) =
        (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * GKFunc W (condDist P_WX w h) else 0) -
        (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * f12Func W (condDist P_WX w h) else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : 0 < P_WX.fst.pmf w <;> simp [h, mul_sub]
    linarith
  -- Conclude via mTilde = mStar
  have hm_eq := (mTilde_eq_mStar_and_card W px).1
  have hcomp_ch := isCompact_convexHull_pairGraph W
  have hK_comp : IsCompact (pairSlice W px) := by
    have hcl : IsClosed (pairSlice W px) := hcomp_ch.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : pairSlice W px ⊆ Prod.snd '' convexHull ℝ (pairGraph W) := fun y hy => ⟨(toVec px, y), hy, rfl⟩
    exact IsCompact.of_isClosed_subset (hcomp_ch.image continuous_snd) hcl hsub
  have hcont_obj : Continuous (fun y : ℝ × ℝ => min y.1 (y.2 + f12Func W px)) :=
    continuous_fst.min (continuous_snd.add continuous_const)
  obtain ⟨ystar, _, hystar_max⟩ := hK_comp.exists_isMaxOn ⟨_, hpair_mem⟩ hcont_obj.continuousOn
  have hmin_le : min
      (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * GKFunc W (condDist P_WX w h) else 0)
      ((∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then
          P_WX.fst.pmf w * (GKFunc W (condDist P_WX w h) - f12Func W (condDist P_WX w h)) else 0) + f12Func W px) ≤
      mStar W px := by
    rw [← hm_eq]
    exact le_csSup ⟨min ystar.1 (ystar.2 + f12Func W px), by rintro _ ⟨y, hy, rfl⟩; exact hystar_max hy⟩
      ⟨_, hpair_mem, rfl⟩
  have hmin_ge : R₂ - ((C₁ W - R₁) + etaHat W (C₁ W - R₁)) ≤
      min (∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then P_WX.fst.pmf w * GKFunc W (condDist P_WX w h) else 0)
        ((∑ w : Fin kW, if h : 0 < P_WX.fst.pmf w then
          P_WX.fst.pmf w * (GKFunc W (condDist P_WX w h) - f12Func W (condDist P_WX w h)) else 0) + f12Func W px) :=
    le_min (by linarith) (by linarith)
  linarith

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
