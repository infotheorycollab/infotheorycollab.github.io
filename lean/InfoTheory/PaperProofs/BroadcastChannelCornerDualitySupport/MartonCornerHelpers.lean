import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCorner

/-!
# Helpers for Theorem 2(c) (`thm:duality`): Pre-Closure Marton Region & Projections

Small, fast helper module supporting `MartonCornerConverse` and `MartonCornerTheorem`:
- `probDist_fst_eq_map`, `probDist_snd_eq_map`: marginals as `ProbDist.map`.
- `martonPreClosure`, `martonInnerBound_eq_closure_preClosure`.
- `mStar_nonneg`, `continuousOn_mStar`.
- `condMutualInfo_eq_sum_condDist`: `I(A; B | W) = ∑_{w : P(w) > 0} P(w) I(A; B | W = w)`.
- `bcJoint`, `bcJoint_map_fst_y1`, `bcJoint_map_fst_y2`: reusable channel-projection identities
  that avoid duplicating nested finite-sum proofs across the Marton converse and achievability.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

lemma probDist_fst_eq_map {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (A × B)) :
    P.fst = P.map Prod.fst := by
  classical
  refine probDist_eq_of_toVec ?_; funext a
  simp only [toVec, ProbDist.fst, ProbDist.map]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => by simp [ha']
  · simp

lemma probDist_snd_eq_map {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (A × B)) :
    P.snd = P.map Prod.snd := by
  classical
  refine probDist_eq_of_toVec ?_; funext b
  simp only [toVec, ProbDist.snd, ProbDist.map]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; refine Finset.sum_eq_zero fun a _ => by simp [hb']
  · simp

/-- Pre-closure Marton achievable region (the set inside `closure` in `martonInnerBound`). -/
def martonPreClosure {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ (kW kU kV : ℕ) (Pwuvx : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      let joint : ProbDist ((Fin kW × Fin kU × Fin kV × X) × (Y₁ × Y₂)) :=
        { pmf := fun z => Pwuvx.pmf z.1 * W.trans z.1.2.2.2 z.2
          nonneg := fun z => mul_nonneg (Pwuvx.nonneg z.1) (W.nonneg z.1.2.2.2 z.2)
          sum_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, W.sum_one, mul_one, Pwuvx.sum_one] }
      let IWU_Y1 := mutualInfo (joint.map (fun z => ((z.1.1, z.1.2.1), z.2.1)))
      let IWV_Y2 := mutualInfo (joint.map (fun z => ((z.1.1, z.1.2.2.1), z.2.2)))
      let IU_Y1_W := condMutualInfo (joint.map (fun z => (z.1.2.1, z.2.1, z.1.1)))
      let IV_Y2_W := condMutualInfo (joint.map (fun z => (z.1.2.2.1, z.2.2, z.1.1)))
      let IUV_W := condMutualInfo (Pwuvx.map (fun t => (t.2.1, t.2.2.1, t.1)))
      p.1 ≤ IWU_Y1 ∧ p.2 ≤ IWV_Y2 ∧
      p.1 + p.2 ≤ IWU_Y1 + IV_Y2_W - IUV_W ∧
      p.1 + p.2 ≤ IU_Y1_W + IWV_Y2 - IUV_W }

lemma martonInnerBound_eq_closure_preClosure {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) :
    martonInnerBound W = closure (martonPreClosure W) := rfl

/-- `0 ≤ mStar W p` for every input distribution `p`. -/
lemma mStar_nonneg {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    0 ≤ mStar W p := by
  have hm := (mTilde_eq_mStar_and_card W p).1
  rw [← hm]
  have hmem : (GKFunc W p, GKFunc W p - f12Func W p) ∈ pairSlice W p := by
    rw [mem_pairSlice_iff]
    exact ⟨1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun x => by simp, by simp, by simp⟩
  have hcomp_ch := isCompact_convexHull_pairGraph W
  have hK_comp : IsCompact (pairSlice W p) := by
    have hcl : IsClosed (pairSlice W p) :=
      hcomp_ch.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : pairSlice W p ⊆ Prod.snd '' convexHull ℝ (pairGraph W) := fun y hy => ⟨(toVec p, y), hy, rfl⟩
    exact IsCompact.of_isClosed_subset (hcomp_ch.image continuous_snd) hcl hsub
  have hcont_obj : Continuous (fun y : ℝ × ℝ => min y.1 (y.2 + f12Func W p)) :=
    continuous_fst.min (continuous_snd.add continuous_const)
  obtain ⟨ystar, _, hystar_max⟩ := hK_comp.exists_isMaxOn ⟨_, hmem⟩ hcont_obj.continuousOn
  have hle : min (GKFunc W p) (GKFunc W p - f12Func W p + f12Func W p) ≤ mTilde W p :=
    le_csSup ⟨min ystar.1 (ystar.2 + f12Func W p), by rintro _ ⟨y, hy, rfl⟩; exact hystar_max hy⟩
      ⟨_, hmem, rfl⟩
  have h0 : 0 ≤ GKFunc W p := GKFunc_nonneg W p
  have hmin : min (GKFunc W p) (GKFunc W p - f12Func W p + f12Func W p) = GKFunc W p := by
    rw [sub_add_cancel, min_self]
  linarith

open Classical in
/-- Continuity of `p ↦ mStar W p` on `simplex X` (infimum of jointly continuous `psiCurve` over compact `[0, 1]`). -/
lemma continuousOn_mStar {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    ContinuousOn (fun v : X → ℝ => if hv : v ∈ simplex X then mStar W (ofSimplex hv) else 0) (simplex X) := by
  classical
  have hcont := (corner_duality_part_a W).2.1
  have hcomp : IsCompact (simplex X ×ˢ Set.Icc (0 : ℝ) 1) := (isCompact_simplex X).prod isCompact_Icc
  have hunif : UniformContinuousOn
      (fun pl : (X → ℝ) × ℝ => if hv : pl.1 ∈ simplex X then psiCurve W (ofSimplex hv) pl.2 else 0)
      (simplex X ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.continuousOn_iff]
  intro v hv ε hε
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hdist⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun u hu hduv => ?_⟩
  simp only [hv, hu, ↓reduceDIte]
  have hbdd : ∀ p : ProbDist X, BddBelow { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W p lam } := fun p => by
    have hcp : ContinuousOn (fun lam => psiCurve W p lam) (Set.Icc (0 : ℝ) 1) := by
      have hcomp_c : ContinuousOn (fun lam : ℝ => (toVec p, lam)) (Set.Icc (0 : ℝ) 1) :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hmaps : Set.MapsTo (fun lam : ℝ => (toVec p, lam)) (Set.Icc (0 : ℝ) 1) (simplex X ×ˢ Set.Icc (0 : ℝ) 1) :=
        fun lam hlam => ⟨toVec_mem_simplex p, hlam⟩
      have hc := hcont.comp hcomp_c hmaps
      refine hc.congr fun lam _ => ?_
      simp only [Function.comp_def, toVec_mem_simplex, ↓reduceDIte, ofSimplex_toVec]
    obtain ⟨lam0, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hcp
    exact ⟨psiCurve W p lam0, by rintro _ ⟨lam, hlam, rfl⟩; exact hmin hlam⟩
  have hle1 : mStar W (ofSimplex hu) ≤ mStar W (ofSimplex hv) + ε / 2 := by
    unfold mStar
    have hne : { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hv) lam }.Nonempty :=
      ⟨psiCurve W (ofSimplex hv) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    suffices sInf { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hu) lam } - ε / 2 ≤
        sInf { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hv) lam } by linarith
    refine le_csInf hne ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have h1 : sInf { v : ℝ | ∃ l ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hu) l } ≤
        psiCurve W (ofSimplex hu) lam := csInf_le (hbdd _) ⟨lam, hlam, rfl⟩
    have hd : dist (u, lam) (v, lam) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hduv
    have hdiff := hdist (u, lam) ⟨hu, hlam⟩ (v, lam) ⟨hv, hlam⟩ hd
    simp only [hu, hv, ↓reduceDIte, Real.dist_eq] at hdiff
    linarith [(abs_lt.1 hdiff).2]
  have hle2 : mStar W (ofSimplex hv) ≤ mStar W (ofSimplex hu) + ε / 2 := by
    unfold mStar
    have hne : { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hu) lam }.Nonempty :=
      ⟨psiCurve W (ofSimplex hu) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    suffices sInf { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hv) lam } - ε / 2 ≤
        sInf { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hu) lam } by linarith
    refine le_csInf hne ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have h1 : sInf { v : ℝ | ∃ l ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W (ofSimplex hv) l } ≤
        psiCurve W (ofSimplex hv) lam := csInf_le (hbdd _) ⟨lam, hlam, rfl⟩
    have hd : dist (v, lam) (u, lam) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]; exact hduv
    have hdiff := hdist (v, lam) ⟨hv, hlam⟩ (u, lam) ⟨hu, hlam⟩ hd
    simp only [hu, hv, ↓reduceDIte, Real.dist_eq] at hdiff
    linarith [(abs_lt.1 hdiff).2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- General conditional mutual information decomposition over the conditioning variable:
`I(A; B | W) = ∑_{w : P(w) > 0} P(w) I(A; B | W = w)`. -/
lemma condMutualInfo_eq_sum_condDist {W₀ A B : Type*} [Fintype W₀] [Fintype A] [Fintype B]
    (P : ProbDist (W₀ × A × B)) :
    condMutualInfo (P.map fun t => (t.2.1, t.2.2, t.1)) =
      ∑ w : W₀, if h : 0 < P.fst.pmf w then P.fst.pmf w * mutualInfo (condDist P w h) else 0 := by
  classical
  let P1 : ProbDist (W₀ × A) := P.map fun t => (t.1, t.2.1)
  let P2 : ProbDist (W₀ × B) := P.map fun t => (t.1, t.2.2)
  have h1 := condEntropy_eq_sum_condDist P1
  have h2 := condEntropy_eq_sum_condDist P2
  have h3 := condEntropy_eq_sum_condDist P
  have hfst1 : P1.fst = P.fst := by
    rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [P1]; rw [map_comp_eq]; rfl
  have hfst2 : P2.fst = P.fst := by
    rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [P2]; rw [map_comp_eq]; rfl
  have hlhs : condMutualInfo (P.map fun t => (t.2.1, t.2.2, t.1)) =
      condEntropy (P1.map Prod.swap) + condEntropy (P2.map Prod.swap) - condEntropy (P.map Prod.swap) := by
    unfold condMutualInfo condEntropy
    dsimp only [P1, P2]
    simp only [map_comp_eq, Function.comp_def, Prod.swap]
    have hs1 : (P.map fun t => (t.2.1, t.1)).snd = P.map fun x => x.1 := by
      rw [probDist_snd_eq_map, map_comp_eq]; rfl
    have hs2 : (P.map fun t => (t.2.2, t.1)).snd = P.map fun x => x.1 := by
      rw [probDist_snd_eq_map, map_comp_eq]; rfl
    have hs3 : (P.map Prod.swap).snd = P.map fun x => x.1 := by
      rw [probDist_snd_eq_map, map_comp_eq]; rfl
    have e3 : shannonEntropy (P.map fun t => (t.2.1, t.2.2, t.1)) =
        shannonEntropy (P.map Prod.swap) := by
      let e : A × B × W₀ ≃ (A × B) × W₀ :=
        { toFun := fun s => ((s.1, s.2.1), s.2.2)
          invFun := fun s => (s.1.1, s.1.2, s.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    rw [hs1, hs2, hs3, e3]; ring
  rw [hlhs, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : 0 < P.fst.pmf w
  · have hw1 : 0 < P1.fst.pmf w := hfst1 ▸ hw
    have hw2 : 0 < P2.fst.pmf w := hfst2 ▸ hw
    rw [dite_eq_left hw1, dite_eq_left hw2, dite_eq_left hw, dite_eq_left hw]
    have hc1 : condDist P1 w hw1 = (condDist P w hw).fst := by
      refine probDist_eq_of_toVec ?_; funext a
      simp only [toVec, condDist]
      rw [hfst1]
      simp only [ProbDist.fst, P1, ProbDist.map]
      rw [← Finset.sum_div]; congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => by simp [ha']
        · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun ab _ => by simp [hw']
      · simp
    have hc2 : condDist P2 w hw2 = (condDist P w hw).snd := by
      refine probDist_eq_of_toVec ?_; funext b
      simp only [toVec, condDist]
      rw [hfst2]
      simp only [ProbDist.snd, P2, ProbDist.map]
      rw [← Finset.sum_div]; congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b]; simp; intro b' _ hb'; simp [hb']; simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun ab _ => by simp [hw']
      · simp
    rw [hfst1, hfst2, hc1, hc2]; unfold mutualInfo; ring
  · have hw1 : ¬ 0 < P1.fst.pmf w := fun h => hw (hfst1 ▸ h)
    have hw2 : ¬ 0 < P2.fst.pmf w := fun h => hw (hfst2 ▸ h)
    rw [dite_eq_right hw1, dite_eq_right hw2, dite_eq_right hw, dite_eq_right hw]; ring

/-- Joint distribution of an arbitrary auxiliary-plus-input variable `Z` (with input projection
`projX : Z → X`) and the broadcast channel output `(Y₁, Y₂)`. -/
def bcJoint {Z X Y₁ Y₂ : Type*} [Fintype Z] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (projX : Z → X) (P : ProbDist Z) : ProbDist (Z × (Y₁ × Y₂)) where
  pmf z := P.pmf z.1 * W.trans (projX z.1) z.2
  nonneg z := mul_nonneg (P.nonneg z.1) (W.nonneg (projX z.1) z.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one]

/-- Generic first-receiver marginal projection of `bcJoint`:
`(g(Z), Y₁)` has the same law as `((dmcPrecomp (marginalFst W) Prod.snd).joint (P.map (g, projX))).map (fst, snd)`. -/
lemma bcJoint_map_y1 {Z A X Y₁ Y₂ : Type*} [Fintype Z] [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (projX : Z → X) (P : ProbDist Z) (g : Z → A) :
    (bcJoint W projX P).map (fun z => (g z.1, z.2.1)) =
      ((dmcPrecomp (marginalFst W) Prod.snd).joint (P.map fun t => (g t, projX t))).map fun z => (z.1.1, z.2) := by
  classical
  refine probDist_eq_of_toVec ?_; funext ⟨a, y1⟩
  simp only [toVec, ProbDist.map, bcJoint, DMC.joint, dmcPrecomp, marginalFst]
  symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · trans (∑ x : X, (∑ t : Z, if (g t, projX t) = (a, x) then P.pmf t else 0) * ∑ y2 : Y₂, W.trans x (y1, y2))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y1]
      · simp
      · intro y' _ hy; simp [hy]
      · simp
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (projX t)]
      · by_cases ha : g t = a
        · simp only [Prod.mk.injEq, ha, ↓reduceIte, Finset.mul_sum]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
          · simp
          · intro y' _ hy; refine Finset.sum_eq_zero fun y2 _ => by simp [hy]
          · simp
        · simp only [Prod.mk.injEq, ha, false_and, ↓reduceIte, zero_mul]
          symm; refine Finset.sum_eq_zero fun y _ => by simp
      · intro x' _ hx'; simp [Prod.mk.injEq, hx'.symm]
      · simp
  · intro a' _ ha'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [ha']
  · simp

/-- Generic second-receiver marginal projection of `bcJoint`:
`(g(Z), Y₂)` has the same law as `((dmcPrecomp (marginalSnd W) Prod.snd).joint (P.map (g, projX))).map (fst, snd)`. -/
lemma bcJoint_map_y2 {Z A X Y₁ Y₂ : Type*} [Fintype Z] [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (projX : Z → X) (P : ProbDist Z) (g : Z → A) :
    (bcJoint W projX P).map (fun z => (g z.1, z.2.2)) =
      ((dmcPrecomp (marginalSnd W) Prod.snd).joint (P.map fun t => (g t, projX t))).map fun z => (z.1.1, z.2) := by
  classical
  refine probDist_eq_of_toVec ?_; funext ⟨a, y2⟩
  simp only [toVec, ProbDist.map, bcJoint, DMC.joint, dmcPrecomp, marginalSnd]
  symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · trans (∑ x : X, (∑ t : Z, if (g t, projX t) = (a, x) then P.pmf t else 0) * ∑ y1 : Y₁, W.trans x (y1, y2))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y2]
      · simp
      · intro y' _ hy; simp [hy]
      · simp
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (projX t)]
      · by_cases ha : g t = a
        · simp only [Prod.mk.injEq, ha, ↓reduceIte, Finset.mul_sum]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2]
          · simp
          · intro y' _ hy; refine Finset.sum_eq_zero fun y1 _ => by simp [hy]
          · simp
        · simp only [Prod.mk.injEq, ha, false_and, ↓reduceIte, zero_mul]
          symm; refine Finset.sum_eq_zero fun y _ => by simp
      · intro x' _ hx'; simp [Prod.mk.injEq, hx'.symm]
      · simp
  · intro a' _ ha'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [ha']
  · simp

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
