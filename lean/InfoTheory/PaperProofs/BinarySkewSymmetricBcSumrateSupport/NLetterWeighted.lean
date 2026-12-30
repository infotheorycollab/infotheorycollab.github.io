import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ChannelDualProduct
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.MergeIdentities
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.NLetterEntropy
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.SlopeObstruction

/-! # The BSSC n-letter one-point dual criterion -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations
  (probDist_map_pair_fst probDist_map_pair_snd probDist_prod_map mutualInfo_prod_indep)

private noncomputable def martonConditionOn {W A : Type*} [Fintype W] [Fintype A]
    (P : ProbDist (W × A)) (w : W) (hw : P.fst.pmf w ≠ 0) : ProbDist A where
  pmf t := P.pmf (w, t) / P.fst.pmf w
  nonneg t := div_nonneg (P.nonneg _) (P.fst.nonneg w)
  sum_one := by rw [← Finset.sum_div]; exact div_self hw

private def martonGroupJoint {W A B : Type*} : ((W × A) × B) ≃ (W × (A × B)) :=
  Equiv.prodAssoc W A B

private lemma marton_group_map_pmf {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (y : B) : (P.map e).pmf y = P.pmf (e.symm y) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    have h : e x ≠ y := fun h => hx (e.injective (h.trans (e.apply_symm_apply y).symm))
    simp [h]
  · simp

private lemma marton_image_condEntropy_fibres {X Y Z W U V A : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V] [Fintype A]
    (T : BroadcastChannel X Y Z) (P : ProbDist (W × U × V × X))
    (f : ((U × V × X) × (Y × Z)) → A) :
    let J := bcMartonJoint T P
    condEntropy (J.map (fun j => (f (j.1.2, j.2), j.1.1))) =
      ∑ w, if hw : P.fst.pmf w = 0 then 0 else
        P.fst.pmf w * shannonEntropy ((bcDualJoint T (martonConditionOn P w hw)).map f) := by
  classical
  intro J
  let e := martonGroupJoint (W := W) (A := U × V × X) (B := Y × Z)
  let J' := J.map e
  have hJointPMF (p : W × ((U × V × X) × (Y × Z))) :
      J'.pmf p = P.pmf (p.1, p.2.1) * T.trans p.2.1.2.2 p.2.2 := by
    rw [marton_group_map_pmf]
    rfl
  have hMap : J.map (fun j => (f (j.1.2, j.2), j.1.1)) = J'.map (fun j => (f j.2, j.1)) := by
    show _ = (J.map e).map _
    rw [Bridge.map_comp_eq]
    rfl
  have hFibre (w : W) (a : A) :
      (J'.map (fun j => (f j.2, j.1))).pmf (a, w) =
        ∑ t : ((U × V × X) × (Y × Z)), if f t = a then P.pmf (w, t.1) * T.trans t.1.2.2 t.2 else 0 := by
    unfold ProbDist.map
    dsimp only
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w]
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp [hJointPMF]
    · intro w' _ hne
      exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · simp
  rw [hMap, MutualInformationSharpContinuity.condEntropy_eq_sum_Gu]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.fst.pmf w = 0
  · rw [dite_eq_left hw]
    have hZero (t : U × V × X) : P.pmf (w, t) = 0 := by
      have hLe : P.pmf (w, t) ≤ P.fst.pmf w := Finset.single_le_sum (fun t _ => P.nonneg (w, t)) (Finset.mem_univ t)
      exact le_antisymm (hLe.trans_eq hw) (P.nonneg _)
    have he : (fun a => (J'.map (fun j => (f j.2, j.1))).pmf (a, w)) = fun _ => 0 := by
      funext a
      rw [hFibre]
      simp [hZero]
    rw [he, MutualInformationSharpContinuity.Gu_zero]
  · rw [dite_eq_right hw]
    let R := (bcDualJoint T (martonConditionOn P w hw)).map f
    have he (a : A) : (J'.map (fun j => (f j.2, j.1))).pmf (a, w) = P.fst.pmf w * R.pmf a := by
      rw [hFibre]
      unfold R ProbDist.map bcDualJoint martonConditionOn
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ha : f t = a
      · simp only [ha, ite_true]
        field_simp [hw]
      · simp [ha]
    rw [show (fun a => (J'.map (fun j => (f j.2, j.1))).pmf (a, w)) = (fun a => P.fst.pmf w * R.pmf a) from funext he,
      barrier_fiber_entropy_mul _ (P.fst.nonneg w) _ R.nonneg]
    change P.fst.pmf w * MutualInformationSharpContinuity.Gu R.pmf = P.fst.pmf w * shannonEntropy R
    simp [MutualInformationSharpContinuity.Gu, R.sum_one, shannonEntropy, negPLogP, log2]

private lemma marton_mi_chain_map {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (J : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) :
    mutualInfo (J.map (fun j => ((a j, b j), c j))) =
      mutualInfo (J.map (fun j => (a j, c j))) +
        condMutualInfo (J.map (fun j => (b j, c j, a j))) := by
  unfold mutualInfo condMutualInfo
  rw [probDist_map_pair_fst, probDist_map_pair_snd, probDist_map_pair_fst, probDist_map_pair_snd]
  simp only [Bridge.map_comp_eq, Function.comp_def]
  let e : ((A × B) × C) ≃ (B × C × A) :=
    { toFun := fun t => (t.1.2, t.2, t.1.1)
      invFun := fun t => ((t.2.2, t.1), t.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hab : J.map (fun j => (b j, a j)) = (J.map (fun j => (a j, b j))).map (Equiv.prodComm A B) := by
    rw [Bridge.map_comp_eq]; rfl
  have hac : J.map (fun j => (c j, a j)) = (J.map (fun j => (a j, c j))).map (Equiv.prodComm A C) := by
    rw [Bridge.map_comp_eq]; rfl
  have habc : J.map (fun j => (b j, c j, a j)) = (J.map (fun j => ((a j, b j), c j))).map e := by
    rw [Bridge.map_comp_eq]; rfl
  rw [hab, hac, habc, Bridge.shannonEntropy_map_equiv (Equiv.prodComm A B),
    Bridge.shannonEntropy_map_equiv (Equiv.prodComm A C), Bridge.shannonEntropy_map_equiv e]
  ring

/-- A uniform upper bound for the weighted objective also bounds the Marton sum rate. -/
theorem martonSumRate_le_of_weightedBound {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] (T : BroadcastChannel X Y Z) {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hUpper : ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)), martonWeightedFunc T α P ≤ C) :
    martonSumRate T ≤ C := by
  have hZero : ((0 : ℝ), (0 : ℝ)) ∈ martonInnerBound T :=
    (Known.Certificates.BroadcastChannel.mk_zero_mem_martonInnerBound_iff T 0).2
      ⟨le_rfl, Known.capacity_nonneg _⟩
  unfold martonSumRate
  have hNonempty : {s : ℝ | ∃ p ∈ martonInnerBound T, s = p.1 + p.2}.Nonempty := by
    exact ⟨(0 : ℝ) + 0, (0, 0), hZero, rfl⟩
  refine csSup_le hNonempty ?_
  rintro _ ⟨r, hr, rfl⟩
  unfold martonInnerBound at hr
  have hClosed : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ C} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  refine closure_minimal ?_ hClosed hr
  rintro q ⟨_, _, kW, kU, kV, P, _, _, hY, hZ⟩
  let J := bcMartonJoint T P
  have hYchain := marton_mi_chain_map J (fun j => j.1.1) (fun j => j.1.2.1) (fun j => j.2.1)
  have hZchain := marton_mi_chain_map J (fun j => j.1.1) (fun j => j.1.2.2.1) (fun j => j.2.2)
  change q.1 + q.2 ≤ mutualInfo (J.map (fun j => ((j.1.1, j.1.2.1), j.2.1))) +
    condMutualInfo (J.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) -
    condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) at hY
  change q.1 + q.2 ≤ condMutualInfo (J.map (fun j => (j.1.2.1, j.2.1, j.1.1))) +
    mutualInfo (J.map (fun j => ((j.1.1, j.1.2.2.1), j.2.2))) -
    condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1))) at hZ
  rw [hYchain] at hY
  rw [hZchain] at hZ
  have hComb : q.1 + q.2 ≤ martonWeightedFunc T α P := by
    unfold martonWeightedFunc
    dsimp only
    change q.1 + q.2 ≤ α * mutualInfo (J.map (fun j => (j.1.1, j.2.1))) +
      (1 - α) * mutualInfo (J.map (fun j => (j.1.1, j.2.2))) +
      condMutualInfo (J.map (fun j => (j.1.2.1, j.2.1, j.1.1))) +
      condMutualInfo (J.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) -
      condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1)))
    nlinarith only [mul_le_mul_of_nonneg_left hY hα0,
      mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hα1)]
  exact hComb.trans (hUpper kW kU kV P)

private noncomputable def martonOutputCond {X Y Z W U V A : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V] [Fintype A]
    (J : ProbDist ((W × U × V × X) × (Y × Z))) (f : ((U × V × X) × (Y × Z)) → A) : ℝ :=
  condEntropy (J.map (fun j => (f (j.1.2, j.2), j.1.1)))

private lemma marton_mi_map_eq_entropy_sub_cond {Ω W A : Type*}
    [Fintype Ω] [Fintype W] [Fintype A] (J : ProbDist Ω) (w : Ω → W) (a : Ω → A) :
    mutualInfo (J.map (fun j => (w j, a j))) =
      shannonEntropy (J.map a) - condEntropy (J.map (fun j => (a j, w j))) := by
  unfold mutualInfo condEntropy
  rw [probDist_map_pair_fst, probDist_map_pair_snd, probDist_map_pair_snd]
  have h : J.map (fun j => (a j, w j)) = (J.map (fun j => (w j, a j))).map (Equiv.prodComm W A) := by
    rw [Bridge.map_comp_eq]; rfl
  rw [h, Bridge.shannonEntropy_map_equiv (Equiv.prodComm W A)]
  ring

private lemma marton_cmi_map_eq_condEntropy {Ω W A B : Type*}
    [Fintype Ω] [Fintype W] [Fintype A] [Fintype B] (J : ProbDist Ω) (w : Ω → W) (a : Ω → A) (b : Ω → B) :
    condMutualInfo (J.map (fun j => (a j, b j, w j))) =
      condEntropy (J.map (fun j => (a j, w j))) + condEntropy (J.map (fun j => (b j, w j))) -
      condEntropy (J.map (fun j => ((a j, b j), w j))) := by
  unfold condMutualInfo condEntropy
  rw [probDist_map_pair_snd, probDist_map_pair_snd, probDist_map_pair_snd]
  simp only [Bridge.map_comp_eq, Function.comp_def]
  let e : ((A × B) × W) ≃ (A × B × W) := Equiv.prodAssoc A B W
  have h : J.map (fun j => (a j, b j, w j)) = (J.map (fun j => ((a j, b j), w j))).map e := by
    rw [Bridge.map_comp_eq]; rfl
  rw [h, Bridge.shannonEntropy_map_equiv e]
  ring

private lemma marton_dual_input_marginal {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) :
    (bcDualJoint T P).map Prod.fst = P := by
  classical
  refine probDist_eq_of_pmf_eq fun t => ?_
  unfold ProbDist.map bcDualJoint
  dsimp only
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp only [ite_true, ← Finset.mul_sum, T.sum_one, mul_one]
  · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [ht']
  · simp

private lemma marton_joint_input_marginal {X Y Z W U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (W × U × V × X)) :
    (bcMartonJoint T P).map Prod.fst = P := by
  classical
  refine probDist_eq_of_pmf_eq fun t => ?_
  unfold ProbDist.map bcMartonJoint
  dsimp only
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp only [ite_true, ← Finset.mul_sum, T.sum_one, mul_one]
  · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [ht']
  · simp

private lemma dualFuncG_zero_entropy {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (Q : ProbDist (U × V × X)) :
    let J := bcDualJoint T Q
    dualFuncG T α (fun _ => 0) Q = (1 - α) * shannonEntropy (J.map (fun j => j.2.1)) +
      α * shannonEntropy (J.map (fun j => j.2.2)) + shannonEntropy (J.map (fun j => (j.1.1, j.1.2.1))) -
      shannonEntropy (J.map (fun j => (j.1.1, j.2.1))) - shannonEntropy (J.map (fun j => (j.1.2.1, j.2.2))) := by
  intro J
  unfold dualFuncG mutualInfo
  dsimp only
  simp only [mul_zero, Finset.sum_const_zero, add_zero, probDist_map_pair_fst, probDist_map_pair_snd]
  have hInput : J.map Prod.fst = Q := marton_dual_input_marginal T Q
  have hU : Q.map (fun t => t.1) = J.map (fun j => j.1.1) := by
    rw [← hInput, Bridge.map_comp_eq]
    rfl
  have hV : Q.map (fun t => t.2.1) = J.map (fun j => j.1.2.1) := by
    rw [← hInput, Bridge.map_comp_eq]
    rfl
  have hUV : Q.map (fun t => (t.1, t.2.1)) = J.map (fun j => (j.1.1, j.1.2.1)) := by
    rw [← hInput, Bridge.map_comp_eq]
    rfl
  rw [hU, hV, hUV]
  ring

/-- The dual tilt adds the expectation of the input weight. -/
lemma dualFuncG_add_tilt {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (P : ProbDist (U × V × X)) :
    dualFuncG T α b P = dualFuncG T α (fun _ => 0) P + ∑ t, P.pmf t * b t.2.2 := by
  unfold dualFuncG
  simp

/-- Reindexing the auxiliaries preserves the objective with its original input tilt. -/
lemma dualFuncG_equiv {X Y Z U U' V V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype U'] [Fintype V] [Fintype V']
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ)
    (eU : U ≃ U') (eV : V ≃ V') (P : ProbDist (U × V × X)) :
    dualFuncG T α b (P.map (fun t => (eU t.1, eV t.2.1, t.2.2))) = dualFuncG T α b P := by
  let e := eU.prodCongr (eV.prodCongr (Equiv.refl X))
  have hTilt : ∑ t : U' × V' × X, (P.map e).pmf t * b t.2.2 = ∑ t : U × V × X, P.pmf t * b t.2.2 := by
    rw [Fintype.sum_equiv e.symm (fun t => (P.map e).pmf t * b t.2.2) (fun t => P.pmf t * b t.2.2)]
    intro t
    rw [marton_group_map_pmf]
    rfl
  change dualFuncG T α b (P.map e) = dualFuncG T α b P
  rw [dualFuncG_add_tilt T α b (P.map e), dualFuncG_add_tilt T α b P, hTilt]
  rw [dualFuncG_zero_channel_relabel T T α (Equiv.refl X) (Equiv.refl Y) (Equiv.refl Z)
    eU eV (fun _ _ _ => rfl) P]

/-- Each finite law lies below the dual supremum. -/
lemma dualFuncG_le_dualFuncB {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : BroadcastChannel X Y Z) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (b : X → ℝ)
    (P : ProbDist (U × V × X)) : dualFuncG T α b P ≤ dualFuncB T α b := by
  let u := Fintype.equivFin U
  let v := Fintype.equivFin V
  rw [← dualFuncG_equiv T α b u v P]
  exact le_csSup (dualFuncB_bddAbove T hα0 hα1 b) ⟨_, _, _, rfl⟩

private noncomputable def martonDualFibreAvg {X Y Z W U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (P : ProbDist (W × U × V × X)) : ℝ :=
  ∑ w, if hw : P.fst.pmf w = 0 then 0 else
    P.fst.pmf w * dualFuncG T α b (martonConditionOn P w hw)

private lemma martonDualFibreAvg_add_tilt {X Y Z W U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (P : ProbDist (W × U × V × X)) :
    martonDualFibreAvg T α b P = martonDualFibreAvg T α (fun _ => 0) P + ∑ t, P.pmf t * b t.2.2.2 := by
  classical
  unfold martonDualFibreAvg
  rw [Fintype.sum_prod_type (f := fun t : W × U × V × X => P.pmf t * b t.2.2.2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.fst.pmf w = 0
  · simp only [dite_eq_left hw, zero_add]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    have hLe : P.pmf (w, t) ≤ P.fst.pmf w := Finset.single_le_sum (fun t _ => P.nonneg (w, t)) (Finset.mem_univ t)
    rw [le_antisymm (hLe.trans_eq hw) (P.nonneg _), zero_mul]
  · simp only [dite_eq_right hw, dualFuncG_add_tilt T α b (martonConditionOn P w hw), mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change P.fst.pmf w * (P.pmf (w, t) / P.fst.pmf w * b t.2.2) = _
    field_simp [hw]

private lemma martonWeightedFunc_eq_zero_fibreAvg {X Y Z W U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (P : ProbDist (W × U × V × X)) :
    let J := bcMartonJoint T P
    martonWeightedFunc T α P =
      α * shannonEntropy (J.map (fun j => j.2.1)) + (1 - α) * shannonEntropy (J.map (fun j => j.2.2)) +
      martonDualFibreAvg T α (fun _ => 0) P := by
  classical
  intro J
  let HY := shannonEntropy (J.map (fun j => j.2.1))
  let HZ := shannonEntropy (J.map (fun j => j.2.2))
  let A := (U × V × X) × (Y × Z)
  let y : A → Y := fun j => j.2.1
  let z : A → Z := fun j => j.2.2
  let uv : A → U × V := fun j => (j.1.1, j.1.2.1)
  let uy : A → U × Y := fun j => (j.1.1, j.2.1)
  let vz : A → V × Z := fun j => (j.1.2.1, j.2.2)
  have hEntropy : martonWeightedFunc T α P =
      α * HY + (1 - α) * HZ + ((1 - α) * martonOutputCond J y + α * martonOutputCond J z + martonOutputCond J uv - martonOutputCond J uy - martonOutputCond J vz) := by
    unfold martonWeightedFunc
    dsimp only [HY, HZ, martonOutputCond, y, z, uv, uy, vz]
    have hP : P.map (fun t => (t.2.1, t.2.2.1, t.1)) = J.map (fun j => (j.1.2.1, j.1.2.2.1, j.1.1)) := by
      rw [← marton_joint_input_marginal T P, Bridge.map_comp_eq]
      rfl
    rw [hP]
    rw [marton_mi_map_eq_entropy_sub_cond J (fun j => j.1.1) (fun j => j.2.1),
      marton_mi_map_eq_entropy_sub_cond J (fun j => j.1.1) (fun j => j.2.2),
      marton_cmi_map_eq_condEntropy J (fun j => j.1.1) (fun j => j.1.2.1) (fun j => j.2.1),
      marton_cmi_map_eq_condEntropy J (fun j => j.1.1) (fun j => j.1.2.2.1) (fun j => j.2.2),
      marton_cmi_map_eq_condEntropy J (fun j => j.1.1) (fun j => j.1.2.1) (fun j => j.1.2.2.1)]
    ring
  have hCE : (1 - α) * martonOutputCond J y + α * martonOutputCond J z + martonOutputCond J uv - martonOutputCond J uy - martonOutputCond J vz = martonDualFibreAvg T α (fun _ => 0) P := by
    unfold martonOutputCond martonDualFibreAvg
    rw [marton_image_condEntropy_fibres T P y, marton_image_condEntropy_fibres T P z,
      marton_image_condEntropy_fibres T P uv, marton_image_condEntropy_fibres T P uy,
      marton_image_condEntropy_fibres T P vz]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hBlind : P.fst.pmf w = 0
    · simp [hBlind]
    · simp only [dite_eq_right hBlind, dualFuncG_zero_entropy, y, z, uv, uy, vz]
      ring
  rw [hEntropy, hCE]

/-- The weighted Marton objective is bounded by the tilted dual value and the output entropies. -/
theorem martonWeightedFunc_le_dualFuncB {X Y Z W U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : BroadcastChannel X Y Z) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (b : X → ℝ)
    (P : ProbDist (W × U × V × X)) :
    let J := bcMartonJoint T P
    martonWeightedFunc T α P ≤
      α * shannonEntropy (J.map (fun j => j.2.1)) + (1 - α) * shannonEntropy (J.map (fun j => j.2.2)) -
      (∑ t : W × U × V × X, P.pmf t * b t.2.2.2) + dualFuncB T α b := by
  classical
  intro J
  let B := dualFuncB T α b
  let g (w : W) := if hw : P.fst.pmf w = 0 then 0 else
    P.fst.pmf w * dualFuncG T α b (martonConditionOn P w hw)
  have hBdd (w : W) : g w ≤ P.fst.pmf w * B := by
    by_cases hBlind : P.fst.pmf w = 0
    · simp [g, hBlind]
    · simp only [g, dite_eq_right hBlind]
      exact mul_le_mul_of_nonneg_left (dualFuncG_le_dualFuncB T hα0 hα1 b _) (P.fst.nonneg w)
  have hSum : martonDualFibreAvg T α b P ≤ B := by
    change ∑ w, g w ≤ B
    calc
      _ ≤ ∑ w, P.fst.pmf w * B := Finset.sum_le_sum fun w _ => hBdd w
      _ = B := by rw [← Finset.sum_mul, P.fst.sum_one, one_mul]
  rw [martonDualFibreAvg_add_tilt] at hSum
  rw [martonWeightedFunc_eq_zero_fibreAvg]
  linarith only [hSum]

/-- The zero-tilt dual upper bound used in the printed n-letter criterion. -/
theorem martonWeightedFunc_zero_le_dualFuncB {X Y Z W U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : BroadcastChannel X Y Z) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (P : ProbDist (W × U × V × X)) :
    let J := bcMartonJoint T P
    martonWeightedFunc T α P ≤
      α * shannonEntropy (J.map (fun j => j.2.1)) + (1 - α) * shannonEntropy (J.map (fun j => j.2.2)) +
      dualFuncB T α (fun _ => 0) := by
  simpa only [mul_zero, Finset.sum_const_zero, sub_zero] using
    martonWeightedFunc_le_dualFuncB T hα0 hα1 (fun _ => 0) P

/-- The printed normalized BSSC n-letter Marton upper bound. -/
theorem nletter_onepoint_dual_criterion {n : ℕ} (hn : 1 ≤ n) :
    martonSumRate (bcPower binarySkewSymmetricBC n) / n ≤ binaryEntropy (1 / 4) +
      dualFuncB (bcPower binarySkewSymmetricBC n) (1 / 2) (fun _ => 0) / n := by
  let T := bcPower binarySkewSymmetricBC n
  let B := dualFuncB T (1 / 2) (fun _ => 0)
  have hRate : martonSumRate T ≤ (n : ℝ) * binaryEntropy (1 / 4) + B := by
    apply martonSumRate_le_of_weightedBound T (α := 1 / 2) (by norm_num) (by norm_num)
    intro kW kU kV P
    have hDual := martonWeightedFunc_zero_le_dualFuncB T (α := 1 / 2) (by norm_num) (by norm_num) P
    have hEntropy := bcPower_bssc_avg_output_entropy_le n P
    dsimp only at hDual hEntropy
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hDual
    exact hDual.trans (add_le_add hEntropy le_rfl)
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hnPos]
  have hEq : (binaryEntropy (1 / 4) + B / n) * n = n * binaryEntropy (1 / 4) + B := by
    rw [add_mul, div_mul_cancel₀ _ hnPos.ne', mul_comm (binaryEntropy (1 / 4))]
  change martonSumRate T ≤ (binaryEntropy (1 / 4) + B / n) * n
  rwa [hEq]


private def martonTripleProductEquiv (A B C D E F : Type*) :
    (A × B × C) × (D × E × F) ≃ (A × D) × (B × E) × (C × F) :=
  (Equiv.prodProdProdComm A (B × C) D (E × F)).trans
    ((Equiv.refl (A × D)).prodCongr (Equiv.prodProdProdComm B C E F))

private lemma marton_condMutualInfo_prod {A B C D E F : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (P : ProbDist (A × B × C)) (Q : ProbDist (D × E × F)) :
    condMutualInfo ((P.prod Q).map (martonTripleProductEquiv A B C D E F)) =
      condMutualInfo P + condMutualInfo Q := by
  let e := martonTripleProductEquiv A B C D E F
  let R := (P.prod Q).map e
  let ac₁ : A × B × C → A × C := fun j => (j.1, j.2.2)
  let ac₂ : D × E × F → D × F := fun j => (j.1, j.2.2)
  let bc₁ : A × B × C → B × C := fun j => (j.2.1, j.2.2)
  let bc₂ : D × E × F → E × F := fun j => (j.2.1, j.2.2)
  let c₁ : A × B × C → C := fun j => j.2.2
  let c₂ : D × E × F → F := fun j => j.2.2
  have hAC : R.map (fun j => (j.1, j.2.2)) = ((P.map ac₁).prod (Q.map ac₂)).map (Equiv.prodProdProdComm A C D F) := by
    change ((P.prod Q).map e).map _ = _
    rw [← probDist_prod_map P Q ac₁ ac₂, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hBC : R.map (fun j => (j.2.1, j.2.2)) = ((P.map bc₁).prod (Q.map bc₂)).map (Equiv.prodProdProdComm B C E F) := by
    change ((P.prod Q).map e).map _ = _
    rw [← probDist_prod_map P Q bc₁ bc₂, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hC : R.map (fun j => j.2.2) = (P.map c₁).prod (Q.map c₂) := by
    change ((P.prod Q).map e).map _ = _
    rw [← probDist_prod_map P Q c₁ c₂, Bridge.map_comp_eq]
    rfl
  change condMutualInfo R = _
  unfold condMutualInfo
  rw [hAC, hBC, hC]
  change _ - shannonEntropy ((P.prod Q).map e) - _ = _
  rw [Bridge.shannonEntropy_map_equiv (Equiv.prodProdProdComm A C D F),
    Bridge.shannonEntropy_map_equiv (Equiv.prodProdProdComm B C E F), Bridge.shannonEntropy_map_equiv e]
  simp only [Bridge.shannonEntropy_prod, ac₁, ac₂, bc₁, bc₂, c₁, c₂]
  ring

private def martonProductInputEquiv (W U V X W' U' V' X' : Type*) :
    ((W × U × V × X) × (W' × U' × V' × X')) ≃
      ((W × W') × (U × U') × (V × V') × (X × X')) :=
  (Equiv.prodProdProdComm W (U × V × X) W' (U' × V' × X')).trans
    ((Equiv.refl (W × W')).prodCongr (martonTripleProductEquiv U V X U' V' X'))

private def martonProductJointEquiv (W U V X Y Z W' U' V' X' Y' Z' : Type*) :
    (((W × U × V × X) × (Y × Z)) × ((W' × U' × V' × X') × (Y' × Z'))) ≃
      (((W × W') × (U × U') × (V × V') × (X × X')) × ((Y × Y') × (Z × Z'))) :=
  (Equiv.prodProdProdComm (W × U × V × X) (Y × Z) (W' × U' × V' × X') (Y' × Z')).trans
    ((martonProductInputEquiv W U V X W' U' V' X').prodCongr (Equiv.prodProdProdComm Y Z Y' Z'))

/-- A pair of independent Marton schemes has the sum of the two weighted objectives. -/
theorem martonWeightedFunc_bcProd {W U V X Y Z W' U' V' X' Y' Z' : Type*}
    [Fintype W] [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype W'] [Fintype U'] [Fintype V'] [Fintype X'] [Fintype Y'] [Fintype Z']
    (T : BroadcastChannel X Y Z) (T' : BroadcastChannel X' Y' Z') (α : ℝ)
    (P : ProbDist (W × U × V × X)) (Q : ProbDist (W' × U' × V' × X')) :
    let R := (P.prod Q).map (martonProductInputEquiv W U V X W' U' V' X')
    martonWeightedFunc (bcProd T T') α R = martonWeightedFunc T α P + martonWeightedFunc T' α Q := by
  intro R
  let e := martonProductJointEquiv W U V X Y Z W' U' V' X' Y' Z'
  let J := bcMartonJoint T P
  let J' := bcMartonJoint T' Q
  have hJoint : bcMartonJoint (bcProd T T') R = (J.prod J').map e := by
    refine probDist_eq_of_pmf_eq ?_
    rintro ⟨⟨⟨w1, w2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩, ⟨x1, x2⟩⟩, ⟨⟨y1, y2⟩, ⟨z1, z2⟩⟩⟩
    simp only [R, bcMartonJoint, J, J', marton_group_map_pmf, ProbDist.prod, bcProd]
    change (P.pmf (w1, u1, v1, x1) * Q.pmf (w2, u2, v2, x2)) *
        (T.trans x1 (y1, z1) * T'.trans x2 (y2, z2)) =
      (P.pmf (w1, u1, v1, x1) * T.trans x1 (y1, z1)) * (Q.pmf (w2, u2, v2, x2) * T'.trans x2 (y2, z2))
    ring
  have hWY : mutualInfo (((J.prod J').map e).map (fun j => (j.1.1, j.2.1))) =
      mutualInfo (J.map (fun j => (j.1.1, j.2.1))) + mutualInfo (J'.map (fun j => (j.1.1, j.2.1))) := by
    rw [← mutualInfo_prod_indep, ← probDist_prod_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hWZ : mutualInfo (((J.prod J').map e).map (fun j => (j.1.1, j.2.2))) =
      mutualInfo (J.map (fun j => (j.1.1, j.2.2))) + mutualInfo (J'.map (fun j => (j.1.1, j.2.2))) := by
    rw [← mutualInfo_prod_indep, ← probDist_prod_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hUYW : condMutualInfo (((J.prod J').map e).map (fun j => (j.1.2.1, j.2.1, j.1.1))) =
      condMutualInfo (J.map (fun j => (j.1.2.1, j.2.1, j.1.1))) +
        condMutualInfo (J'.map (fun j => (j.1.2.1, j.2.1, j.1.1))) := by
    rw [← marton_condMutualInfo_prod, ← probDist_prod_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hVZW : condMutualInfo (((J.prod J').map e).map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) =
      condMutualInfo (J.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) +
        condMutualInfo (J'.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) := by
    rw [← marton_condMutualInfo_prod, ← probDist_prod_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hUVW : condMutualInfo (R.map (fun j => (j.2.1, j.2.2.1, j.1))) =
      condMutualInfo (P.map (fun j => (j.2.1, j.2.2.1, j.1))) +
        condMutualInfo (Q.map (fun j => (j.2.1, j.2.2.1, j.1))) := by
    change ((condMutualInfo (((P.prod Q).map (martonProductInputEquiv W U V X W' U' V' X')).map _))) = _
    rw [← marton_condMutualInfo_prod, ← probDist_prod_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  unfold martonWeightedFunc
  dsimp only
  rw [hJoint, hWY, hWZ, hUYW, hVZW, hUVW]
  change _ = α * mutualInfo (J.map (fun j => (j.1.1, j.2.1))) +
      (1 - α) * mutualInfo (J.map (fun j => (j.1.1, j.2.2))) +
      condMutualInfo (J.map (fun j => (j.1.2.1, j.2.1, j.1.1))) +
      condMutualInfo (J.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) -
      condMutualInfo (P.map (fun j => (j.2.1, j.2.2.1, j.1))) +
    (α * mutualInfo (J'.map (fun j => (j.1.1, j.2.1))) +
      (1 - α) * mutualInfo (J'.map (fun j => (j.1.1, j.2.2))) +
      condMutualInfo (J'.map (fun j => (j.1.2.1, j.2.1, j.1.1))) +
      condMutualInfo (J'.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) -
      condMutualInfo (Q.map (fun j => (j.2.1, j.2.2.1, j.1))))
  ring

/-- Bijections of the channel and auxiliary alphabets preserve the weighted Marton objective. -/
theorem martonWeightedFunc_channel_relabel {X Y Z W U V X' Y' Z' W' U' V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype W'] [Fintype U'] [Fintype V']
    (T : BroadcastChannel X Y Z) (T' : BroadcastChannel X' Y' Z') (α : ℝ)
    (x : X ≃ X') (y : Y ≃ Y') (z : Z ≃ Z') (w : W ≃ W') (u : U ≃ U') (v : V ≃ V')
    (hT : ∀ a b c, T'.trans (x a) (y b, z c) = T.trans a (b, c))
    (P : ProbDist (W × U × V × X)) :
    martonWeightedFunc T' α (P.map (w.prodCongr (u.prodCongr (v.prodCongr x)))) = martonWeightedFunc T α P := by
  let eP := w.prodCongr (u.prodCongr (v.prodCongr x))
  let eJ := eP.prodCongr (y.prodCongr z)
  let J := bcMartonJoint T P
  let J' := bcMartonJoint T' (P.map eP)
  have hJ : J' = J.map eJ := by
    refine probDist_eq_of_pmf_eq fun j => ?_
    rw [marton_group_map_pmf]
    change (P.map eP).pmf j.1 * T'.trans j.1.2.2.2 j.2 = J.pmf (eJ.symm j)
    rw [marton_group_map_pmf]
    rcases j with ⟨⟨_, _, _, a⟩, b, c⟩
    have h := hT (x.symm a) (y.symm b) (z.symm c)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    rfl
  have hWY : J'.map (fun j => (j.1.1, j.2.1)) = (J.map (fun j => (j.1.1, j.2.1))).map (w.prodCongr y) := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have hWZ : J'.map (fun j => (j.1.1, j.2.2)) = (J.map (fun j => (j.1.1, j.2.2))).map (w.prodCongr z) := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have hUY : J'.map (fun j => (j.1.2.1, j.2.1, j.1.1)) =
      (J.map (fun j => (j.1.2.1, j.2.1, j.1.1))).map (u.prodCongr (y.prodCongr w)) := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have hVZ : J'.map (fun j => (j.1.2.2.1, j.2.2, j.1.1)) =
      (J.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))).map (v.prodCongr (z.prodCongr w)) := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  have hUV : (P.map eP).map (fun p => (p.2.1, p.2.2.1, p.1)) =
      (P.map (fun p => (p.2.1, p.2.2.1, p.1))).map (u.prodCongr (v.prodCongr w)) := by
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]; rfl
  change martonWeightedFunc T' α (P.map eP) = martonWeightedFunc T α P
  unfold martonWeightedFunc
  dsimp only
  change α * mutualInfo (J'.map (fun j => (j.1.1, j.2.1))) +
    (1 - α) * mutualInfo (J'.map (fun j => (j.1.1, j.2.2))) +
    condMutualInfo (J'.map (fun j => (j.1.2.1, j.2.1, j.1.1))) +
    condMutualInfo (J'.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))) -
    condMutualInfo ((P.map eP).map (fun p => (p.2.1, p.2.2.1, p.1))) = _
  rw [hWY, hWZ, hUY, hVZ, hUV]
  change α * mutualInfo ((J.map (fun j => (j.1.1, j.2.1))).map (fun t => (w t.1, y t.2))) +
      (1 - α) * mutualInfo ((J.map (fun j => (j.1.1, j.2.2))).map (fun t => (w t.1, z t.2))) +
      condMutualInfo ((J.map (fun j => (j.1.2.1, j.2.1, j.1.1))).map
        (fun t => (u t.1, y t.2.1, w t.2.2))) +
      condMutualInfo ((J.map (fun j => (j.1.2.2.1, j.2.2, j.1.1))).map
        (fun t => (v t.1, z t.2.1, w t.2.2))) -
      condMutualInfo ((P.map (fun p => (p.2.1, p.2.2.1, p.1))).map
        (fun t => (u t.1, v t.2.1, w t.2.2))) = _
  rw [mutualInfo_map_equiv, mutualInfo_map_equiv,
    condMutualInfo_map_equiv, condMutualInfo_map_equiv, condMutualInfo_map_equiv]

open scoped Pointwise

private abbrev martonPhiSchemeValues {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) : Set ℝ :=
  {value | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
    value = martonWeightedFunc T α P}

private lemma martonPhiSchemeValues_nonempty {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] (T : BroadcastChannel X Y Z) (α : ℝ) : (martonPhiSchemeValues T α).Nonempty := by
  let P : ProbDist (Fin 1 × Fin 1 × Fin 1 × X) := ProbDist.uniform
  exact ⟨_, 1, 1, 1, P, rfl⟩

private lemma martonPhiSchemeValues_bddAbove {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (T : BroadcastChannel X Y Z)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : BddAbove (martonPhiSchemeValues T α) := by
  refine ⟨α * log2 (Fintype.card Y) + (1 - α) * log2 (Fintype.card Z) + dualFuncB T α (fun _ => 0), ?_⟩
  rintro _ ⟨kW, kU, kV, P, rfl⟩
  have h := martonWeightedFunc_zero_le_dualFuncB T hα0 hα1 P
  dsimp only at h
  let J := bcMartonJoint T P
  have hY : shannonEntropy (J.map (fun j => j.2.1)) ≤ log2 (Fintype.card Y) :=
    Bridge.shannonEntropy_le_log2_card _
  have hZ : shannonEntropy (J.map (fun j => j.2.2)) ≤ log2 (Fintype.card Z) :=
    Bridge.shannonEntropy_le_log2_card _
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hY hα0)
    (mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hα1))) le_rfl)

/-- The finite-law objectives defining the weighted Marton supremum are bounded above. -/
lemma martonPhi_bddAbove {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (T : BroadcastChannel X Y Z)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    BddAbove {v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      v = martonWeightedFunc T α P} :=
  martonPhiSchemeValues_bddAbove T hα0 hα1

/-- The Marton sum rate lies below the weighted objective supremum for every weight. -/
theorem martonSumRate_le_martonPhi {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (T : BroadcastChannel X Y Z)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : martonSumRate T ≤ martonPhi T α := by
  apply martonSumRate_le_of_weightedBound T hα0 hα1
  intro kW kU kV P
  exact le_csSup (martonPhi_bddAbove T hα0 hα1) ⟨kW, kU, kV, P, rfl⟩

/-- Independent schemes give superadditivity for a product channel with relabeled alphabets. -/
theorem martonPhi_superadd_of_productEquiv {X Y Z X' Y' Z' X₂ Y₂ Z₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']
    [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty X'] [Nonempty Y'] [Nonempty Z']
    [Nonempty X₂] [Nonempty Y₂] [Nonempty Z₂]
    (T : BroadcastChannel X Y Z) (T' : BroadcastChannel X' Y' Z') (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (x : X × X' ≃ X₂) (y : Y × Y' ≃ Y₂) (z : Z × Z' ≃ Z₂)
    (hT : ∀ a b c, T₂.trans (x a) (y b, z c) = (bcProd T T').trans a (b, c))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    martonPhi T α + martonPhi T' α ≤ martonPhi T₂ α := by
  let S := martonPhiSchemeValues T α
  let S' := martonPhiSchemeValues T' α
  let S₂ := martonPhiSchemeValues T₂ α
  have hS := martonPhiSchemeValues_nonempty T α
  have hS' := martonPhiSchemeValues_nonempty T' α
  have hB := martonPhiSchemeValues_bddAbove T hα0 hα1
  have hB' := martonPhiSchemeValues_bddAbove T' hα0 hα1
  change sSup S + sSup S' ≤ sSup S₂
  rw [← csSup_add hS hB hS' hB']
  have hNonempty : (S + S').Nonempty := by
    obtain ⟨a, ha⟩ := hS
    obtain ⟨b, hb⟩ := hS'
    exact ⟨a + b, a, ha, b, hb, rfl⟩
  apply csSup_le_csSup (martonPhiSchemeValues_bddAbove T₂ hα0 hα1) hNonempty
  rintro _ ⟨_, ⟨nW, nU, nV, P, rfl⟩, _, ⟨mW, mU, mV, Q, rfl⟩, rfl⟩
  let R := (P.prod Q).map (martonProductInputEquiv (Fin nW) (Fin nU) (Fin nV) X (Fin mW) (Fin mU) (Fin mV) X')
  let w := Fintype.equivFin (Fin nW × Fin mW)
  let u := Fintype.equivFin (Fin nU × Fin mU)
  let v := Fintype.equivFin (Fin nV × Fin mV)
  refine ⟨_, _, _, R.map (w.prodCongr (u.prodCongr (v.prodCongr x))), ?_⟩
  rw [martonWeightedFunc_channel_relabel (bcProd T T') T₂ α x y z w u v hT R]
  exact (martonWeightedFunc_bcProd T T' α P Q).symm

/-- Independent schemes give superadditivity for the weighted Marton functional. -/
theorem martonPhi_bcProd_superadd {X Y Z X' Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']
    [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty X'] [Nonempty Y'] [Nonempty Z']
    (T : BroadcastChannel X Y Z) (T' : BroadcastChannel X' Y' Z')
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    martonPhi T α + martonPhi T' α ≤ martonPhi (bcProd T T') α :=
  martonPhi_superadd_of_productEquiv T T' (bcProd T T')
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ _ _ => rfl) hα0 hα1

/-- The two-use BSSC is the independent product on length-two words. -/
theorem bssc_twoUse_martonPhi_superadd {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    martonPhi binarySkewSymmetricBC α + martonPhi binarySkewSymmetricBC α ≤
      martonPhi (bcPower binarySkewSymmetricBC 2) α := by
  let T := binarySkewSymmetricBC
  let x := (finTwoArrowEquiv Bool).symm
  apply martonPhi_superadd_of_productEquiv T T (bcPower T 2) x x x _ hα0 hα1
  intro a b c
  simp [x, bcPower, bcProd, Fin.prod_univ_two, finTwoArrowEquiv_symm_apply]

/-- The two-use Marton sum rate is at least twice the one-use sum rate. -/
theorem bssc_marton_twoUse_lower (hMinimax : MinimaxIdentity (bcPower binarySkewSymmetricBC 2)) :
    martonSumRate binarySkewSymmetricBC ≤ martonSumRate (bcPower binarySkewSymmetricBC 2) / 2 := by
  obtain ⟨α, hα, hAttained⟩ := hMinimax.attained
  have hSingle := martonSumRate_le_martonPhi binarySkewSymmetricBC hα.1 hα.2
  have hProduct := bssc_twoUse_martonPhi_superadd hα.1 hα.2
  linarith only [hSingle, hProduct, hAttained]

/-- Equality in the two-use one-point dual criterion forces equality of normalized sum rates. -/
theorem bssc_marton_twoUse_eq_of_dual (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hMinimax : MinimaxIdentity (bcPower binarySkewSymmetricBC 2))
    (hDual : dualFuncB (bcPower binarySkewSymmetricBC 2) (1 / 2) (fun _ => 0) =
      2 * dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0)) :
    martonSumRate (bcPower binarySkewSymmetricBC 2) / 2 = martonSumRate binarySkewSymmetricBC := by
  apply le_antisymm _ (bssc_marton_twoUse_lower hMinimax)
  have hUpper := nletter_onepoint_dual_criterion (n := 2) (by omega)
  have hSingle := (bssc_dualFuncB_value_and_unique hGJNW).2.2.2
  norm_num at hUpper
  rw [hDual] at hUpper
  linarith only [hUpper, hSingle]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonWeightedFunc_le_dualFuncB,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonWeightedFunc_zero_le_dualFuncB,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.nletter_onepoint_dual_criterion,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonPhi_bcProd_superadd,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_twoUse_martonPhi_superadd,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_twoUse_eq_of_dual] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
