import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowObjective

/-! # Concavity and uniform-prior attainment in the finite skew-mirror case -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- With the channel fixed, mutual information is concave in its input probability law. -/
theorem flow_dmc_mutualInfo_mix {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (p q : ProbDist X) :
    a * W.mutualInfo p + (1 - a) * W.mutualInfo q ≤
      W.mutualInfo (ProbDist.mix a ha₀ ha₁ p q) := by
  let r := ProbDist.mix a ha₀ ha₁ p q
  have hmix : (W.joint r).snd =
      ProbDist.mix a ha₀ ha₁ (W.joint p).snd (W.joint q).snd := by
    refine probDist_eq_of_pmf_eq fun y => ?_
    simp only [Known.joint_snd_pmf, ProbDist.mix, r]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hEntropy :
      a * shannonEntropy (W.joint p).snd + (1 - a) * shannonEntropy (W.joint q).snd ≤
        shannonEntropy (W.joint r).snd := by
    rw [hmix]
    exact Bridge.shannonEntropy_concave a ha₀ ha₁ (W.joint p).snd (W.joint q).snd
  have hRows :
      (∑ x, r.pmf x * ∑ y, negPLogP (W.trans x y)) =
      a * (∑ x, p.pmf x * ∑ y, negPLogP (W.trans x y)) +
      (1 - a) * (∑ x, q.pmf x * ∑ y, negPLogP (W.trans x y)) := by
    simp only [r, ProbDist.mix]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Known.mutualInfo_eq_entropy_output_sub, Known.mutualInfo_eq_entropy_output_sub,
    Known.mutualInfo_eq_entropy_output_sub]
  change _ ≤ shannonEntropy (W.joint r).snd - _
  rw [hRows]
  linarith only [hEntropy]

private lemma bounded_dmc_mi {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : BddAbove (Set.range W.mutualInfo) ∧ BddBelow (Set.range W.mutualInfo) := by
  constructor
  · refine ⟨log2 (Fintype.card X), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact Known.dmc_mutualInfo_le_log_card_input W p
  · refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact mutualInfo_nonneg (W.joint p)

/-- The actual finite receiver mutual informations satisfy the hypotheses of the
four-node envelope concavity theorem. -/
theorem dmc_funcFGKlam_mix_le {k : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]
    (Ych : DMC (BoolVec k) Y) (Zch : DMC (BoolVec k) Z)
    {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1) (νG νK : BlackwellMeasure k)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (p q : ProbDist (BoolVec k)) :
    let F := funcFGKlam Ych.mutualInfo Zch.mutualInfo lam νG νK
    a * F p + (1 - a) * F q ≤ F (ProbDist.mix a ha₀ ha₁ p q) :=
  funcFGKlam_mix_le _ _ (bounded_dmc_mi Ych).1 (bounded_dmc_mi Ych).2
    (bounded_dmc_mi Zch).1 (bounded_dmc_mi Zch).2 h₀ h₁ νG νK ha₀ ha₁ p q
    (flow_dmc_mutualInfo_mix Ych ha₀ ha₁ p q) (flow_dmc_mutualInfo_mix Zch ha₀ ha₁ p q)

private lemma flow_dmc_mutualInfo_half {X : Type*} [Fintype X]
    (C : DMC (BoolVec 1) X) (p q : ProbDist (BoolVec 1)) :
    (1 / 2 : ℝ) * C.mutualInfo p + (1 / 2 : ℝ) * C.mutualInfo q ≤
      C.mutualInfo (ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p q) := by
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    flow_dmc_mutualInfo_mix C (a := 1 / 2) (by norm_num) (by norm_num) p q

set_option maxHeartbeats 900000 in
/-- In the finite skew-mirror setting the actual four-node objective attains its maximum
at the uniform binary input. The skew and mirror equalities are the induced mutual-information
identities under complementing the input. -/
theorem dmc_funcFGKlam_uniform_isGreatest {Y Z : Type*} [Fintype Y] [Fintype Z]
    (Ych : DMC (BoolVec 1) Y) (Zch : DMC (BoolVec 1) Z)
    (hSkew : ∀ p, Zch.mutualInfo p = Ych.mutualInfo (p.map (fun x i => !(x i))))
    {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1) (νG νK : BlackwellMeasure 1)
    (hMirror : ∀ p, blackwellMI νK p = blackwellMI νG (p.map (fun x i => !(x i)))) :
    let F := funcFGKlam Ych.mutualInfo Zch.mutualInfo lam νG νK
    IsGreatest (Set.range F) (F ProbDist.uniform) := by
  exact funcFGKlam_uniform_isGreatest_of_skew_mirror _ _
    (bounded_dmc_mi Ych).1 (bounded_dmc_mi Ych).2 (bounded_dmc_mi Zch).1 (bounded_dmc_mi Zch).2
    (flow_dmc_mutualInfo_half Ych) (flow_dmc_mutualInfo_half Zch) hSkew h₀ h₁ νG νK hMirror

private lemma flow_mi_output_equiv {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (C : DMC X Y) (D : DMC X Z) (e : Y ≃ Z)
    (he : ∀ x y, D.trans x (e y) = C.trans x y) (p : ProbDist X) :
    D.mutualInfo p = C.mutualInfo p := by
  classical
  have hJoint : (C.joint p).map (fun xy => (xy.1, e xy.2)) = D.joint p := by
    refine probDist_eq_of_pmf_eq fun ⟨x, z⟩ => ?_
    unfold ProbDist.map
    dsimp only
    rw [Finset.sum_eq_single (x, e.symm z)]
    · have h : (x, e (e.symm z)) = (x, z) := congrArg (Prod.mk x) (e.apply_symm_apply z)
      rw [ite_eq_left h]
      change p.pmf x * C.trans x (e.symm z) = p.pmf x * D.trans x z
      rw [← he, e.apply_symm_apply]
    · rintro ⟨x', y'⟩ _ hne
      apply ite_eq_right
      intro h
      apply hne
      obtain ⟨hX, hZ⟩ := Prod.mk.inj h
      exact Prod.ext hX (e.injective (hZ.trans (e.apply_symm_apply z).symm))
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have h := mutualInfo_map_equiv (C.joint p) (Equiv.refl X) e
  change mutualInfo ((C.joint p).map (fun xy => (xy.1, e xy.2))) = C.mutualInfo p at h
  rwa [hJoint] at h

private noncomputable def flow_finOutput {X Y : Type*} [Fintype X] [Fintype Y]
    (C : DMC X Y) : DMC X (Fin (Fintype.card Y)) where
  trans x j := C.trans x ((Fintype.equivFin Y).symm j)
  nonneg x j := C.nonneg x _
  sum_one x := by
    rw [Fintype.sum_equiv (Fintype.equivFin Y).symm _ (C.trans x) (fun _ => rfl)]
    exact C.sum_one x

private lemma flow_finOutput_mi {X Y : Type*} [Fintype X] [Fintype Y]
    (C : DMC X Y) (p : ProbDist X) : (flow_finOutput C).mutualInfo p = C.mutualInfo p :=
  flow_mi_output_equiv C (flow_finOutput C) (Fintype.equivFin Y)
    (fun x y => congrArg (C.trans x) ((Fintype.equivFin Y).symm_apply_apply y)) p

/-- With exact skew-symmetric receiver transition laws and exact mirror auxiliary
transition laws, the finite objective is concave, symmetric, and maximized at the uniform prior. -/
theorem finiteFGKLam_skew_mirror_uniform
    {Y Z A B : Type*} [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
    (W : BroadcastChannel (BoolVec 1) Y Z) (e : Y ≃ Z)
    (hSkew : ∀ x y z, W.trans (fun i => !(x i)) (y, z) = W.trans x (e.symm z, e y))
    (G : DMC (BoolVec 1) A) (K : DMC (BoolVec 1) B) (eAux : A ≃ B)
    (hMirror : ∀ x a, K.trans x (eAux a) = G.trans (fun i => !(x i)) a)
    {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam ≤ 1) :
    let F := finiteFGKLam (Known.Operational.marginalFst W).mutualInfo
      (Known.Operational.marginalSnd W).mutualInfo G.mutualInfo K.mutualInfo lam
    IsGreatest (Set.range F) (F ProbDist.uniform) ∧
      (∀ p : ProbDist (BoolVec 1), F (p.map (fun x i => !(x i))) = F p) ∧
      (∀ (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (p q : ProbDist (BoolVec 1)),
        a * F p + (1 - a) * F q ≤ F (ProbDist.mix a ha₀ ha₁ p q)) := by
  intro F
  let Ych := Known.Operational.marginalFst W
  let Zch := Known.Operational.marginalSnd W
  let flip := fun (x : BoolVec 1) i => !(x i)
  have hOutput (x : BoolVec 1) (y : Y) : Zch.trans x (e y) = Ych.trans (flip x) y := by
    change (∑ y' : Y, W.trans x (y', e y)) = ∑ z : Z, W.trans (flip x) (y, z)
    rw [Fintype.sum_equiv e _ (fun z : Z => W.trans x (e.symm z, e y)) (fun y' => by simp)]
    exact Finset.sum_congr rfl fun z _ => (hSkew x y z).symm
  have hYZ (p : ProbDist (BoolVec 1)) : Zch.mutualInfo p = Ych.mutualInfo (p.map flip) :=
    (flow_mi_output_equiv (dmcPrecomp Ych flip) Zch e hOutput p).trans
      (dmcPrecomp_mutualInfo_eq Ych p flip)
  have hGK (p : ProbDist (BoolVec 1)) : K.mutualInfo p = G.mutualInfo (p.map flip) :=
    (flow_mi_output_equiv (dmcPrecomp G flip) K eAux hMirror p).trans
      (dmcPrecomp_mutualInfo_eq G p flip)
  let νG := dmcToBlackwellMeasure (flow_finOutput G)
  let νK := dmcToBlackwellMeasure (flow_finOutput K)
  have hG : blackwellMI νG = G.mutualInfo := funext fun p =>
    (blackwellMI_dmcToBlackwellMeasure (flow_finOutput G) p).trans (flow_finOutput_mi G p)
  have hK : blackwellMI νK = K.mutualInfo := funext fun p =>
    (blackwellMI_dmcToBlackwellMeasure (flow_finOutput K) p).trans (flow_finOutput_mi K p)
  have hBK (p : ProbDist (BoolVec 1)) : blackwellMI νK p = blackwellMI νG (p.map flip) := by
    rw [hK, hG, hGK]
  have hF : funcFGKlam Ych.mutualInfo Zch.mutualInfo lam νG νK = F := by
    change finiteFGKLam Ych.mutualInfo Zch.mutualInfo (blackwellMI νG) (blackwellMI νK) lam = F
    rw [hG, hK] <;> rfl
  rw [← hF]
  exact ⟨dmc_funcFGKlam_uniform_isGreatest Ych Zch hYZ h₀ h₁ νG νK hBK,
    funcFGKlam_skew_symm Ych.mutualInfo Zch.mutualInfo hYZ lam νG νK hBK,
    fun _ ha₀ ha₁ p q => dmc_funcFGKlam_mix_le Ych Zch h₀ h₁ νG νK ha₀ ha₁ p q⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flow_dmc_mutualInfo_mix,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dmc_funcFGKlam_mix_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dmc_funcFGKlam_uniform_isGreatest,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.finiteFGKLam_skew_mirror_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
