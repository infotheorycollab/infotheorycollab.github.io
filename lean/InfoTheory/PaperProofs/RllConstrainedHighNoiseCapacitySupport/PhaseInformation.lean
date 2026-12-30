import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SymmetricPair

/-! Two finite identities for the stationary reduction. Channel mutual
information is in bits. A hidden independent phase mixed at the input
costs no mutual information compared with the conditional average. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset
noncomputable section

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

/-- Applies also to a super-symbol channel on a full block. -/
theorem iid_channel_info (W : DMC A B) (P : ProbDist A) (k : ℕ) :
    (W.power k).mutualInfo (iidDist P k) = k * W.mutualInfo P := by
  have h : (W.power k).joint (iidDist P k) = jointIidDist (W.joint P) k := by
    apply probDist_eq_of_pmf
    intro z
    simp only [DMC.joint, DMC.power, iidDist, jointIidDist, prod_mul_distrib]
  have he : shannonEntropy (jointIidDist (W.joint P) k) =
      shannonEntropy (iidDist (W.joint P) k) := by
    exact Fintype.sum_equiv (zipEquiv A B k)
      (fun z => negPLogP ((jointIidDist (W.joint P) k).pmf z))
      (fun z => negPLogP ((iidDist (W.joint P) k).pmf z)) (fun _ => rfl)
  unfold DMC.mutualInfo mutualInfo
  rw [h, jointIidDist_fst, jointIidDist_snd, he, shannonEntropy_iidDist,
    shannonEntropy_iidDist, shannonEntropy_iidDist]
  ring

lemma channel_info_difference (W : DMC A B) (P : ProbDist A) :
    W.mutualInfo P = shannonEntropy (W.joint P).snd -
      av P (fun x => shannonEntropy (dmcRow W x)) := by
  unfold DMC.mutualInfo mutualInfo av
  rw [dmc_joint_fst, dmc_joint_shannonEntropy]
  ring

/-- The channel W is the same for each phase. The phase law Q may
be arbitrary and the P i need not have disjoint support. -/
theorem phase_information (W : DMC A B) (Q : ProbDist I)
    (P : I → ProbDist A) (J : ProbDist A)
    (hmix : ∀ f, av J f = av Q (fun i => av (P i) f)) :
    av Q (fun i => W.mutualInfo (P i)) ≤ W.mutualInfo J := by
  let V := rows (fun i => (W.joint (P i)).snd)
  have hout : (V.joint Q).snd = (W.joint J).snd := by
    apply probDist_eq_of_pmf
    intro b
    exact (hmix (fun x => W.trans x b)).symm
  have h := shannonEntropy_subadd (V.joint Q)
  rw [dmc_joint_shannonEntropy, dmc_joint_fst, hout] at h
  have hh : av Q (fun i => shannonEntropy (W.joint (P i)).snd) ≤
      shannonEntropy (W.joint J).snd := le_of_add_le_add_left h
  simp only [channel_info_difference, av_sub]
  rw [hmix]
  exact sub_le_sub hh le_rfl

/-- If each phase includes k independently transmitted full blocks,
their aggregate contribution is preserved by mixing the phases. -/
theorem phase_information_lower (W : DMC A B) (Q : ProbDist I)
    (P : I → ProbDist A) (J : ProbDist A)
    (hmix : ∀ f, av J f = av Q (fun i => av (P i) f)) (L : ℝ)
    (h : ∀ i, L ≤ W.mutualInfo (P i)) : L ≤ W.mutualInfo J := by
  refine le_trans ?_ (phase_information W Q P J hmix)
  rw [← av_const Q L]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Q.nonneg i)

end
run_cmd do
  for result in #[``iid_channel_info, ``channel_info_difference, ``phase_information,
      ``phase_information_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
