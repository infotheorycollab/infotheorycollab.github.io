import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.OneLetterDual
import InfoTheory.Bridge.ChannelCoding

/-! # The entropy term of the BSSC n-letter one-point criterion -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private def bsscPackOutputs (Y Z : Type*) (n : ℕ) :
    ((Fin n → Y) × (Fin n → Z)) ≃ (Fin n → Y × Z) where
  toFun yz i := (yz.1 i, yz.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun _ => rfl

private lemma bcPower_marton_output_pack {X Y Z W₀ U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W₀] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (n : ℕ) (P : ProbDist (W₀ × U × V × (Fin n → X))) :
    (bcMartonJoint (bcPower T n) P).map (fun j => bsscPackOutputs Y Z n j.2) =
      ((T.power n).joint (P.map (fun t => t.2.2.2))).snd := by
  classical
  let e := bsscPackOutputs Y Z n
  refine probDist_eq_of_pmf_eq fun r => ?_
  let mass (j : (W₀ × U × V × (Fin n → X)) × ((Fin n → Y) × (Fin n → Z))) :=
    @ite ℝ (e j.2 = r) (Classical.propDecidable _) (P.pmf j.1 * (bcPower T n).trans j.1.2.2.2 j.2) 0
  change (∑ j, mass j) = _
  calc
    _ = ∑ p : W₀ × U × V × (Fin n → X), P.pmf p * (T.power n).trans p.2.2.2 r := by
      rw [Fintype.sum_prod_type mass]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (e.symm r)]
      · simp only [mass, Equiv.apply_symm_apply, ite_true]
        rfl
      · intro yz _ hyz
        have h : e yz ≠ r := fun he => hyz (e.injective (he.trans (e.apply_symm_apply r).symm))
        simp [mass, h]
      · simp
    _ = _ := by
      symm
      unfold ProbDist.snd DMC.joint ProbDist.map
      dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.2.2.2]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp

private lemma bssc_dmc_out_map_fst {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (P : ProbDist X) :
    (T.joint P).snd.map Prod.fst = ((Known.Operational.marginalFst T).joint P).snd := by
  classical
  refine probDist_eq_of_pmf_eq fun y => ?_
  unfold ProbDist.map ProbDist.snd DMC.joint Known.Operational.marginalFst
  dsimp only
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · intro y' _ hy'; simp [hy']
  · simp

private lemma bssc_dmc_out_map_snd {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (P : ProbDist X) :
    (T.joint P).snd.map Prod.snd = ((Known.Operational.marginalSnd T).joint P).snd := by
  classical
  refine probDist_eq_of_pmf_eq fun z => ?_
  unfold ProbDist.map ProbDist.snd DMC.joint Known.Operational.marginalSnd
  dsimp only
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single z]
  · simp only [ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · intro z' _ hz'; simp [hz']
  · simp

/-- The average BSSC output entropy for any `n`-letter joint law is at most `n h(1/4)`. -/
theorem bcPower_bssc_avg_output_entropy_le (n : ℕ) {W₀ U V : Type*}
    [Fintype W₀] [Fintype U] [Fintype V] (P : ProbDist (W₀ × U × V × (Fin n → Bool))) :
    let J := bcMartonJoint (bcPower binarySkewSymmetricBC n) P
    (1 / 2 : ℝ) * shannonEntropy (J.map (fun j => j.2.1)) +
      (1 / 2 : ℝ) * shannonEntropy (J.map (fun j => j.2.2)) ≤ (n : ℝ) * binaryEntropy (1 / 4) := by
  intro J
  let T := binarySkewSymmetricBC
  let Pₓ := P.map (fun t => t.2.2.2)
  let pack := bsscPackOutputs Bool Bool n
  let PY := J.map (fun j => j.2.1)
  let PZ := J.map (fun j => j.2.2)
  let R := J.map (fun j => pack j.2)
  have hR : R = ((T.power n).joint Pₓ).snd := bcPower_marton_output_pack T n P
  have hCoord (i : Fin n) : (1 / 2 : ℝ) * shannonEntropy (PY.map (fun y => y i)) +
      (1 / 2 : ℝ) * shannonEntropy (PZ.map (fun z => z i)) ≤ binaryEntropy (1 / 4) := by
    let Q := Pₓ.map (fun x => x i)
    have hY : PY.map (fun y => y i) = ((R.map (fun t => t i)).map Prod.fst) := by
      simp only [PY, R, Bridge.map_comp_eq]
      rfl
    have hZ : PZ.map (fun z => z i) = ((R.map (fun t => t i)).map Prod.snd) := by
      simp only [PZ, R, Bridge.map_comp_eq]
      rfl
    rw [hY, hZ, hR, Bridge.dmcPower_output_coord_marginal, bssc_dmc_out_map_fst, bssc_dmc_out_map_snd]
    exact bssc_avg_output_entropy_le Q
  have hY := Bridge.shannonEntropy_pi_le_sum n PY
  have hZ := Bridge.shannonEntropy_pi_le_sum n PZ
  calc
    _ ≤ (1 / 2 : ℝ) * (∑ i : Fin n, shannonEntropy (PY.map (fun y => y i))) +
        (1 / 2 : ℝ) * (∑ i : Fin n, shannonEntropy (PZ.map (fun z => z i))) := by
      change (1 / 2 : ℝ) * shannonEntropy PY + (1 / 2 : ℝ) * shannonEntropy PZ ≤ _
      linarith only [hY, hZ]
    _ ≤ ∑ _i : Fin n, binaryEntropy (1 / 4) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hCoord i
    _ = _ := by simp [nsmul_eq_mul]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bcPower_bssc_avg_output_entropy_le
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
