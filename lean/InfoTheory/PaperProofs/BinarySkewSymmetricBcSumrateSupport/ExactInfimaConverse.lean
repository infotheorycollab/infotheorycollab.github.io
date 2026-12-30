import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaAndLocal
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowConverse
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowSymmetry

/-! # The operational inequality at the exact rational BSSC witness -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Operational (marginalFst marginalSnd)
open InfoTheory.Known.Certificates.BinarySkewSymmetricBc (zChannel₁_trans zChannel₂_trans)

private def bitVector (b : Bool) : BoolVec 1 := fun _ => b

private def bitValue (x : BoolVec 1) : Bool := x 0

private lemma bitVector_bitValue (x : BoolVec 1) : bitVector (bitValue x) = x := by
  funext i
  fin_cases i
  rfl

private def bitOut (b : Bool) : Fin 2 := if b then 1 else 0

private lemma bitOut_injective : Function.Injective bitOut := by
  intro x y h
  cases x <;> cases y <;> simp_all [bitOut]

private lemma bitVector_mi {Y : Type*} [Fintype Y] (C : DMC (BoolVec 1) Y) (p : ProbDist (BoolVec 1)) :
    (dmcPrecomp C bitVector).mutualInfo (p.map bitValue) = C.mutualInfo p := by
  have h := dmcPrecomp_mutualInfo_eq C (p.map bitValue) bitVector
  have hm : (p.map bitValue).map bitVector = p := by
    rw [map_comp_eq, show bitVector ∘ bitValue = id from funext bitVector_bitValue,
      Known.Certificates.BroadcastChannel.map_id_eq]
  rw [hm] at h
  exact h

private lemma bitComplement_mass (p : ProbDist (BoolVec 1)) :
    (p.map (tauBoolVecEquiv 1).symm).pmf (bitVector true) = 1 - p.pmf (bitVector true) := by
  classical
  let e := Equiv.funUnique (Fin 1) Bool
  have hSum : p.pmf (bitVector false) + p.pmf (bitVector true) = 1 := by
    have h := p.sum_one
    rw [Fintype.sum_equiv e _ (fun b => p.pmf (bitVector b))
      (fun x => congrArg p.pmf (bitVector_bitValue x).symm), Fintype.sum_bool] at h
    linarith only [h]
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (bitVector false)]
  · have ht : (tauBoolVecEquiv 1).symm (bitVector false) = bitVector true := rfl
    simp [ht]
    linarith only [hSum]
  · intro x _ hx
    have h : (tauBoolVecEquiv 1).symm x ≠ bitVector true := fun h =>
      hx ((tauBoolVecEquiv 1).symm.injective (h.trans (show
        bitVector true = (tauBoolVecEquiv 1).symm (bitVector false) from rfl)))
    simp [h]
  · simp

private lemma binaryAux_mirror_mi (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1)
    (p : ProbDist (BoolVec 1)) :
    (oneBitBinaryAux (1 - g₁) (1 - g₀)
      ⟨sub_nonneg.mpr h₁.2, sub_le_self _ h₁.1⟩ ⟨sub_nonneg.mpr h₀.2, sub_le_self _ h₀.1⟩).mutualInfo p =
    (oneBitBinaryAux g₀ g₁ h₀ h₁).mutualInfo (p.map (tauBoolVecEquiv 1).symm) := by
  rw [oneBitBinaryAux_mutualInfo_eq, oneBitBinaryAux_mutualInfo_eq]
  let t := p.pmf (bitVector true)
  let u := (p.map (tauBoolVecEquiv 1).symm).pmf (bitVector true)
  change binaryEntropy ((1 - t) * (1 - g₁) + t * (1 - g₀)) -
      ((1 - t) * binaryEntropy (1 - g₁) + t * binaryEntropy (1 - g₀)) =
    binaryEntropy ((1 - u) * g₀ + u * g₁) -
      ((1 - u) * binaryEntropy g₀ + u * binaryEntropy g₁)
  have hu : u = 1 - t := bitComplement_mass p
  rw [hu, ← Known.binaryEntropy_symm g₀, ← Known.binaryEntropy_symm g₁]
  rw [show (1 - t) * (1 - g₁) + t * (1 - g₀) = 1 - ((1 - (1 - t)) * g₀ + (1 - t) * g₁) by ring,
    ← Known.binaryEntropy_symm ((1 - (1 - t)) * g₀ + (1 - t) * g₁)]
  ring

/-- The exact rational parameter triple in the strict-separation inequality. -/
noncomputable def certifiedBsscG₀ : ℝ := 173046733679276251 / 10 ^ 18
noncomputable def certifiedBsscG₁ : ℝ := 793038357576405268 / 10 ^ 18
noncomputable def certifiedBsscLam : ℝ := 86714198190487 / (5 * 10 ^ 17)

/-- Theorem 3(c)'s operational inequality at the printed rational witness. The numeric
comparison of this maximum with other auxiliary-channel infima is a separate interval check. -/
theorem bsscSumCapacity_le_certified_auxiliary_pair :
    let Ych := oneBitBinaryAux 1 (1 / 2) (by norm_num) (by norm_num)
    let Zch := oneBitBinaryAux (1 / 2) 0 (by norm_num) (by norm_num)
    let G := oneBitBinaryAux certifiedBsscG₀ certifiedBsscG₁
      (by norm_num [certifiedBsscG₀]) (by norm_num [certifiedBsscG₁])
    let ν := dmcToBlackwellMeasure G
    Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤
      funcFGKlam Ych.mutualInfo Zch.mutualInfo certifiedBsscLam ν
        (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform := by
  intro Ych Zch G ν
  let K := oneBitBinaryAux (1 - certifiedBsscG₁) (1 - certifiedBsscG₀)
      (by norm_num [certifiedBsscG₁]) (by norm_num [certifiedBsscG₀])
  have hY (x y : Bool) :
      (dmcPrecomp Ych bitVector).trans x (bitOut y) = (marginalFst binarySkewSymmetricBC).trans x y := by
    cases x <;> cases y <;> norm_num [Bridge.dmcPrecomp, Ych, oneBitBinaryAux, bitVector, bitOut, zChannel₁_trans]
  have hZ (x z : Bool) :
      (dmcPrecomp Zch bitVector).trans x (bitOut z) = (marginalSnd binarySkewSymmetricBC).trans x z := by
    cases x <;> cases z <;> norm_num [Bridge.dmcPrecomp, Zch, oneBitBinaryAux, bitVector, bitOut, zChannel₂_trans]
  have hG (p : ProbDist (BoolVec 1)) :
      (dmcPrecomp G bitVector).mutualInfo (p.map bitValue) = blackwellMI ν p :=
    (bitVector_mi G p).trans (blackwellMI_dmcToBlackwellMeasure G p).symm
  have hK (p : ProbDist (BoolVec 1)) :
      (dmcPrecomp K bitVector).mutualInfo (p.map bitValue) = blackwellMI (ν.reindex (tauBoolVecEquiv 1)) p := by
    rw [bitVector_mi, blackwellMI_reindex]
    exact (binaryAux_mirror_mi certifiedBsscG₀ certifiedBsscG₁
      (by norm_num [certifiedBsscG₀]) (by norm_num [certifiedBsscG₁]) p).trans
      (blackwellMI_dmcToBlackwellMeasure G _).symm
  have hSkew (p : ProbDist (BoolVec 1)) :
      (dmcPrecomp Zch bitVector).mutualInfo (p.map bitValue) =
        (dmcPrecomp Ych bitVector).mutualInfo ((p.map (tauBoolVecEquiv 1).symm).map bitValue) := by
    rw [bitVector_mi, bitVector_mi]
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self] using
      binaryAux_mirror_mi 1 (1 / 2) (by norm_num) (by norm_num) p
  have hHalf (C : DMC (BoolVec 1) (Fin 2)) (p q : ProbDist (BoolVec 1)) :
      (1 / 2 : ℝ) * (dmcPrecomp C bitVector).mutualInfo (p.map bitValue) +
        (1 / 2 : ℝ) * (dmcPrecomp C bitVector).mutualInfo (q.map bitValue) ≤
        (dmcPrecomp C bitVector).mutualInfo
          ((ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p q).map bitValue) := by
    simp only [bitVector_mi]
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      flow_dmc_mutualInfo_mix C (a := 1 / 2) (by norm_num) (by norm_num) p q
  have h := bsscSumCapacity_le_funcFGKlam_uniform (lam := certifiedBsscLam)
    (by norm_num [certifiedBsscLam]) (by norm_num [certifiedBsscLam])
    bitOut bitOut_injective bitOut bitOut_injective
    (dmcPrecomp Ych bitVector) (dmcPrecomp Zch bitVector) (dmcPrecomp G bitVector) (dmcPrecomp K bitVector)
    hY hZ ν (ν.reindex (tauBoolVecEquiv 1)) hG hK hSkew
    (blackwellMI_reindex (tauBoolVecEquiv 1) ν) (hHalf Ych) (hHalf Zch)
  change _ ≤ funcFGKlam (fun p => (dmcPrecomp Ych bitVector).mutualInfo (p.map bitValue))
    (fun p => (dmcPrecomp Zch bitVector).mutualInfo (p.map bitValue))
    certifiedBsscLam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform at h
  simpa only [bitVector_mi] using h

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscSumCapacity_le_certified_auxiliary_pair
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
