import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowIdentities
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket
import InfoTheory.Bridge.ChannelCoding

/-! # The joint-sink bound for independent private messages -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Operational (map_fst_eq_fst map_snd_eq_snd)
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations (probDist_map_pair_fst probDist_map_pair_snd)

private lemma flow_dmc_mi_entropy {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist X) :
    W.mutualInfo p = shannonEntropy (W.joint p).snd -
      ∑ x, p.pmf x * shannonEntropy (dmcRow W x) := by
  unfold DMC.mutualInfo mutualInfo
  rw [dmc_joint_fst, dmc_joint_shannonEntropy]
  ring

private lemma flow_power_mi_add_totalCorr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n : ℕ) (p : ProbDist (Fin n → X)) :
    (W.power n).mutualInfo p + seqTotalCorr ((W.power n).joint p).snd =
      ∑ i : Fin n, W.mutualInfo (p.map (fun x => x i)) := by
  have hRow (x : Fin n → X) : shannonEntropy (dmcRow (W.power n) x) =
      ∑ i, shannonEntropy (dmcRow W (x i)) :=
    shannonEntropy_piProdDist n (fun i => dmcRow W (x i))
  have hCond : ∑ x, p.pmf x * shannonEntropy (dmcRow (W.power n) x) =
      ∑ i : Fin n, ∑ a, (p.map (fun x => x i)).pmf a * shannonEntropy (dmcRow W a) := by
    simp_rw [hRow, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_pmf_mul_comp p (fun x => x i)
      (fun a => shannonEntropy (dmcRow W a))
  rw [flow_dmc_mi_entropy, hCond]
  unfold seqTotalCorr
  simp_rw [dmcPower_output_coord_marginal, flow_dmc_mi_entropy, Finset.sum_sub_distrib]
  ring

private lemma dmc_power_mutualInfo_add_seqTotalCorr {M X Y : Type*}
    [Fintype M] [Fintype X] [Fintype Y] {n : ℕ}
    (W : DMC X Y) (p : ProbDist M) (enc : M → Fin n → X) :
    let Q := (dmcPrecomp (W.power n) enc).joint p
    mutualInfo Q + seqTotalCorr (Q.map Prod.snd) =
      ∑ i : Fin n, W.mutualInfo (p.map (fun m => enc m i)) := by
  intro Q
  have hOut : Q.snd = ((W.power n).joint (p.map enc)).snd := by
    apply probDist_eq_of_pmf_eq
    intro y
    change ((dmcPrecomp (W.power n) enc).joint p).snd.pmf y = _
    rw [Known.joint_snd_pmf, Known.joint_snd_pmf]
    exact sum_pmf_mul_comp p enc (fun x => (W.power n).trans x y)
  change mutualInfo ((dmcPrecomp (W.power n) enc).joint p) + seqTotalCorr (Q.map Prod.snd) = _
  rw [dmcPrecomp_mutualInfo_eq, map_snd_eq_snd, hOut]
  simpa only [DMC.mutualInfo, map_comp_eq, Function.comp_def] using flow_power_mi_add_totalCorr W n (p.map enc)

private lemma mutualInfo_add_le_pair_of_uniform {M₁ M₂ U : Type*}
    [Fintype M₁] [Fintype M₂] [Fintype U] [Nonempty M₁] [Nonempty M₂]
    (Q : ProbDist ((M₁ × M₂) × U)) (hQ : Q.fst = ProbDist.uniform) :
    mutualInfo (Q.map (fun p => (p.1.1, p.2))) + mutualInfo (Q.map (fun p => (p.1.2, p.2))) ≤
      mutualInfo Q := by
  let e : ((M₁ × M₂) × U) ≃ (M₁ × M₂ × U) := Equiv.prodAssoc M₁ M₂ U
  have hFst : Q.map (fun p => p.1.1) = Q.fst.fst := by
    rw [← map_fst_eq_fst Q.fst, ← map_fst_eq_fst Q, map_comp_eq]
    rfl
  have hSnd : Q.map (fun p => p.1.2) = Q.fst.snd := by
    rw [← map_snd_eq_snd Q.fst, ← map_fst_eq_fst Q, map_comp_eq]
    rfl
  have hmi0 : mutualInfo Q.fst = 0 := by
    rw [hQ]
    let p₁ : ProbDist M₁ := ProbDist.uniform
    let p₂ : ProbDist M₂ := ProbDist.uniform
    have hProd : (ProbDist.uniform : ProbDist (M₁ × M₂)) = p₁.prod p₂ := by
      refine probDist_eq_of_pmf_eq fun _ => ?_
      simp only [p₁, p₂, ProbDist.uniform, ProbDist.prod, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv_rev]
      ring
    have h1 : (p₁.prod p₂).fst = p₁ := by
      refine probDist_eq_of_pmf_eq fun a => ?_
      change ∑ b, p₁.pmf a * p₂.pmf b = p₁.pmf a
      rw [← Finset.mul_sum, p₂.sum_one, mul_one]
    have h2 : (p₁.prod p₂).snd = p₂ := by
      refine probDist_eq_of_pmf_eq fun b => ?_
      change ∑ a, p₁.pmf a * p₂.pmf b = p₂.pmf b
      rw [← Finset.sum_mul, p₁.sum_one, one_mul]
    unfold mutualInfo
    rw [hProd, h1, h2, shannonEntropy_prod]
    ring
  have hC := condMutualInfo_nonneg (Q.map e)
  change 0 ≤ condMutualInfo (Q.map (fun p => (p.1.1, p.1.2, p.2))) at hC
  unfold condMutualInfo at hC
  dsimp only at hC
  simp only [map_comp_eq, Function.comp_def, map_snd_eq_snd] at hC
  rw [show Q.map (fun p => (p.1.1, p.1.2, p.2)) = Q.map e from rfl,
    shannonEntropy_map_equiv e] at hC
  unfold mutualInfo at hmi0 ⊢
  rw [probDist_map_pair_fst, probDist_map_pair_fst, probDist_map_pair_snd, probDist_map_pair_snd, hFst, hSnd]
  have hU : Q.map (fun p => p.2) = Q.snd := map_snd_eq_snd Q
  rw [hU]
  linarith only [hC, hmi0]

/-- A joint sink assigns at most the sum of the coordinate mutual informations, after subtracting
its total correlation, to the two independent private messages. -/
theorem joint_sink_le {X Y : Type*} [Fintype X] [Fintype Y] {M₁ M₂ n : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (W : DMC X Y) (enc : Fin M₁ → Fin M₂ → Fin n → X) :
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
    let Q := (dmcPrecomp (W.power n) (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform
    mutualInfo (Q.map (fun p => (p.1.1, p.2))) + mutualInfo (Q.map (fun p => (p.1.2, p.2))) ≤
      (∑ i : Fin n, W.mutualInfo (ProbDist.uniform.map (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2 i))) -
        seqTotalCorr (Q.map Prod.snd) := by
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  intro Q
  have hQ : Q.fst = ProbDist.uniform := dmc_joint_fst _ _
  have h₁ := mutualInfo_add_le_pair_of_uniform Q hQ
  have h₂ := dmc_power_mutualInfo_add_seqTotalCorr W (ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂))
    (fun m => enc m.1 m.2)
  linarith only [h₁, h₂]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.joint_sink_le
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
