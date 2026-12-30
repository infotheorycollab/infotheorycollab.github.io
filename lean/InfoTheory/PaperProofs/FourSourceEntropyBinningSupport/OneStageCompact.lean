import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RmBoundedMono

/-! Compactness of the unconstrained one-stage region used by the hierarchy witnesses. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

section
variable {k : ℕ} {X : Type} {Y : Fin k → Type}
variable [Fintype X] [∀ j, Fintype (Y j)]
variable {P : ProbDist (X × (∀ j : Fin k, Y j))}

private def oneStageEntropy (C : NestedChain P 1) : Fin (k + 1) → ℝ :=
  Fin.cases
    (condEntropy (C.joint.map fun t => (t.2.1, C.stageVal 1 t)))
    (fun j => condEntropy (C.joint.map fun t => (t.2.2 j, C.stageVal 1 t)))

private def posteriorEntropy (P : ProbDist (X × (∀ j : Fin k, Y j)))
    (q : ProbDist X) : Fin (k + 1) → ℝ :=
  Fin.cases (shannonEntropy q)
    (fun j => shannonEntropy (pushforward q (sourceChannel P j)))

private lemma oneStageEntropy_decomp (C : NestedChain P 1) :
    ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x, ∑ u, μ.pmf u * (q u).pmf x = P.fst.pmf x) ∧
      (∀ i, oneStageEntropy C i = ∑ u, μ.pmf u * posteriorEntropy P (q u) i) := by
  classical
  let U := (∀ s : Fin 1, C.U s)
  have hMarkov : IsMarkovChain C.joint := by
    rw [← map_id_eq C.joint]
    exact C.markovY
  obtain ⟨Q, hQ⟩ := exists_channel_of_markov P C.joint C.margXY hMarkov
  obtain ⟨μ, q, havg, hX, hY⟩ := source_posterior_decomp P Q
  refine ⟨U, inferInstance, μ, q, havg, ?_⟩
  let e : U ≃ C.stageType 1 := Equiv.piUnique C.U
  have hcond {A : Type} [Fintype A] (f : X × (∀ j : Fin k, Y j) → A) :
      condEntropy (C.joint.map fun t => (f t.2, C.stageVal 1 t)) =
      condEntropy ((coupleAux P Q).map fun t => (f t.2, t.1)) := by
    rw [hQ]
    have h := condEntropy_map_prodCongr
      (C.joint.map fun t => (f t.2, t.1)) (Equiv.refl _) e
    rw [InfoTheory.Bridge.map_comp_eq] at h
    exact h
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (hcond Prod.fst).trans hX
  · exact (hcond (fun t => t.2 j)).trans (hY j)

private lemma oneStageEntropy_reduce (C : NestedChain P 1) :
    ∃ D : NestedChain P 1,
      Fintype.card (D.U 0) ≤ Fintype.card X + k + 2 ∧ oneStageEntropy D = oneStageEntropy C := by
  classical
  obtain ⟨U, _, μ, q, havg, hEnt⟩ := oneStageEntropy_decomp C
  let E := (X → ℝ) × (Fin (k + 1) → ℝ)
  let embed : ProbDist X → E := fun r => (r.pmf, posteriorEntropy P r)
  let S : Set E := Set.range embed
  let target : E := (P.fst.pmf, oneStageEntropy C)
  have htarget : target ∈ convexHull ℝ S := by
    refine mem_convexHull_of_exists_fintype μ.pmf (fun u => embed (q u)) μ.nonneg μ.sum_one
      (fun u => ⟨q u, rfl⟩) ?_
    apply Prod.ext
    · funext x
      rw [Prod.fst_sum, Finset.sum_apply]
      exact havg x
    · funext i
      rw [Prod.snd_sum, Finset.sum_apply]
      exact (hEnt i).symm
  rw [convexHull_eq_union] at htarget
  simp only [Set.mem_iUnion] at htarget
  obtain ⟨t, ht, hind, htarget⟩ := htarget
  have hcard : t.card ≤ Fintype.card X + k + 2 := by
    have h := hind.card_le_finrank_succ
    rw [Fintype.card_coe] at h
    have hdim : Module.finrank ℝ E = Fintype.card X + (k + 1) := by
      dsimp [E]
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_fin_fun]
    have h' := le_trans h (Nat.add_le_add_right (le_trans (Submodule.finrank_le _) hdim.le) 1)
    omega
  rw [Finset.convexHull_eq] at htarget
  obtain ⟨w, hw0, hw1, hw⟩ := htarget
  have hrep : ∀ a : t, ∃ r : ProbDist X, embed r = a.1 := fun a => ht a.2
  choose r hr using hrep
  let ν : ProbDist t :=
    { pmf := fun a => w a.1
      nonneg := fun a => hw0 a.1 a.2
      sum_one := by rwa [Finset.sum_coe_sort] }
  have hcenter : ∑ a : t, ν.pmf a • embed (r a) = target := by
    simp_rw [hr]
    change (∑ a : t, w a.1 • a.1) = target
    rw [Finset.sum_coe_sort t (fun a : E => w a • a)]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hw
    exact hw
  have hmean (x : X) : P.fst.pmf x = ∑ a : t, ν.pmf a * (r a).pmf x := by
    have h := congrFun (congrArg Prod.fst hcenter) x
    rw [Prod.fst_sum, Finset.sum_apply] at h
    exact h.symm
  haveI : Nonempty t := probDist_nonempty ν
  obtain ⟨D, hD, hDX, hDY⟩ := mixture_to_NestedChain1 P ν r hmean
  refine ⟨D, by rwa [hD, Fintype.card_coe], ?_⟩
  funext i
  have hi := congrFun (congrArg Prod.snd hcenter) i
  rw [Prod.snd_sum, Finset.sum_apply] at hi
  have hDsum : ∀ i, oneStageEntropy D i = ∑ a : t, ν.pmf a * posteriorEntropy P (r a) i := by
    intro j
    refine Fin.cases hDX (fun j => hDY j) j
  exact (hDsum i).trans hi

private lemma oneStage_condEntropy_zero (C : NestedChain P 1)
    {A : Type} [Fintype A] (f : X × (∀ j : Fin k, Y j) → A) :
    condEntropy (C.joint.map fun t => (f t.2, C.stageVal 0 t)) = shannonEntropy (P.map f) := by
  change condEntropy (C.joint.map fun t => (f t.2, ())) = _
  rw [condEntropy_const_unit]
  have h := congrArg (ProbDist.map f) C.margXY
  rw [InfoTheory.Bridge.map_comp_eq] at h
  exact congrArg shannonEntropy h

private lemma oneStage_condEntropy_last (C : NestedChain P 1)
    {A : Type} [Fintype A] (f : X × (∀ j : Fin k, Y j) → A) :
    condEntropy (C.joint.map fun t => (f t.2, C.stageVal 2 t)) =
      condEntropy (P.map fun t => (f t, t.1)) := by
  have h := congrArg (ProbDist.map (fun t => (f t, t.1))) C.margXY
  rw [InfoTheory.Bridge.map_comp_eq] at h
  exact congrArg condEntropy h

private lemma oneStage_step (C : NestedChain P 1) (s : Fin 2) :
    C.stageStepInfo s =
      (if s = 0 then sourceHX P - oneStageEntropy C 0 else oneStageEntropy C 0) := by
  classical
  fin_cases s
  · have h0 := oneStage_condEntropy_zero C Prod.fst
    rw [← fst_eq_map] at h0
    have h1 := condEntropy_map_prodCongr
      (C.joint.map fun t => (t.2.1, (C.stageVal 1 t, ()))) (Equiv.refl _) (Equiv.prodPUnit _)
    rw [InfoTheory.Bridge.map_comp_eq] at h1
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) = _ at h1
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, ())))) =
      sourceHX P - oneStageEntropy C 0
    rw [h0, ← h1]
    rfl
  · have h0 := oneStage_condEntropy_last C Prod.fst
    have hself : condEntropy (P.map fun t => (t.1, t.1)) = 0 := by
      change condEntropy (P.map ((fun x : X => (x, x)) ∘ Prod.fst)) = 0
      rw [← InfoTheory.Bridge.map_comp_eq, ← fst_eq_map]
      exact condEntropy_self_eq_zero _
    rw [hself] at h0
    have h1 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = 0 := by
      have h := condEntropy_le_map_right
        (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) Prod.fst
      rw [InfoTheory.Bridge.map_comp_eq] at h
      exact le_antisymm (h.trans_eq h0) (condEntropy_nonneg _)
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    change oneStageEntropy C 0 -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = oneStageEntropy C 0
    rw [h1, sub_zero]

set_option maxHeartbeats 1000000 in
/-- The one-stage region has a finite auxiliary bound adequate for compactness. -/
theorem Rm_one_eq_bounded (P : ProbDist (X × (∀ j : Fin k, Y j))) :
    Rm P 1 = RmBounded P 1 (Fintype.card X + k + 2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨C, c, hc, rfl⟩
    obtain ⟨D, hD, hEnt⟩ := oneStageEntropy_reduce C
    refine ⟨D, c, fun s => ?_, ⟨hc.1, fun s => ?_⟩, ?_⟩
    · fin_cases s
      exact hD
    · rw [oneStage_step D, hEnt, ← oneStage_step C]
      exact hc.2 s
    · funext i
      refine Fin.cases (motive := fun i => C.tuple c i = D.tuple c i) rfl (fun j => ?_) i
      change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
          condEntropy (C.joint.map fun t => (t.2.2 j, C.stageVal s t)) + c s) =
        (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
          condEntropy (D.joint.map fun t => (t.2.2 j, D.stageVal s t)) + c s)
      apply congrArg (fun f : Fin 3 → ℝ => Finset.univ.inf' Finset.univ_nonempty f)
      funext s
      apply congrArg (fun h : ℝ => h + c s)
      fin_cases s
      · exact (oneStage_condEntropy_zero C (fun t => t.2 j)).trans
          (oneStage_condEntropy_zero D (fun t => t.2 j)).symm
      · exact (congrFun hEnt j.succ).symm
      · exact (oneStage_condEntropy_last C (fun t => t.2 j)).trans
          (oneStage_condEntropy_last D (fun t => t.2 j)).symm
  · rintro _ ⟨C, c, _, hc, rfl⟩
    exact ⟨C, c, hc, rfl⟩

/-- Every linear score attains its maximum on the convex hull of the one-stage region. -/
theorem Rm_one_score_attains (P : ProbDist (X × (∀ j : Fin k, Y j))) (w : Fin (k + 1) → ℝ) :
    ∃ a, IsGreatest (dot w '' convexHull ℝ (Rm P 1)) a := by
  have hCompact : IsCompact (convexHull ℝ (Rm P 1)) := by
    rw [Rm_one_eq_bounded]
    exact convexHull_RmBounded_isCompact P 1 _ (by omega)
  have hPoint : Fin.cases (sourceHX P) (sourceHY P) ∈ Rm P 1 := by
    rw [Rm_one_eq_bounded]
    exact RmBounded_mono_stages P (by omega) (by omega) (const_encoder_mem_RmBounded P _)
  have hCont : Continuous (dot w) := by
    unfold dot
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hScore := hCompact.image hCont
  exact hScore.exists_isGreatest ⟨_, _, subset_convexHull ℝ _ hPoint, rfl⟩

end

open Lean in
run_cmd do
  for result in #[``Rm_one_eq_bounded, ``Rm_one_score_attains] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
