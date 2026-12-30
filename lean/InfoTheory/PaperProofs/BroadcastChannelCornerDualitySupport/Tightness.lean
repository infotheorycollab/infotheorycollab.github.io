import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCornerTheorem
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.AsymReduction
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CitedInputs

/-!
# Theorem 3(a),(b) & Double-Markovity Obstruction (`thm:tightness`)

Proves:
- **Part (a)** (`corner_tightness_a`): If `kappa W` is injective, then `gFunc W p = 0` for all `p` and
  `cornerMarton W = cornerCap W = cornerUV W = 0`.
- **Part (b)** (`corner_tightness_b`): If `p0 ∈ capAchievingSet W` maximizes `gFunc W` over
  `capAchievingSet W` and `I(K; Y₂)_{p0} ≥ C₁ W`, then
  `cornerMarton W = cornerCap W = cornerUV W = gFunc W p0`.
- **Double-Markovity Obstruction** (`double_markovity_obstruction`):
  Pairwise-shared-output implication `I(V; K | W, Y₁) = 0 → I(V; K | W) = 0`.

(Part (c) `corner_tightness_c` is in `TightnessPartC.lean`; Part (d) `corner_tightness_d` is in
`TightnessWsd.lean`.)
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Helper: `0 ≤ DFunc W p` (take trivial auxiliary `V = Unit`). -/
lemma DFunc_nonneg {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    0 ≤ DFunc W p := by
  classical
  have h := variational_f12_le_DFunc W (p.map fun x => ((), x))
  have hsnd : (p.map fun x : X => ((), x)).snd = p := by
    rw [probDist_snd_eq_map, map_comp_eq]
    refine probDist_eq_of_toVec ?_; funext x
    simp only [toVec, ProbDist.map, Function.comp_def]
    rw [Finset.sum_eq_single x]; · simp
    · intro x' _ hx'; simp [hx']
    · simp
  rw [hsnd] at h
  have hunit_zero_2 :
      mutualInfo (ProbDist.map (fun z => (z.1.1, z.2.2)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))) = 0 := by
    have hle := mutualInfo_le_entropy_fst
      (ProbDist.map (fun z => (z.1.1, z.2.2)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x))))
    have hH0 : shannonEntropy (ProbDist.map (fun z => (z.1.1, z.2.2)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))).fst = 0 := by
      unfold shannonEntropy
      have h1u : (ProbDist.map (fun z => (z.1.1, z.2.2)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))).fst.pmf () = 1 := by
        simpa using (ProbDist.map (fun z => (z.1.1, z.2.2)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))).fst.sum_one
      simp [h1u, negPLogP, log2]
    exact le_antisymm (by linarith) (mutualInfo_nonneg _)
  have hunit_zero_1 :
      mutualInfo (ProbDist.map (fun z => (z.1.1, z.2.1)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))) = 0 := by
    have hle := mutualInfo_le_entropy_fst
      (ProbDist.map (fun z => (z.1.1, z.2.1)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x))))
    have hH0 : shannonEntropy (ProbDist.map (fun z => (z.1.1, z.2.1)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))).fst = 0 := by
      unfold shannonEntropy
      have h1u : (ProbDist.map (fun z => (z.1.1, z.2.1)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))).fst.pmf () = 1 := by
        simpa using (ProbDist.map (fun z => (z.1.1, z.2.1)) ((dmcPrecomp W Prod.snd).joint (p.map fun x => ((), x)))).fst.sum_one
      simp [h1u, negPLogP, log2]
    exact le_antisymm (by linarith) (mutualInfo_nonneg _)
  dsimp only at h
  linarith

/-- Helper: `mStar W p ≤ min (gFunc W p) (DFunc W p)`. -/
lemma mStar_le_min_g_D {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    mStar W p ≤ min (gFunc W p) (DFunc W p) := by
  classical
  have hbdd : BddBelow { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W p lam } := by
    have hcp : ContinuousOn (fun lam => psiCurve W p lam) (Set.Icc (0 : ℝ) 1) := by
      have hcomp_c : ContinuousOn (fun lam : ℝ => (toVec p, lam)) (Set.Icc (0 : ℝ) 1) :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hc := (corner_duality_part_a W).2.1.comp hcomp_c (fun lam hlam => ⟨toVec_mem_simplex p, hlam⟩)
      refine hc.congr fun lam _ => by simp [toVec_mem_simplex, ofSimplex_toVec]
    obtain ⟨l0, _, hl0⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hcp
    exact ⟨psiCurve W p l0, by rintro _ ⟨l, hl, rfl⟩; exact hl0 hl⟩
  have h0 : mStar W p ≤ gFunc W p := by
    have hpsi0 := (corner_duality_part_a W).2.2.1 p
    rw [← hpsi0.2, ← hpsi0.1]
    exact csInf_le hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h1 : mStar W p ≤ DFunc W p := by
    rw [← (corner_duality_part_a W).2.2.2 p]
    exact csInf_le hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact le_min h0 h1

/-- Helper: `gFunc W p + I(K; Y₂)_p = I(X; Y₂)_p`. -/
lemma gFunc_add_mi_KY2 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    gFunc W p + mutualInfo (((marginalSnd W).joint p).map fun xy => (kappa W xy.1, xy.2)) =
      (marginalSnd W).mutualInfo p := by
  classical
  rw [← gVec_toVec, ← dmcMIVec_toVec]
  unfold gVec mutualInfo
  have h1' : shannonEntropy ((((marginalSnd W).joint p).map fun xy => (kappa W xy.1, xy.2)).fst) =
      entropyVec (fun k => ∑ x : X, if kappa W x = k then p.pmf x else 0) := by
    unfold shannonEntropy entropyVec; refine Finset.sum_congr rfl fun k _ => ?_; congr 1
    rw [probDist_fst_eq_map, map_comp_eq]; simp only [Function.comp_def, ProbDist.map, DMC.joint]
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hk : kappa W x = k
    · simp [hk, ← Finset.mul_sum, (marginalSnd W).sum_one]
    · simp [hk]
  have h2' : shannonEntropy ((((marginalSnd W).joint p).map fun xy => (kappa W xy.1, xy.2)).snd) =
      entropyVec (fun y2 => ∑ x : X, p.pmf x * (marginalSnd W).trans x y2) := by
    unfold shannonEntropy entropyVec; refine Finset.sum_congr rfl fun y2 _ => ?_; congr 1
    rw [probDist_snd_eq_map, map_comp_eq]; simp only [Function.comp_def, ProbDist.map, DMC.joint]
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y2]; · simp
    · intro y' _ hy'; simp [hy']
    · simp
  have h3' : shannonEntropy (((marginalSnd W).joint p).map fun xy => (kappa W xy.1, xy.2)) =
      ∑ ky : RowClass W × Y₂, negPLogP (∑ x : X, if kappa W x = ky.1 then p.pmf x * (marginalSnd W).trans x ky.2 else 0) := by
    unfold shannonEntropy; refine Finset.sum_congr rfl fun ky _ => ?_; rcases ky with ⟨k, y2⟩; congr 1
    simp only [ProbDist.map, DMC.joint]
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y2]
    · by_cases hk : kappa W x = k <;> simp [hk]
    · intro y' _ hy'; simp [hy']
    · simp
  rw [h1', h2', h3']; simp only [toVec]; ring

/-! ### Part (a): Injective-row collapse -/

/-- **Theorem 3(a)**: If `W₁` has pairwise distinct rows (`kappa W` injective), then
`gFunc W p = 0` for all `p`, and `cornerMarton W = cornerCap W = cornerUV W = 0`. -/
theorem corner_tightness_a {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (h_neg : NairElGamal07 W)
    (hinj : Function.Injective (kappa W)) :
    (∀ p : ProbDist X, gFunc W p = 0) ∧
    cornerMarton W = 0 ∧ cornerCap W = 0 ∧ cornerUV W = 0 := by
  classical
  have hg0 : ∀ p : ProbDist X, gFunc W p = 0 := fun p => by
    unfold gFunc condMutualInfo
    let J := (marginalSnd W).joint p
    simp only [map_comp_eq, Function.comp_def]
    have h1 : shannonEntropy (J.map fun xy => (xy.1, kappa W xy.1)) = shannonEntropy (J.map fun xy => kappa W xy.1) := by
      have hmap : J.map (fun xy => (xy.1, kappa W xy.1)) =
          (J.map fun xy => xy.1).map (fun x => (x, kappa W x)) := by rw [map_comp_eq]; rfl
      have hmap2 : J.map (fun xy => kappa W xy.1) = (J.map fun xy => xy.1).map (kappa W) := by
        rw [map_comp_eq]; rfl
      rw [hmap, hmap2, shannonEntropy_map_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        shannonEntropy_map_of_injective _ hinj]
    have h2 : shannonEntropy (J.map fun xy => (xy.1, xy.2, kappa W xy.1)) =
        shannonEntropy (J.map fun xy => (xy.2, kappa W xy.1)) := by
      have hinj1 : Function.Injective (fun xy : X × Y₂ => (xy.1, xy.2, kappa W xy.1)) :=
        fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      have hinj2 : Function.Injective (fun xy : X × Y₂ => (xy.2, kappa W xy.1)) :=
        fun a b h => Prod.ext (hinj (Prod.mk.inj h).2) (Prod.mk.inj h).1
      rw [shannonEntropy_map_of_injective _ hinj1, shannonEntropy_map_of_injective _ hinj2]
    linarith
  have hUV0 : cornerUV W = 0 := by
    rw [corner_duality_part_b W]
    have hset : { v : ℝ | ∃ p ∈ capAchievingSet W, v = min (gFunc W p) (DFunc W p) } = {0} := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, _, rfl⟩; rw [hg0 p]; exact min_eq_left (DFunc_nonneg W p)
      · rintro rfl; obtain ⟨p0, hp0⟩ := capAchievingSet_nonempty W
        exact ⟨p0, hp0, by rw [hg0 p0]; exact (min_eq_left (DFunc_nonneg W p0)).symm⟩
    rw [hset, csSup_singleton]
  have ⟨hM0, hMC, hCU⟩ := corner_ordering W h_neg
  exact ⟨hg0, by linarith, by linarith, hUV0⟩

/-! ### Part (b): Class-decodable corner optimality -/

/-- **Theorem 3(b)**: If `p0 ∈ capAchievingSet W` maximizes `gFunc W` over `capAchievingSet W`
and `I(K; Y₂)_{p0} ≥ C₁ W`, then `cornerMarton W = cornerCap W = cornerUV W = gFunc W p0`. -/
theorem corner_tightness_b {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (h_neg : NairElGamal07 W)
    (p0 : ProbDist X) (hp0 : p0 ∈ capAchievingSet W)
    (hmax : ∀ p ∈ capAchievingSet W, gFunc W p ≤ gFunc W p0)
    (hdec : C₁ W ≤ mutualInfo (((marginalSnd W).joint p0).map fun xy => (kappa W xy.1, xy.2))) :
    cornerMarton W = gFunc W p0 ∧ cornerCap W = gFunc W p0 ∧ cornerUV W = gFunc W p0 := by
  classical
  have hUV_le : cornerUV W ≤ gFunc W p0 := by
    rw [corner_duality_part_b W]
    refine csSup_le ⟨min (gFunc W p0) (DFunc W p0), p0, hp0, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (min_le_left _ _).trans (hmax p hp)
  have hg_le_mStar : gFunc W p0 ≤ mStar W p0 := by
    rw [← (mTilde_eq_mStar_and_card W p0).1]
    let eK := Fintype.equivFin (RowClass W)
    let P_KX : ProbDist (RowClass W × X) := p0.map fun x => (kappa W x, x)
    let w : Fin (Fintype.card (RowClass W)) → ℝ := fun j => P_KX.fst.pmf (eK.symm j)
    let q : Fin (Fintype.card (RowClass W)) → ProbDist X := fun j =>
      if h : 0 < P_KX.fst.pmf (eK.symm j) then condDist P_KX (eK.symm j) h else p0
    have hGK_q : ∀ j, 0 < w j → GKFunc W (q j) = (marginalSnd W).mutualInfo (q j) ∧
        f12Func W (q j) = (marginalSnd W).mutualInfo (q j) := fun j hj => by
      have hk : 0 < P_KX.fst.pmf (eK.symm j) := hj
      have hqj : q j = condDist P_KX (eK.symm j) hk := dite_eq_left hk
      have hK_det : ((q j).map (kappa W)).pmf (eK.symm j) = 1 := by
        rw [← ((q j).map (kappa W)).sum_one]
        symm; refine Finset.sum_eq_single (eK.symm j) (fun k _ hne => ?_) (by simp)
        rw [hqj]; simp only [ProbDist.map, condDist]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hkx : kappa W x = k
        · simp only [hkx, ↓reduceIte]
          have h0 : P_KX.pmf (eK.symm j, x) = 0 := by
            simp only [P_KX, ProbDist.map]
            refine Finset.sum_eq_zero fun x' _ => ?_
            by_cases hc : (kappa W x', x') = (eK.symm j, x)
            · simp only [Prod.mk.injEq] at hc
              have : k = eK.symm j := by rw [← hkx, ← hc.2, hc.1]
              exact (hne this).elim
            · simp [hc]
          rw [h0, zero_div]
        · simp [hkx]
      have hHK0 : shannonEntropy ((q j).map (kappa W)) = 0 := by
        unfold shannonEntropy
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases heq : k = eK.symm j
        · subst heq; rw [hK_det]; simp [negPLogP, log2]
        · have hp0k : ((q j).map (kappa W)).pmf k = 0 := by
            have hs := ((q j).map (kappa W)).sum_one
            have hle := Finset.add_le_sum (fun k' _ => ((q j).map (kappa W)).nonneg k')
              (Finset.mem_univ k) (Finset.mem_univ (eK.symm j)) heq
            linarith [((q j).map (kappa W)).nonneg k]
          simp [hp0k, negPLogP]
      have hI1_0 : (marginalFst W).mutualInfo (q j) = 0 := by
        rw [marginalFst_mutualInfo_eq_reducedCh]
        have hle := mutualInfo_le_entropy_fst ((reducedCh W).joint ((q j).map (kappa W)))
        rw [dmc_joint_fst, hHK0] at hle
        exact le_antisymm hle (mutualInfo_nonneg _)
      have hGK_ge : (marginalSnd W).mutualInfo (q j) ≤ GKFunc W (q j) := by
        have hvar := variational_f2K_le_GKFunc W ((q j).map fun x => (x, x))
        have hsnd : ((q j).map fun x : X => (x, x)).snd = q j := by
          rw [probDist_snd_eq_map, map_comp_eq]
          refine probDist_eq_of_toVec ?_; funext x
          simp only [toVec, ProbDist.map, Function.comp_def]
          rw [Finset.sum_eq_single x]; · simp
          · intro x' _ hx'; simp [hx']
          · simp
        rw [hsnd] at hvar
        have hI2 : mutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint ((q j).map fun x => (x, x))).map
            fun z => (z.1.1, z.2)) = (marginalSnd W).mutualInfo (q j) := by
          unfold DMC.mutualInfo; congr 1; refine probDist_eq_of_toVec ?_; funext ⟨x, y2⟩
          simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single y2]
              · simp only [↓reduceIte]
                congr 1; rw [Finset.sum_eq_single x]; · simp
                · intro x' _ hx'; simp [hx']
                · simp
              · intro y' _ hy'; simp [hy']
              · simp
            · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by
                have h0 : ∑ x'' : X, (if (x'', x'') = (x, x') then (q j).pmf x'' else 0) = 0 :=
                  Finset.sum_eq_zero fun x'' _ => by
                    by_cases hc : (x'', x'') = (x, x')
                    · simp only [Prod.mk.injEq] at hc; exact (hx' (hc.1.symm.trans hc.2).symm).elim
                    · simp [hc]
                dsimp only; split_ifs
                · rw [mul_eq_zero]; left; convert h0
                · rfl
            · simp
          · intro x' _ hx'; refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun y' _ => by simp [hx']
          · simp
        have hIK : mutualInfo (((q j).map fun x => (x, x)).map fun t => (t.1, kappa W t.2)) = 0 := by
          have hle := mutualInfo_le_entropy_snd (((q j).map fun x => (x, x)).map fun t => (t.1, kappa W t.2))
          have hs : (((q j).map fun x => (x, x)).map fun t => (t.1, kappa W t.2)).snd = (q j).map (kappa W) := by
            rw [probDist_snd_eq_map, map_comp_eq, map_comp_eq]; rfl
          rw [hs, hHK0] at hle
          exact le_antisymm hle (mutualInfo_nonneg _)
        linarith
      have hGK_le : GKFunc W (q j) ≤ (marginalSnd W).mutualInfo (q j) := by
        have h1 := GKFunc_le_gFunc W (q j)
        have hI := gFunc_add_mi_KY2 W (q j)
        have hIKY2 : mutualInfo (((marginalSnd W).joint (q j)).map fun xy => (kappa W xy.1, xy.2)) = 0 := by
          have hle := mutualInfo_le_entropy_fst (((marginalSnd W).joint (q j)).map fun xy => (kappa W xy.1, xy.2))
          have hf : (((marginalSnd W).joint (q j)).map fun xy => (kappa W xy.1, xy.2)).fst = (q j).map (kappa W) := by
            conv_rhs => rw [← dmc_joint_fst (marginalSnd W) (q j)]
            rw [probDist_fst_eq_map, probDist_fst_eq_map, map_comp_eq, map_comp_eq]; rfl
          rw [hf, hHK0] at hle
          exact le_antisymm hle (mutualInfo_nonneg _)
        linarith
      exact ⟨le_antisymm hGK_le hGK_ge, by unfold f12Func; linarith⟩
    have hsum1 : ∑ j, w j * GKFunc W (q j) = gFunc W p0 := by
      have hcond := condMutualInfo_channel_eq_sum (marginalSnd W) P_KX
      have hmap_g : gFunc W p0 = condMutualInfo (((dmcPrecomp (marginalSnd W) Prod.snd).joint P_KX).map
          fun z => (z.1.2, z.2, z.1.1)) := by
        unfold gFunc; congr 1; refine probDist_eq_of_toVec ?_; funext ⟨x, y2, k⟩
        simp only [toVec, ProbDist.map, DMC.joint, dmcPrecomp, P_KX]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y2]
          · by_cases hk : kappa W x = k
            · simp only [hk, ↓reduceIte]
              rw [Finset.sum_eq_single k]
              · rw [Finset.sum_eq_single x]
                · rw [Finset.sum_eq_single y2]
                  · simp only [↓reduceIte]; congr 1
                    rw [Finset.sum_eq_single x]; · simp [hk]
                    · intro x' _ hx'; simp [hx']
                    · simp
                  · intro y' _ hy'; simp [hy']
                  · simp
                · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by simp [hx']
                · simp
              · intro k' _ hk'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => by simp [hk']
              · simp
            · simp only [Prod.mk.injEq, true_and, hk, ↓reduceIte]; symm
              refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
              by_cases hc : x' = x ∧ y' = y2 ∧ k' = k
              · have h0 : (∑ x'' : X, if kappa W x'' = k' ∧ x'' = x' then p0.pmf x'' else 0) = 0 :=
                  Finset.sum_eq_zero fun x'' _ => by
                    by_cases hxx : kappa W x'' = k' ∧ x'' = x'
                    · exact (hk (by rw [← hc.1, ← hxx.2, hxx.1, hc.2.2])).elim
                    · simp only [hxx, ↓reduceIte]
                rw [h0, zero_mul]; simp
              · simp only [hc, ↓reduceIte]
          · intro y' _ hy'; simp [hy']
          · simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by simp [hx']
        · simp
      rw [hmap_g, hcond]
      refine Finset.sum_nbij (fun j => eK.symm j) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eK.symm.injective h) (fun k _ => ⟨eK k, Finset.mem_univ _, by simp⟩) fun j _ => ?_
      by_cases hj : 0 < P_KX.fst.pmf (eK.symm j)
      · have hwj : 0 < w j := hj
        rw [dite_eq_left hj, (hGK_q j hwj).1]; dsimp only [q, w]; rw [dite_eq_left hj]
      · have hw0 : P_KX.fst.pmf (eK.symm j) = 0 := le_antisymm (not_lt.1 hj) (P_KX.fst.nonneg _)
        rw [dite_eq_right hj]; dsimp only [w]; rw [hw0, zero_mul]
    have hsum2 : ∑ j, w j * (GKFunc W (q j) - f12Func W (q j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : 0 < w j
      · rw [(hGK_q j hj).1, (hGK_q j hj).2, sub_self, mul_zero]
      · have hw0 : w j = 0 := le_antisymm (not_lt.1 hj) (P_KX.fst.nonneg _)
        rw [hw0, zero_mul]
    have hmem : (gFunc W p0, (0 : ℝ)) ∈ pairSlice W p0 := by
      rw [mem_pairSlice_iff]
      refine ⟨Fintype.card (RowClass W), w, q, fun j => P_KX.fst.nonneg _, ?_, ?_, hsum1.symm, hsum2.symm⟩
      · rw [← P_KX.fst.sum_one]
        exact Finset.sum_nbij (fun j => eK.symm j) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eK.symm.injective h) (fun k _ => ⟨eK k, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      · intro x
        have hmean_k : ∑ k : RowClass W, P_KX.pmf (k, x) = p0.pmf x := by
          have : P_KX.snd = p0 := by
            rw [probDist_snd_eq_map]; dsimp only [P_KX]; rw [map_comp_eq]
            refine probDist_eq_of_toVec ?_; funext x'
            simp only [toVec, ProbDist.map, Function.comp_def]
            rw [Finset.sum_eq_single x']; · simp
            · intro x'' _ hx''; simp [hx'']
            · simp
          exact congr_fun (congr_arg ProbDist.pmf this) x
        rw [← hmean_k]
        refine Finset.sum_nbij (fun j => eK.symm j) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eK.symm.injective h) (fun k _ => ⟨eK k, Finset.mem_univ _, by simp⟩) fun j _ => ?_
        by_cases hj : 0 < P_KX.fst.pmf (eK.symm j)
        · simp only [w, q, hj, ↓reduceDIte, condDist]; field_simp [ne_of_gt hj]
        · have hw0 : P_KX.fst.pmf (eK.symm j) = 0 := le_antisymm (not_lt.1 hj) (P_KX.fst.nonneg _)
          have hkx0 : P_KX.pmf (eK.symm j, x) = 0 := by
            have hle : P_KX.pmf (eK.symm j, x) ≤ P_KX.fst.pmf (eK.symm j) := by
              unfold ProbDist.fst; exact Finset.single_le_sum (fun x' _ => P_KX.nonneg _) (Finset.mem_univ x)
            linarith [P_KX.nonneg (eK.symm j, x)]
          simp [w, hw0, hkx0]
    have hf12_ge : gFunc W p0 ≤ f12Func W p0 := by
      have hg_id := gFunc_add_mi_KY2 W p0
      have hp0_eq : (marginalFst W).mutualInfo p0 = C₁ W := hp0
      unfold f12Func; linarith
    have hcomp_ch := isCompact_convexHull_pairGraph W
    have hK_comp : IsCompact (pairSlice W p0) := by
      have hcl : IsClosed (pairSlice W p0) :=
        hcomp_ch.isClosed.preimage (continuous_const.prodMk continuous_id)
      have hsub : pairSlice W p0 ⊆ Prod.snd '' convexHull ℝ (pairGraph W) := fun y hy => ⟨(toVec p0, y), hy, rfl⟩
      exact IsCompact.of_isClosed_subset (hcomp_ch.image continuous_snd) hcl hsub
    have hcont_obj : Continuous (fun y : ℝ × ℝ => min y.1 (y.2 + f12Func W p0)) :=
      continuous_fst.min (continuous_snd.add continuous_const)
    obtain ⟨ystar, _, hystar_max⟩ := hK_comp.exists_isMaxOn ⟨_, hmem⟩ hcont_obj.continuousOn
    have hle : min (gFunc W p0) (0 + f12Func W p0) ≤ mTilde W p0 :=
      le_csSup ⟨min ystar.1 (ystar.2 + f12Func W p0), by rintro _ ⟨y, hy, rfl⟩; exact hystar_max hy⟩
        ⟨(gFunc W p0, 0), hmem, rfl⟩
    rw [zero_add] at hle
    exact (le_min le_rfl hf12_ge).trans hle
  have hm_le_M : mStar W p0 ≤ cornerMarton W := by
    have ⟨hM_eq, _, _, _, _, _, _, _, _, _, _, _⟩ := corner_duality_part_c W
    rw [hM_eq]
    have hbdd : BddAbove { v : ℝ | ∃ q ∈ capAchievingSet W, v = mStar W q } := by
      refine ⟨gFunc W p0, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ((mStar_le_min_g_D W q).trans (min_le_left _ _)).trans (hmax q hq)
    exact le_csSup hbdd ⟨p0, hp0, rfl⟩
  have ⟨_, hMC, hCU⟩ := corner_ordering W h_neg
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Part (c), second half: Double-Markovity obstruction -/

/-- **Double-Markovity Obstruction (Theorem 3(c), second half)**:
If every pair of distinct classes `k, k' : RowClass W` shares a common output `y₁ : Y₁` with
`(reducedCh W).trans k y₁ > 0` and `(reducedCh W).trans k' y₁ > 0`, then for any finite pair
`(W₀, V)` with `(W₀, V) - X - (Y₁, Y₂)`, `I(V; K | W₀, Y₁) = 0` forces `I(V; K | W₀) = 0`. -/
theorem double_markovity_obstruction {X Y₁ Y₂ W₀ V : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype W₀] [Fintype V]
    (W : BroadcastChannel X Y₁ Y₂)
    (hshared : ∀ k k' : RowClass W, ∃ y1 : Y₁, 0 < (reducedCh W).trans k y1 ∧ 0 < (reducedCh W).trans k' y1)
    (P : ProbDist (W₀ × V × X))
    (hzero : condMutualInfo ((((dmcPrecomp W (fun t : W₀ × V × X => t.2.2)).joint P).map
      fun z => (z.1.2.1, kappa W z.1.2.2, (z.1.1, z.2.1)))) = 0) :
    condMutualInfo (P.map fun t => (t.2.1, kappa W t.2.2, t.1)) = 0 := by
  classical
  let J := (dmcPrecomp W (fun t : W₀ × V × X => t.2.2)).joint P
  let Q : ProbDist (V × RowClass W × (W₀ × Y₁)) := J.map fun z => (z.1.2.1, kappa W z.1.2.2, (z.1.1, z.2.1))
  have hQ_indep : Q = condIndepDist Q := (condMutualInfo_eq_zero_iff Q).1 hzero
  let PWVK : ProbDist (W₀ × V × RowClass W) := P.map fun t => (t.1, t.2.1, kappa W t.2.2)
  have hW1 : ∀ x : X, ∀ y1 : Y₁, ∑ y : Y₁ × Y₂, (if y.1 = y1 then W.trans x y else 0) =
      (reducedCh W).trans (kappa W x) y1 := fun x y1 => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y1]
    · simp only [↓reduceIte]; rw [reducedCh_trans_kappa]; rfl
    · intro y' _ hy'; refine Finset.sum_eq_zero fun y2 _ => by simp [hy']
    · simp
  have hQ_pmf : ∀ v k w y1, Q.pmf (v, k, (w, y1)) = PWVK.pmf (w, v, k) * (reducedCh W).trans k y1 := fun v k w y1 => by
    simp only [Q, PWVK, ProbDist.map, J, DMC.joint, dmcPrecomp]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : (t.1, t.2.1, kappa W t.2.2) = (w, v, k)
    · have htk : kappa W t.2.2 = k := (Prod.mk.inj (Prod.mk.inj ht).2).2
      have htw : t.1 = w := (Prod.mk.inj ht).1
      have htv : t.2.1 = v := (Prod.mk.inj (Prod.mk.inj ht).2).1
      simp only [ht, ↓reduceIte, ← htk, ← hW1 t.2.2 y1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by by_cases hy : y.1 = y1 <;> simp [htw, htv, htk, hy]
    · simp only [ht, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hc : (t.2.1, kappa W t.2.2, (t.1, y.1)) = (v, k, (w, y1))
      · simp only [Prod.mk.injEq] at hc
        exact (ht (Prod.ext hc.2.2.1 (Prod.ext hc.1 hc.2.1))).elim
      · simp [hc]
  have hQ_ky : ∀ k w y1, (Q.map fun t => (t.2.1, t.2.2)).pmf (k, (w, y1)) =
      (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k) * (reducedCh W).trans k y1 := fun k w y1 => by
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ v : V, ∑ kw : RowClass W × (W₀ × Y₁),
        (if (kw.1, kw.2) = (k, (w, y1)) then Q.pmf (v, kw) else 0) =
        PWVK.pmf (w, v, k) * (reducedCh W).trans k y1 := fun v => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single (w, y1)]; · simp [hQ_pmf]
        · intro wy _ hwy; simp [hwy]
        · simp
      · intro k' _ hk'; refine Finset.sum_eq_zero fun wy _ => by simp [hk']
      · simp
    dsimp only; rw [Finset.sum_congr rfl fun v _ => by convert h1 v]; rw [← Finset.sum_mul]; congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single k]; · simp
      · intro k' _ hk'; simp [hk']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun vk _ => by simp [hw']
    · simp
  have hcross : ∀ w v k k',
      PWVK.pmf (w, v, k) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k') =
      PWVK.pmf (w, v, k') * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k) := fun w v k k' => by
    have hle_wk : ∀ k0, PWVK.pmf (w, v, k0) ≤ (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k0) := fun k0 => by
      simp only [ProbDist.map]
      have h1 : PWVK.pmf (w, v, k0) =
          (if ((w, v, k0).1, (w, v, k0).2.2) = (w, k0) then PWVK.pmf (w, v, k0) else 0) := by simp
      rw [h1]
      convert Finset.single_le_sum
        (f := fun t : W₀ × V × RowClass W => if (t.1, t.2.2) = (w, k0) then PWVK.pmf t else 0)
        (fun t _ => by split_ifs; exact PWVK.nonneg t; exact le_rfl)
        (Finset.mem_univ (w, v, k0)) using 1
      exact Finset.sum_congr rfl fun _ _ => by congr 1
    by_cases hk : (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k) = 0
    · have h0 : PWVK.pmf (w, v, k) = 0 := by linarith [hle_wk k, PWVK.nonneg (w, v, k)]
      simp [hk, h0]
    · by_cases hk' : (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k') = 0
      · have h0' : PWVK.pmf (w, v, k') = 0 := by linarith [hle_wk k', PWVK.nonneg (w, v, k')]
        simp [hk', h0']
      · have hpos_k : 0 < (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k) :=
          lt_of_le_of_ne ((PWVK.map _).nonneg _) (Ne.symm hk)
        obtain ⟨y1, hAk, hAk'⟩ := hshared k k'
        have hQwy_pos : 0 < (Q.map fun t => t.2.2).pmf (w, y1) := by
          have hle : (Q.map fun t => (t.2.1, t.2.2)).pmf (k, (w, y1)) ≤ (Q.map fun t => t.2.2).pmf (w, y1) := by
            simp only [ProbDist.map]
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact (h2 (congr_arg Prod.snd h1)).elim
            · exact Q.nonneg t
            · exact le_rfl
          rw [hQ_ky] at hle
          exact lt_of_lt_of_le (mul_pos hpos_k hAk) hle
        have hmul : ∀ k0, 0 < (reducedCh W).trans k0 y1 →
            PWVK.pmf (w, v, k0) * (Q.map fun t => t.2.2).pmf (w, y1) =
            (Q.map fun t => (t.1, t.2.2)).pmf (v, (w, y1)) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k0) := fun k0 hAk0 => by
          have heq := congr_fun (congr_arg ProbDist.pmf hQ_indep) (v, k0, (w, y1))
          simp only [condIndepDist, ne_of_gt hQwy_pos, ↓reduceIte] at heq
          have h1 := (eq_div_iff (ne_of_gt hQwy_pos)).1 heq
          rw [hQ_pmf, hQ_ky] at h1
          have h2 : (PWVK.pmf (w, v, k0) * (Q.map fun t => t.2.2).pmf (w, y1)) * (reducedCh W).trans k0 y1 =
              ((Q.map fun t => (t.1, t.2.2)).pmf (v, (w, y1)) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k0)) *
                (reducedCh W).trans k0 y1 := by linarith
          exact mul_right_cancel₀ (ne_of_gt hAk0) h2
        have h1 := hmul k hAk
        have h2 := hmul k' hAk'
        have h3 : (PWVK.pmf (w, v, k) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k')) * (Q.map fun t => t.2.2).pmf (w, y1) =
            (PWVK.pmf (w, v, k') * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k)) * (Q.map fun t => t.2.2).pmf (w, y1) := by
          calc (PWVK.pmf (w, v, k) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k')) * (Q.map fun t => t.2.2).pmf (w, y1)
              = (PWVK.pmf (w, v, k) * (Q.map fun t => t.2.2).pmf (w, y1)) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k') := by ring
            _ = ((Q.map fun t => (t.1, t.2.2)).pmf (v, (w, y1)) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k)) *
                  (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k') := by rw [h1]
            _ = ((Q.map fun t => (t.1, t.2.2)).pmf (v, (w, y1)) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k')) *
                  (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k) := by ring
            _ = (PWVK.pmf (w, v, k') * (Q.map fun t => t.2.2).pmf (w, y1)) * (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k) := by rw [h2]
            _ = _ := by ring
        exact mul_right_cancel₀ (ne_of_gt hQwy_pos) h3
  have hmap_eq : P.map (fun t => (t.2.1, kappa W t.2.2, t.1)) = PWVK.map (fun t => (t.2.1, t.2.2, t.1)) := by
    dsimp only [PWVK]; rw [map_comp_eq]; rfl
  rw [hmap_eq]
  refine condMutualInfo_eq_zero_of_mul_env _ fun v k w => ?_
  have h1 : (PWVK.map fun t => (t.2.1, t.2.2, t.1)).pmf (v, k, w) = PWVK.pmf (w, v, k) := by
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single k]; · simp
        · intro k' _ hk'; simp [hk']
        · simp
      · intro v' _ hv'; refine Finset.sum_eq_zero fun k' _ => by simp [hv']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun vk _ => by simp [hw']
    · simp
  have h2 : ((PWVK.map fun t => (t.2.1, t.2.2, t.1)).map fun t => t.2.2).pmf w =
      ∑ k' : RowClass W, (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k') := by
    rw [map_comp_eq]; simp only [Function.comp_def, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.2.2]
    · by_cases hw : t.1 = w <;> simp [hw]
    · intro k' _ hk'; by_cases hc : (t.1, t.2.2) = (w, k')
      · simp only [Prod.mk.injEq] at hc; exact (hk' hc.2.symm).elim
      · simp [hc]
    · simp
  have h3 : ((PWVK.map fun t => (t.2.1, t.2.2, t.1)).map fun t => (t.1, t.2.2)).pmf (v, w) =
      ∑ k' : RowClass W, PWVK.pmf (w, v, k') := by
    rw [map_comp_eq]; simp only [Function.comp_def, ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'; refine Finset.sum_eq_zero fun k' _ => by simp [hv']
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun vk _ => by simp [hw']
    · simp
  have h4 : ((PWVK.map fun t => (t.2.1, t.2.2, t.1)).map fun t => (t.2.1, t.2.2)).pmf (k, w) =
      (PWVK.map fun t => (t.1, t.2.2)).pmf (w, k) := by
    rw [map_comp_eq]; simp only [Function.comp_def, ProbDist.map]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : t.2.2 = k ∧ t.1 = w
    · simp [hc.1, hc.2]
    · have h' : ¬ (t.1 = w ∧ t.2.2 = k) := fun h => hc ⟨h.2, h.1⟩
      simp only [Prod.mk.injEq, hc, h', ↓reduceIte]
  rw [h1, h2, h3, h4, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k' _ => hcross w v k k'

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
