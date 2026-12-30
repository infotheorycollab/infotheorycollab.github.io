import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3b1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RmBoundedMono
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import Lean.Util.CollectAxioms

/-!
# Theorem 4 (Part 3b): Upper Endpoint in `RmBounded P 3 (2|X|+2)` and Binary-`X` Exactness

Completes the proof of **Theorem 4 (`thm:two-erasure`)**:
1. `two_erasure_upper_endpoint_Rm3`: For arbitrary finite `X`, the upper endpoint of `g_Y`
   at any feasible erasure profile is attained in `RmBounded P 3 (2 * Fintype.card X + 2)`.
2. `two_erasure_binary_exact`: For binary `X`, `Y_0 = E_a(X)`, `Y_1 = E_b(X)`, `Y_2 = W(X)`,
   `kSourceRegion P = convexHull ℝ (RmBounded P 3 6)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Helper: given any `NestedChain P s` with `I(U_r; X) = τ r` (strictly increasing, `τ 0 = 0`, `τ (s+1) = H(X)`)
    and `c r = C(τ r)` where `C` is nondecreasing, 1-Lipschitz, `C 0 = 0`, we have `C_chain.FeasibleCosts c`
    and exact formulas for the coordinates of `C_chain.tuple c` on two-erasure + arbitrary `W` sources! -/
private lemma two_erasure_chain_eval {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P : ProbDist (X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j)))
    (hPX : P.fst = PX)
    (hP0 : P.map (fun t => (t.1, (t.2 0 : Option X))) = jointOfChannel PX (erasureChannelGen a ha0 ha1))
    (hP1 : P.map (fun t => (t.1, (t.2 1 : Option X))) = jointOfChannel PX (erasureChannelGen b hb0 hb1))
    (hP2 : P.map (fun t => (t.1, (t.2 2 : Y))) = jointOfChannel PX W)
    {s : ℕ} (C : NestedChain P s) (τ : Fin (s + 2) → ℝ)
    (hτ0 : τ 0 = 0) (hτL : τ (Fin.last (s + 1)) = shannonEntropy PX) (hτ_inc : StrictMono τ)
    (hIX : ∀ r : Fin (s + 2), mutualInfo (C.joint.map (fun t => (C.stageVal r t, t.2.1))) = τ r)
    (Cfun : ℝ → ℝ) (hC0 : Cfun 0 = 0)
    (hClip : ∀ t₁ t₂, t₁ ≤ t₂ → 0 ≤ Cfun t₂ - Cfun t₁ ∧ Cfun t₂ - Cfun t₁ ≤ t₂ - t₁) :
    let c : Fin (s + 2) → ℝ := fun r => Cfun (τ r)
    C.FeasibleCosts c ∧
    C.tuple c 0 = Cfun (shannonEntropy PX) ∧
    (∀ (j : Fin 2) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      (if j = 0 then q = a else q = b) →
      C.tuple c (Fin.succ ⟨j.1, by omega⟩) =
        sourceHY P ⟨j.1, by omega⟩ -
        (Finset.univ.sup' Finset.univ_nonempty fun r : Fin (s + 2) => q * τ r - Cfun (τ r))) ∧
    (∀ r : Fin (s + 2),
      C.tuple c 3 ≤ sourceHY P 2 -
        (mutualInfo (C.joint.map (fun t => (C.stageVal r t, (t.2.2 2 : Y)))) - Cfun (τ r))) ∧
    (∀ M : ℝ, (∀ r : Fin (s + 2),
      mutualInfo (C.joint.map (fun t => (C.stageVal r t, (t.2.2 2 : Y)))) - Cfun (τ r) ≤ M) →
      sourceHY P 2 - M ≤ C.tuple c 3) := by
  classical
  intro c
  -- Step 1: C.stageStepInfo r = τ r.succ - τ r.castSucc (by Markovity of NestedChain!)
  have hstep : ∀ r : Fin (s + 1), C.stageStepInfo r = τ r.succ - τ r.castSucc := by
    intro r
    have h1 : ∀ k : Fin (s + 2),
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal k t))) = shannonEntropy PX - τ k := fun k => by
      have hk := hIX k
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hk
      have hsw : (C.joint.map (fun t => (C.stageVal k t, t.2.1))).map Prod.swap =
          C.joint.map (fun t => (t.2.1, C.stageVal k t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (C.joint.map (fun t => (t.2.1, C.stageVal k t))).fst = PX := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have := congrArg (fun d => d.map Prod.fst) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.trans ((fst_eq_map _).symm.trans hPX)
      rw [hsw, hfst] at hk; linarith
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    have hdrop : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal r.succ t, C.stageVal r.castSucc t)))) =
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal r.succ t))) := by
      -- For r = 0: stageVal 0 is Unit; for r = s: stageVal (s+1) is X; for 0 < r < s: C.markovStep r!
      by_cases hr0 : r.1 = 0
      · have e0 : C.stageType r.castSucc ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp [Fin.val_castSucc, hr0])
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, (C.stageVal r.succ t, C.stageVal r.castSucc t))))
          (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) e0).trans (Equiv.prodPUnit _))
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]; rfl
      · by_cases hrs : r.1 = s
        · apply le_antisymm
          · have hle := InfoTheory.Bridge.condEntropy_le_map_right
              (C.joint.map (fun t => (t.2.1, (C.stageVal r.succ t, C.stageVal r.castSucc t)))) Prod.fst
            rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
          · have hX : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal r.succ t))) = 0 := by
              let eX : C.stageType r.succ ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp [Fin.val_succ, hrs])
              have hvalX : ∀ t, eX (C.stageVal r.succ t) = t.2.1 := fun t => by
                have hsc0 : r.succ.1 ≠ 0 := by simp [Fin.val_succ]
                have hnotle : ¬(r.succ.1 ≤ s) := by simp [Fin.val_succ, hrs]
                apply eq_of_heq; dsimp only [eX, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
                unfold NestedChain.stageVal; rw [dif_neg hsc0]; dsimp only [eq_mpr_eq_cast, id_eq]
                refine (cast_heq _ _).trans ?_; split_ifs with h1
                · exfalso; exact hnotle h1
                · exact cast_heq _ _
              have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal r.succ t))) (Equiv.refl _) eX
              rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
              have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C.stageVal r.succ t)) =
                  PX.map (fun x => (x, x)) := by
                have h1 : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C.stageVal r.succ t)) =
                    ((C.joint.map Prod.snd).map Prod.fst).map (fun x => (x, x)) := by
                  rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
                  congr 1; funext t; exact Prod.ext rfl (hvalX t)
                rw [h1, C.margXY, ← fst_eq_map, hPX]
              rw [hm]; exact condEntropy_self_eq_zero PX
            rw [hX]; exact condEntropy_nonneg _
        · -- 1 ≤ r.1 < s: U_{r-1} - U_r - X from C.markovStep ⟨r.1, by omega⟩!
          have hMS0 : condMutualInfo (C.joint.map (fun t =>
              (C.stageVal r.castSucc t, t.2.1, C.stageVal r.succ t))) = 0 := by
            have hcs0 : r.castSucc.1 ≠ 0 := by rw [Fin.val_castSucc]; exact hr0
            have hcs_le : r.castSucc.1 ≤ s := by simp [Fin.val_castSucc]; omega
            have hsc0 : r.succ.1 ≠ 0 := by simp [Fin.val_succ]
            have hsc_le : r.succ.1 ≤ s := by simp [Fin.val_succ]; omega
            let ePrev : C.stageType r.castSucc ≃ C.U ⟨r.1 - 1, by omega⟩ :=
              Equiv.cast (by unfold NestedChain.stageType; rw [dif_neg hcs0, dif_pos hcs_le]; congr 1)
            let eCurr : C.stageType r.succ ≃ C.U ⟨r.1, by omega⟩ :=
              Equiv.cast (by unfold NestedChain.stageType; rw [dif_neg hsc0, dif_pos hsc_le]; congr 1)
            have hvPrev : ∀ t, ePrev (C.stageVal r.castSucc t) = t.1 ⟨r.1 - 1, by omega⟩ := fun t => by
              apply eq_of_heq; dsimp only [ePrev, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
              unfold NestedChain.stageVal; rw [dif_neg hcs0]; dsimp only [eq_mpr_eq_cast, id_eq]
              refine (cast_heq _ _).trans ?_; split_ifs with h1
              · refine (cast_heq _ _).trans ?_
                have hidx : (⟨r.castSucc.1 - 1, by omega⟩ : Fin s) = ⟨r.1 - 1, by omega⟩ := by ext; simp [Fin.val_castSucc]
                rw [hidx]
              · exfalso; exact h1 hcs_le
            have hvCurr : ∀ t, eCurr (C.stageVal r.succ t) = t.1 ⟨r.1, by omega⟩ := fun t => by
              apply eq_of_heq; dsimp only [eCurr, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
              unfold NestedChain.stageVal; rw [dif_neg hsc0]; dsimp only [eq_mpr_eq_cast, id_eq]
              refine (cast_heq _ _).trans ?_; split_ifs with h1
              · refine (cast_heq _ _).trans ?_
                have hidx : (⟨r.succ.1 - 1, by omega⟩ : Fin s) = ⟨r.1, by omega⟩ := by ext; simp [Fin.val_succ]
                rw [hidx]
              · exfalso; exact h1 hsc_le
            have hM1 := C.markovStep ⟨r.1, by omega⟩
            unfold IsMarkovChain at hM1
            have hle1 := condMutualInfo_map_fst_le'
              ((C.joint.map (fun t => ((fun k : {k : Fin s // k.1 < r.1} => t.1 k.1), t.1 ⟨r.1, by omega⟩,
                ((fun k : {k : Fin s // r.1 < k.1} => t.1 k.1), t.2.1)))).map (fun t => (t.1, t.2.2, t.2.1)))
              (fun f => ePrev.symm (f ⟨⟨r.1 - 1, by omega⟩, by dsimp; omega⟩))
            have hle2 := condMutualInfo_map_snd_le'
              (((C.joint.map (fun t => ((fun k : {k : Fin s // k.1 < r.1} => t.1 k.1), t.1 ⟨r.1, by omega⟩,
                ((fun k : {k : Fin s // r.1 < k.1} => t.1 k.1), t.2.1)))).map (fun t => (t.1, t.2.2, t.2.1))).map
                (fun t => (ePrev.symm (t.1 ⟨⟨r.1 - 1, by omega⟩, by dsimp; omega⟩), t.2.1, t.2.2)))
              Prod.snd
            have heq : C.joint.map (fun t => (C.stageVal r.castSucc t, t.2.1, C.stageVal r.succ t)) =
                ((((C.joint.map (fun t => ((fun k : {k : Fin s // k.1 < r.1} => t.1 k.1), t.1 ⟨r.1, by omega⟩,
                  ((fun k : {k : Fin s // r.1 < k.1} => t.1 k.1), t.2.1)))).map (fun t => (t.1, t.2.2, t.2.1))).map
                  (fun t => (ePrev.symm (t.1 ⟨⟨r.1 - 1, by omega⟩, by dsimp; omega⟩), t.2.1, t.2.2))).map
                  (fun t => (t.1, t.2.1.2, t.2.2))).map
                  (fun t => (t.1, t.2.1, eCurr.symm t.2.2)) := by
              rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
                InfoTheory.Bridge.map_comp_eq]
              congr 1; funext t; refine Prod.ext ?_ (Prod.ext rfl ?_)
              · exact (ePrev.symm_apply_apply _).symm.trans (congrArg ePrev.symm (hvPrev t))
              · exact (eCurr.symm_apply_apply _).symm.trans (congrArg eCurr.symm (hvCurr t))
            rw [heq]
            have hbi : ∀ {α β γ₁ γ₂ : Type} [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂]
                (D : ProbDist (α × β × γ₁)) (e : γ₁ ≃ γ₂),
                condMutualInfo (D.map (fun t => (t.1, t.2.1, e t.2.2))) = condMutualInfo D := fun D e => by
              rw [condMutualInfo_eq_condEntropy_sub', condMutualInfo_eq_condEntropy_sub',
                InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
              have ha := condEntropy_map_prodCongr (D.map (fun t => (t.1, t.2.2))) (Equiv.refl _) e
              have hb := condEntropy_map_prodCongr (D.map (fun t => (t.1, (t.2.1, t.2.2)))) (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) e)
              rw [InfoTheory.Bridge.map_comp_eq] at ha hb
              exact congrArg₂ (· - ·) ha hb
            rw [hbi]
            apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
            linarith
          rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
            InfoTheory.Bridge.map_comp_eq] at hMS0
          have hMS0' : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal r.succ t))) -
              condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal r.castSucc t, C.stageVal r.succ t)))) = 0 := hMS0
          have hcomm := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, (C.stageVal r.castSucc t, C.stageVal r.succ t))))
            (Equiv.refl _) (Equiv.prodComm _ _)
          rw [InfoTheory.Bridge.map_comp_eq] at hcomm
          have hcomm' : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal r.succ t, C.stageVal r.castSucc t)))) =
              condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal r.castSucc t, C.stageVal r.succ t)))) := hcomm
          linarith
    have h1' : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal r.castSucc t))) -
        condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal r.succ t, C.stageVal r.castSucc t)))) =
        τ r.succ - τ r.castSucc := by rw [hdrop, h1 r.castSucc, h1 r.succ]; ring
    exact h1'
  -- Helper: I(U_r; Y_j) = q * τ r for erasure channels j ∈ {0, 1}!
  have hI_eras : ∀ (j : Fin 2) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      (if j = 0 then q = a else q = b) →
      ∀ r : Fin (s + 2),
        condEntropy (C.joint.map (fun t => (t.2.2 ⟨j.1, by omega⟩, C.stageVal r t))) =
        sourceHY P ⟨j.1, by omega⟩ - q * τ r := by
    intro j q hq0 hq1 hqeq r
    have hmap : C.joint.map (fun t => (t.1, t.2.1, t.2.2)) = C.joint := map_id_eq C.joint
    have hMY : IsMarkovChain C.joint := by rw [← hmap]; exact C.markovY
    obtain ⟨Qall, hQall⟩ := exists_channel_of_markov P C.joint C.margXY hMY
    haveI : Nonempty (X × (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l)) := probDist_nonempty P
    let y₀ : ∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l :=
      (Classical.arbitrary (X × (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l))).2
    let Qr : Channel X (C.stageType r) := fun x => (Qall x).map (fun u => C.stageVal r (u, x, y₀))
    have hstage_indep : ∀ u x ys, C.stageVal r (u, x, ys) = C.stageVal r (u, x, y₀) := fun u x ys => by
      unfold NestedChain.stageVal; split_ifs <;> rfl
    have hI_gen : ∀ (getE : (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l) → Option X),
        P.map (fun t => (t.1, getE t.2)) = jointOfChannel PX (erasureChannelGen q hq0 hq1) →
        condEntropy (C.joint.map (fun t => (getE t.2.2, C.stageVal r t))) =
          shannonEntropy (P.map (fun t => getE t.2)) - q * τ r := fun getE hPj => by
      have hJ_eq : C.joint.map (fun t => (C.stageVal r t, t.2.1, getE t.2.2)) =
          coupleAux (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Qr := by
        rw [← hQall]; apply ProbDist.ext_pmf; funext ⟨ur, x, o⟩
        dsimp only [ProbDist.map, coupleAux]
        have hpmf_j := congrArg (fun d => d.pmf (x, o)) hPj
        dsimp only [ProbDist.map] at hpmf_j
        rw [← hpmf_j]
        trans (∑ ys : ∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l,
            if (x, getE ys) = (x, o) then P.pmf (x, ys) else 0) * (Qr x).pmf ur
        · rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => ?_
            by_cases ho : getE ys = o
            · rw [if_pos (show (x, getE ys) = (x, o) from Prod.ext rfl ho)]; dsimp only [Qr, ProbDist.map]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hstage := hstage_indep u x ys
              by_cases hu : C.stageVal r (u, x, y₀) = ur
              · have hkey : (C.stageVal r (u, x, ys), x, getE ys) = (ur, x, o) :=
                  Prod.ext (hstage.trans hu) (Prod.ext rfl ho)
                rw [if_pos hkey, if_pos hu]
              · rw [if_neg (fun h => hu (hstage.symm.trans (Prod.mk.inj h).1)), if_neg hu, mul_zero]
            · rw [if_neg (fun h => ho (Prod.mk.inj h).2), zero_mul]
              exact Finset.sum_eq_zero fun u _ => by rw [if_neg (fun h => ho (Prod.mk.inj (Prod.mk.inj h).2).2)]
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · congr 1; symm
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun ys _ => by by_cases h : (x, getE ys) = (x, o) <;> simp [h]
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hmi_er := mutualInfo_erasure_channel PX Qr q hq0 hq1
      dsimp only [] at hmi_er
      have hUY : (coupleAux (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Qr).map (fun t => (t.1, t.2.2)) =
          C.joint.map (fun t => (C.stageVal r t, getE t.2.2)) := by
        rw [← hJ_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      have hUX : (coupleAux (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Qr).map (fun t => (t.1, t.2.1)) =
          C.joint.map (fun t => (C.stageVal r t, t.2.1)) := by
        rw [← hJ_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hUY, hUX, hIX r, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hmi_er
      have hsw : (C.joint.map (fun t => (C.stageVal r t, getE t.2.2))).map Prod.swap =
          C.joint.map (fun t => (getE t.2.2, C.stageVal r t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (C.joint.map (fun t => (getE t.2.2, C.stageVal r t))).fst =
          P.map (fun t => getE t.2) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l) => getE t.2)) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      rw [hsw, hfst] at hmi_er; linarith
    fin_cases j
    · simp only [↓reduceIte] at hqeq; subst hqeq
      exact hI_gen (fun ys => ys 0) hP0
    · simp only [Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, ↓reduceIte] at hqeq; subst hqeq
      exact hI_gen (fun ys => ys 1) hP1
  refine ⟨⟨by dsimp [c]; rw [hτ0, hC0], fun r => ?_⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [c]; rw [hstep r]
    exact hClip (τ r.castSucc) (τ r.succ) (hτ_inc Fin.castSucc_lt_succ).le
  · change c (Fin.last (s + 1)) = Cfun (shannonEntropy PX)
    dsimp only [c]; rw [hτL]
  · intro j q hq0 hq1 hqeq
    unfold NestedChain.tuple; simp only [Fin.cases_succ]
    have hall : ∀ r : Fin (s + 2),
        condEntropy (C.joint.map (fun t => (t.2.2 ⟨j.1, by omega⟩, C.stageVal r t))) + c r =
        sourceHY P ⟨j.1, by omega⟩ - (q * τ r - Cfun (τ r)) := fun r => by
      rw [hI_eras j q hq0 hq1 hqeq r]; dsimp only [c]; ring
    apply le_antisymm
    · obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun r : Fin (s + 2) => q * τ r - Cfun (τ r))
      rw [hr]; exact le_trans (Finset.inf'_le _ (Finset.mem_univ r)) (le_of_eq (hall r))
    · rw [Finset.le_inf'_iff]; intro r _; rw [hall r]
      have hle := Finset.le_sup' (fun r : Fin (s + 2) => q * τ r - Cfun (τ r)) (Finset.mem_univ r)
      linarith
  · intro r
    let getY : (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l) → Y := fun ys => ys 2
    change (Finset.univ.inf' Finset.univ_nonempty fun k : Fin (s + 2) =>
      condEntropy (C.joint.map (fun t => (getY t.2.2, C.stageVal k t))) + c k) ≤ _
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ r)) (le_of_eq ?_)
    have hmi := (mutualInfo_comm' (C.joint.map (fun t => (C.stageVal r t, getY t.2.2)))).trans
      (mutualInfo_eq_shannon_sub_cond' _)
    have hsw : (C.joint.map (fun t => (C.stageVal r t, getY t.2.2))).map Prod.swap =
        C.joint.map (fun t => (getY t.2.2, C.stageVal r t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : (C.joint.map (fun t => (getY t.2.2, C.stageVal r t))).fst = P.map (fun t => getY t.2) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l) => getY t.2)) C.margXY
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
    rw [hsw, hfst] at hmi; dsimp only [c]
    change mutualInfo (C.joint.map (fun t => (C.stageVal r t, (t.2.2 2 : Y)))) =
      sourceHY P 2 - condEntropy (C.joint.map (fun t => (getY t.2.2, C.stageVal r t))) at hmi
    linarith
  · intro M hM
    let getY : (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l) → Y := fun ys => ys 2
    change _ ≤ Finset.univ.inf' Finset.univ_nonempty fun k : Fin (s + 2) =>
      condEntropy (C.joint.map (fun t => (getY t.2.2, C.stageVal k t))) + c k
    rw [Finset.le_inf'_iff]; intro r _
    have hmi := (mutualInfo_comm' (C.joint.map (fun t => (C.stageVal r t, getY t.2.2)))).trans
      (mutualInfo_eq_shannon_sub_cond' _)
    have hsw : (C.joint.map (fun t => (C.stageVal r t, getY t.2.2))).map Prod.swap =
        C.joint.map (fun t => (getY t.2.2, C.stageVal r t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : (C.joint.map (fun t => (getY t.2.2, C.stageVal r t))).fst = P.map (fun t => getY t.2) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l) => getY t.2)) C.margXY
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
    rw [hsw, hfst] at hmi; dsimp only [c]
    change mutualInfo (C.joint.map (fun t => (C.stageVal r t, (t.2.2 2 : Y)))) =
      sourceHY P 2 - condEntropy (C.joint.map (fun t => (getY t.2.2, C.stageVal r t))) at hmi
    linarith [hM r]

/-- **Theorem 4 (`thm:two-erasure`, upper endpoint for arbitrary finite `X`)**:
    For any finite `X, Y`, four-source `P` with `Y_0 = E_a(X)`, `Y_1 = E_b(X)`, `Y_2 = W(X)`,
    and any finite-blocklength encoder `f : X^n → Fin K` (`n ≥ 1`), the upper endpoint
    `(v_X, v_{E_a}, v_{E_b}, H(Y) - max_K(u - C(t)))` lies in `RmBounded P 3 (2 * |X| + 2)`
    and satisfies `v_Y^{\mathrm{upper}} ≤ v_Y`. -/
theorem two_erasure_upper_endpoint_Rm3 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P : ProbDist (X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j)))
    (hPX : P.fst = PX)
    (hP0 : P.map (fun t => (t.1, (t.2 0 : Option X))) = jointOfChannel PX (erasureChannelGen a ha0 ha1))
    (hP1 : P.map (fun t => (t.1, (t.2 1 : Option X))) = jointOfChannel PX (erasureChannelGen b hb0 hb1))
    (hP2 : P.map (fun t => (t.1, (t.2 2 : Y))) = jointOfChannel PX W)
    {n K : ℕ} (hn : 1 ≤ n) (f : (Fin n → X) → Fin K) :
    let v := kSourceTuple P n K f
    ∃ v_up ∈ RmBounded P 3 (2 * Fintype.card X + 2),
      v_up 0 = v 0 ∧ v_up 1 = v 1 ∧ v_up 2 = v 2 ∧ v_up 3 ≤ v 3 := by
  classical
  intro v
  let L := shannonEntropy PX
  let G := erasureProfile PX n K f
  let Cfun := erasureConj PX n K f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hG0, hG1, _, _⟩ := erasureProfile_properties PX hn f
  obtain ⟨hC0, hCL, hClip, hC_cont, hC_dual, hC_att⟩ := erasureConj_properties PX hn f
  -- Connect v coordinates to G(1), G(a), G(b), g_Y!
  have hv0 : v 0 = L - G 1 := by
    have h0 : v 0 = condEntropy ((prodDist PX n).map (fun x => (x, f x))) / (n : ℝ) := by
      dsimp only [v, kSourceTuple]; simp only [Fin.cases_zero]
      congr 1; congr 1
      rw [← hPX, fst_eq_map, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
    linarith [hG1, h0]
  have hv1 : v 1 = sourceHY P 0 - G a := by
    have hmi := erasureProfile_eq_mutualInfo PX hn f a ha0 ha1
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hmi
    have hsw : ((prodDist (jointOfChannel PX (erasureChannelGen a ha0 ha1)) n).map
        (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap =
        (prodDist P n).map (fun z => (fun i => (z i).2 0, f (fun i => (z i).1))) := by
      rw [InfoTheory.Bridge.map_comp_eq, ← hP0, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : ((prodDist P n).map (fun z => (fun i => (z i).2 0, f (fun i => (z i).1)))).fst =
        prodDist (P.map (fun t => t.2 0)) n := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map]; rfl
    rw [hsw] at hmi
    have hmi' : (shannonEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 0, f (fun i => (z i).1)))).fst -
        condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 0, f (fun i => (z i).1))))) / (n : ℝ) = G a := hmi
    rw [hfst, shannonEntropy_prodDist, sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hmi'
    have hv1_def : v 1 = condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 0, f (fun i => (z i).1)))) / (n : ℝ) := by
      dsimp only [v, kSourceTuple]; rfl
    change sourceHY P 0 - _ = G a at hmi'; linarith
  have hv2 : v 2 = sourceHY P 1 - G b := by
    have hmi := erasureProfile_eq_mutualInfo PX hn f b hb0 hb1
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hmi
    have hsw : ((prodDist (jointOfChannel PX (erasureChannelGen b hb0 hb1)) n).map
        (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap =
        (prodDist P n).map (fun z => (fun i => (z i).2 1, f (fun i => (z i).1))) := by
      rw [InfoTheory.Bridge.map_comp_eq, ← hP1, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : ((prodDist P n).map (fun z => (fun i => (z i).2 1, f (fun i => (z i).1)))).fst =
        prodDist (P.map (fun t => t.2 1)) n := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map]; rfl
    rw [hsw] at hmi
    have hmi' : (shannonEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 1, f (fun i => (z i).1)))).fst -
        condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 1, f (fun i => (z i).1))))) / (n : ℝ) = G b := hmi
    rw [hfst, shannonEntropy_prodDist, sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hmi'
    have hv2_def : v 2 = condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 1, f (fun i => (z i).1)))) / (n : ℝ) := by
      dsimp only [v, kSourceTuple]; rfl
    change sourceHY P 1 - _ = G b at hmi'; linarith
  have hv3 : v 3 = sourceHY P 2 - mutualInfo ((prodDist (jointOfChannel PX W) n).map
      (fun z => (f (fun i => (z i).1), fun i => (z i).2))) / (n : ℝ) := by
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : ((prodDist (jointOfChannel PX W) n).map
        (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap =
        (prodDist P n).map (fun z => (fun i => (z i).2 2, f (fun i => (z i).1))) := by
      rw [InfoTheory.Bridge.map_comp_eq, ← hP2, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : ((prodDist P n).map (fun z => (fun i => (z i).2 2, f (fun i => (z i).1)))).fst =
        prodDist (P.map (fun t => t.2 2)) n := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map]; rfl
    rw [hsw]
    change v 3 = sourceHY P 2 - (shannonEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 2, f (fun i => (z i).1)))).fst -
        condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 2, f (fun i => (z i).1))))) / (n : ℝ)
    rw [hfst, shannonEntropy_prodDist, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
    have hv3_def : v 3 = condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 2, f (fun i => (z i).1)))) / (n : ℝ) := by
      dsimp only [v, kSourceTuple]; rfl
    change _ = sourceHY P 2 - (sourceHY P 2 - _); linarith
  -- Degenerate case L = 0: X is deterministic, so G ≡ 0, Cfun 0 = 0, and v = (0, H(Y_0), H(Y_1), H(Y_2)) ∈ RmBounded P 0 1!
  by_cases hL0 : L = 0
  · have hC_zero : Cfun 0 = 0 := hC0
    have hG_all : ∀ q ∈ Set.Icc (0 : ℝ) 1, G q = 0 := fun q hq => by
      obtain ⟨t, ht, hqt⟩ := hC_att q hq
      have ht0 : t = 0 := le_antisymm (hL0 ▸ ht.2) ht.1
      rw [ht0, mul_zero, hC0, sub_zero] at hqt; exact hqt.symm
    have hbr := (two_erasure_converse_bracket PX W hn f).2
    have hsup0 : sSup { r : ℝ | ∃ p ∈ mutualInfoCurve PX W, r = p.2 - Cfun p.1 } = 0 := by
      apply le_antisymm
      · refine csSup_le ⟨0, ⟨(0, 0), zero_mem_mutualInfoCurve PX W, by simp [Cfun, hC0]⟩⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        have hbds := mutualInfoCurve_bounds PX W hp
        have hp1 : p.1 = 0 := le_antisymm (hL0 ▸ hbds.2.1) hbds.1
        have hp2 : p.2 = 0 := le_antisymm (by linarith [hbds.2.2.2.1, hp1]) hbds.2.2.1
        rw [hp1, hp2]; dsimp only [Cfun]; rw [hC0, sub_zero]
      · refine le_csSup ?_ ⟨(0, 0), zero_mem_mutualInfoCurve PX W, by simp [Cfun, hC0]⟩
        have hcmp := (mutualInfoCurve_isCompact PX W).image (continuous_snd.sub (hC_cont.comp continuous_fst))
        convert hcmp.bddAbove using 1; ext r; dsimp only [Cfun]; simp [eq_comm]
    change _ ≤ sSup { r : ℝ | ∃ p ∈ mutualInfoCurve PX W, r = p.2 - Cfun p.1 } at hbr
    rw [hsup0] at hbr
    -- Trivial 0-stage chain with c = 0 gives (0, H(Y_0), H(Y_1), H(Y_2))!
    let joint0 : ProbDist ((∀ _ : Fin 0, Unit) × X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j)) :=
      P.map (fun xy => (Fin.elim0, xy))
    let C0 : NestedChain P 0 :=
      { U := fun _ => Unit, instFin := fun _ => inferInstance, joint := joint0
        margXY := by dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq]; exact map_id_eq P
        markovY := by
          unfold IsMarkovChain
          haveI : Subsingleton (∀ _ : Fin 0, Unit) := inferInstance
          rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have hz : ∀ {β : Type} [Fintype β] (D : ProbDist ((∀ _ : Fin 0, Unit) × β)), condEntropy D = 0 := fun D => by
            apply le_antisymm _ (condEntropy_nonneg D)
            calc condEntropy D ≤ shannonEntropy D.fst := condEntropy_le_shannonEntropy D
              _ ≤ log2 (Fintype.card (∀ _ : Fin 0, Unit) : ℝ) := shannonEntropy_le_log2_card _
              _ = 0 := by simp [log2]
          rw [hz, hz, sub_self]
        markovStep := fun r => Fin.elim0 r }
    have hmem0 : C0.tuple (fun _ => 0) ∈ RmBounded P 0 (2 * Fintype.card X + 2) :=
      ⟨C0, fun _ => 0, fun r => Fin.elim0 r,
        ⟨rfl, fun s => ⟨by simp, by simp [NestedChain.stageStepInfo, InfoTheory.Bridge.condMutualInfo_nonneg]⟩⟩, rfl⟩
    have hmem3 : C0.tuple (fun _ => 0) ∈ RmBounded P 3 (2 * Fintype.card X + 2) :=
      RmBounded_mono_stages P (by omega) (by omega) hmem0
    have hY_eq : ∀ j : Fin 3, C0.tuple (fun _ => 0) (Fin.succ j) = sourceHY P j := fun j => by
      change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 2 =>
        condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal s t))) + 0) = sourceHY P j
      have hall : ∀ s : Fin 2, condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal s t))) + 0 = sourceHY P j := fun s => by
        rw [add_zero]; fin_cases s
        · change condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) = sourceHY P j
          let e0 : C0.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
          have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) (Equiv.refl _) e0
          rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
          rw [← h]; dsimp only [C0, joint0]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · change condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal (Fin.last 1) t))) = sourceHY P j
          let eX : C0.stageType (Fin.last 1) ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp [Fin.last])
          have hvalX0 : ∀ t, eX (C0.stageVal (Fin.last 1) t) = t.2.1 := fun t => by
            have hnotle : ¬((Fin.last 1 : Fin 2).1 ≤ 0) := by simp [Fin.last]
            apply eq_of_heq; dsimp only [eX, Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
            unfold NestedChain.stageVal; rw [dif_neg (by simp [Fin.last])]; dsimp only [eq_mpr_eq_cast, id_eq]
            refine (cast_heq _ _).trans ?_; split_ifs with h1
            · exfalso; exact hnotle h1
            · exact cast_heq _ _
          have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal (Fin.last 1) t))) (Equiv.refl _) eX
          rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
          have hm : C0.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 j, C0.stageVal (Fin.last 1) t)) =
              P.map (fun xy => (xy.2 j, xy.1)) := by
            have h1 : C0.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 j, C0.stageVal (Fin.last 1) t)) =
                C0.joint.map (fun t => (t.2.2 j, t.2.1)) := by
              congr 1
            have h2 := congrArg (fun d => d.map (fun xy : X × (∀ l : Fin 3, Fin3Out (Option X) (Option X) Y l) => (xy.2 j, xy.1))) C0.margXY
            rw [InfoTheory.Bridge.map_comp_eq] at h2
            exact h1.trans h2
          rw [hm]
          have hle := condEntropy_le_shannonEntropy (P.map (fun xy => (xy.2 j, xy.1)))
          have hge : sourceHY P j - L ≤ condEntropy (P.map (fun xy => (xy.2 j, xy.1))) := by
            have hmi_le : mutualInfo (P.map (fun xy => (xy.1, xy.2 j))) ≤ L := by
              rw [mutualInfo_eq_shannon_sub_cond']
              have hfst : (P.map (fun xy => (xy.1, xy.2 j))).fst = PX := by
                rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact (fst_eq_map P).symm.trans hPX
              rw [hfst]; linarith [condEntropy_nonneg (P.map (fun xy => (xy.1, xy.2 j)))]
            rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hmi_le
            have hsw : (P.map (fun xy => (xy.1, xy.2 j))).map Prod.swap = P.map (fun xy => (xy.2 j, xy.1)) := by
              rw [InfoTheory.Bridge.map_comp_eq]; rfl
            have hfst : (P.map (fun xy => (xy.2 j, xy.1))).fst = P.map (fun xy => xy.2 j) := by
              rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hsw, hfst] at hmi_le; change sourceHY P j - _ ≤ L at hmi_le; linarith
          have hfst : (P.map (fun xy => (xy.2 j, xy.1))).fst = P.map (fun xy => xy.2 j) := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hfst] at hle; change _ ≤ sourceHY P j at hle; linarith
      apply le_antisymm
      · exact le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (le_of_eq (hall 0))
      · rw [Finset.le_inf'_iff]; intro s _; exact le_of_eq (hall s).symm
    refine ⟨C0.tuple (fun _ => 0), hmem3, ?_, ?_, ?_, ?_⟩
    · change (0 : ℝ) = v 0; rw [hv0, hL0, hG_all 1 ⟨zero_le_one, le_rfl⟩, sub_zero]
    · change C0.tuple (fun _ => 0) (Fin.succ 0) = v 1; rw [hY_eq 0, hv1, hG_all a ⟨ha0, ha1⟩, sub_zero]
    · change C0.tuple (fun _ => 0) (Fin.succ 1) = v 2; rw [hY_eq 1, hv2, hG_all b ⟨hb0, hb1⟩, sub_zero]
    · change C0.tuple (fun _ => 0) (Fin.succ 2) ≤ v 3; rw [hY_eq 2, hv3]; linarith
  -- Non-degenerate case: 0 < L!
  have hL_pos : 0 < L := lt_of_le_of_ne (shannonEntropy_nonneg PX) (Ne.symm hL0)
  obtain ⟨ta, hta_mem, hta_eq⟩ := hC_att a ⟨ha0, ha1⟩
  obtain ⟨tb, htb_mem, htb_eq⟩ := hC_att b ⟨hb0, hb1⟩
  -- Maximize p.2 - Cfun p.1 on compact mutualInfoCurve PX W!
  have hK_ne : (mutualInfoCurve PX W).Nonempty := ⟨(0, 0), zero_mem_mutualInfoCurve PX W⟩
  obtain ⟨pstar, hpstar_mem, hpstar_max⟩ :=
    (mutualInfoCurve_isCompact PX W).exists_isMaxOn hK_ne (continuous_snd.sub (hC_cont.comp continuous_fst)).continuousOn
  have hpstar_bds := mutualInfoCurve_bounds PX W hpstar_mem
  obtain ⟨Qstar, hQstar⟩ := mutualInfoCurve_card_bound PX W hpstar_mem
  -- Sort {0, ta, tb, pstar.1, L} into 0 = τ_0 < ... < τ_{s+1} = L with s ≤ 3!
  obtain ⟨s, τ, hs_le, hτ0, hτL, hτ_inc, hτ_mem⟩ :=
    exists_sorted_grid hL_pos [ta, tb, pstar.1] (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hta_mem
      · exact htb_mem
      · exact ⟨hpstar_bds.1, hpstar_bds.2.1⟩)
  have hs3 : s ≤ 3 := by simpa using hs_le
  obtain ⟨ra, hra⟩ := hτ_mem ta (by simp)
  obtain ⟨rb, hrb⟩ := hτ_mem tb (by simp)
  obtain ⟨rstar, hrstar⟩ := hτ_mem pstar.1 (by simp)
  have htstar : τ rstar = mutualInfo ((coupleAux (jointOfChannel PX W) Qstar).map (fun t => (t.1, t.2.1))) :=
    hrstar.trans (Prod.mk.inj hQstar).1
  obtain ⟨C, hcard_C, hIX_C, hIY_rstar⟩ :=
    build_upper_chain PX W Qstar τ hτ0 hτL hτ_inc rstar htstar a b ha0 ha1 hb0 hb1 P hPX hP0 hP1 hP2
  obtain ⟨hfeas, htup0, htuper, htup3_le, _⟩ :=
    two_erasure_chain_eval PX W a b ha0 ha1 hb0 hb1 P hPX hP0 hP1 hP2 C τ hτ0 hτL hτ_inc hIX_C Cfun hC0 hClip
  let c : Fin (s + 2) → ℝ := fun r => Cfun (τ r)
  have hcard_le : ∀ r : Fin s, Fintype.card (C.U r) ≤ 2 * Fintype.card X + 2 := fun r => by
    have := hcard_C r; rw [Fintype.card_fin] at this; omega
  have hmem_s : C.tuple c ∈ RmBounded P s (2 * Fintype.card X + 2) := ⟨C, c, hcard_le, hfeas, rfl⟩
  have hmem_3 : C.tuple c ∈ RmBounded P 3 (2 * Fintype.card X + 2) :=
    RmBounded_mono_stages P hs3 (by omega) hmem_s
  refine ⟨C.tuple c, hmem_3, ?_, ?_, ?_, ?_⟩
  · change C.tuple (fun r => Cfun (τ r)) 0 = v 0; rw [htup0]; dsimp only [Cfun]; rw [hCL, hv0]
  · change C.tuple (fun r => Cfun (τ r)) (Fin.succ ⟨(0 : Fin 2).1, by omega⟩) = v 1
    rw [htuper 0 a ha0 ha1 (by simp), hv1]
    congr 1; apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro r _; exact hC_dual a ⟨ha0, ha1⟩ (τ r)
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun r : Fin (s + 2) => a * τ r - Cfun (τ r)) (Finset.mem_univ ra))
      rw [hra, hta_eq]
  · change C.tuple (fun r => Cfun (τ r)) (Fin.succ ⟨(1 : Fin 2).1, by omega⟩) = v 2
    rw [htuper 1 b hb0 hb1 (by simp), hv2]
    congr 1; apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro r _; exact hC_dual b ⟨hb0, hb1⟩ (τ r)
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun r : Fin (s + 2) => b * τ r - Cfun (τ r)) (Finset.mem_univ rb))
      rw [hrb, htb_eq]
  · have hbr := (two_erasure_converse_bracket PX W hn f).2
    have hsup_eq : sSup { r : ℝ | ∃ p ∈ mutualInfoCurve PX W, r = p.2 - Cfun p.1 } = pstar.2 - Cfun pstar.1 := by
      apply le_antisymm
      · refine csSup_le ⟨pstar.2 - Cfun pstar.1, ⟨pstar, hpstar_mem, rfl⟩⟩ ?_
        rintro _ ⟨p, hp, rfl⟩; exact isMaxOn_iff.mp hpstar_max p hp
      · refine le_csSup ?_ ⟨pstar, hpstar_mem, rfl⟩
        have hcmp := (mutualInfoCurve_isCompact PX W).image (continuous_snd.sub (hC_cont.comp continuous_fst))
        convert hcmp.bddAbove using 1; ext r; dsimp only [Cfun]; simp [eq_comm]
    change _ ≤ sSup { r : ℝ | ∃ p ∈ mutualInfoCurve PX W, r = p.2 - Cfun p.1 } at hbr
    rw [hsup_eq] at hbr
    have h3 := htup3_le rstar
    rw [hIY_rstar, hrstar, ← (Prod.mk.inj hQstar).2] at h3
    linarith [h3, hbr, hv3]

/-- Each feasible profile in the closed region attains its largest fourth gain
in the bounded three-stage region. The entropy coordinate is minimized because
the gain subtracts conditional entropy from the fixed output entropy. -/
theorem two_erasure_upper_endpoint_feasible {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P : ProbDist (X × (∀ j : Fin 3, Fin3Out (Option X) (Option X) Y j)))
    (hPX : P.fst = PX)
    (hP0 : P.map (fun t => (t.1, (t.2 0 : Option X))) = jointOfChannel PX (erasureChannelGen a ha0 ha1))
    (hP1 : P.map (fun t => (t.1, (t.2 1 : Option X))) = jointOfChannel PX (erasureChannelGen b hb0 hb1))
    (hP2 : P.map (fun t => (t.1, (t.2 2 : Y))) = jointOfChannel PX W)
    (v : Fin 4 → ℝ) (hv : v ∈ kSourceRegion P) :
    ∃ u ∈ RmBounded P 3 (2 * Fintype.card X + 2),
      u ∈ kSourceRegion P ∧ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧
      ∀ z ∈ kSourceRegion P, z 0 = v 0 → z 1 = v 1 → z 2 = v 2 → u 3 ≤ z 3 := by
  classical
  let B := RmBounded P 3 (2 * Fintype.card X + 2)
  have hB : IsCompact B := RmBounded_isCompact P 3 _ (by omega)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let D : Set (B × (Fin 4 → ℝ)) := {p |
    p.1.1 0 = p.2 0 ∧ p.1.1 1 = p.2 1 ∧ p.1.1 2 = p.2 2 ∧ p.1.1 3 ≤ p.2 3}
  have hcLeft (i : Fin 4) : Continuous (fun p : B × (Fin 4 → ℝ) => p.1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hcRight (i : Fin 4) : Continuous (fun p : B × (Fin 4 → ℝ) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hD : IsClosed D :=
    (isClosed_eq (hcLeft 0) (hcRight 0)).inter
      ((isClosed_eq (hcLeft 1) (hcRight 1)).inter
        ((isClosed_eq (hcLeft 2) (hcRight 2)).inter (isClosed_le (hcLeft 3) (hcRight 3))))
  have hclosed : IsClosed (Prod.snd '' D) := isClosedMap_snd_of_compactSpace _ hD
  have hfinite : kSourceSet P ⊆ Prod.snd '' D := by
    rintro _ ⟨n, K, f, hn, _, rfl⟩
    obtain ⟨u, hu, h0, h1, h2, h3⟩ :=
      two_erasure_upper_endpoint_Rm3 PX W a b ha0 ha1 hb0 hb1 P hPX hP0 hP1 hP2 hn f
    exact ⟨(⟨u, hu⟩, kSourceTuple P n K f), ⟨h0, h1, h2, h3⟩, rfl⟩
  have hdom (z : Fin 4 → ℝ) (hz : z ∈ kSourceRegion P) :
      ∃ u ∈ B, u 0 = z 0 ∧ u 1 = z 1 ∧ u 2 = z 2 ∧ u 3 ≤ z 3 := by
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := closure_minimal hfinite hclosed hz
    exact ⟨u.1, u.2, huw⟩
  let S : Set (Fin 4 → ℝ) := {u | u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2}
  have hS : IsClosed S :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply 1) continuous_const).inter
        (isClosed_eq (continuous_apply 2) continuous_const))
  have hne : (B ∩ S).Nonempty := by
    obtain ⟨u, hu, h0, h1, h2, _⟩ := hdom v hv
    exact ⟨u, hu, h0, h1, h2⟩
  obtain ⟨u, ⟨hu, h0, h1, h2⟩, hmin⟩ :=
    (hB.inter_right hS).exists_isMinOn hne (continuous_apply (3 : Fin 4)).continuousOn
  have huRegion : u ∈ kSourceRegion P := by
    obtain ⟨C, c, _, hfeas, rfl⟩ := hu
    exact RparStoch_clconv_subset_kSourceRegion P
      (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 3 ⟨C, c, hfeas, rfl⟩)))
  refine ⟨u, hu, huRegion, h0, h1, h2, ?_⟩
  intro z hz hz0 hz1 hz2
  obtain ⟨w, hw, hw0, hw1, hw2, hw3⟩ := hdom z hz
  have hwS : w ∈ S := ⟨hw0.trans hz0, hw1.trans hz1, hw2.trans hz2⟩
  exact (isMinOn_iff.mp hmin w ⟨hw, hwS⟩).trans hw3

/-- **Theorem 4 (`thm:two-erasure`, complete sixteen-orthant characterization for binary `X`)**:
    For binary `X = Bool`, `Y_0 = E_a(X)`, `Y_1 = E_b(X)` (`a, b ∈ [0, 1]`), and any finite
    channel `W : Channel Bool Y`,
    `kSourceRegion P = convexHull ℝ (RmBounded P 3 6)`. -/
theorem two_erasure_binary_exact {Y : Type} [Fintype Y]
    (PX : ProbDist Bool) (W : Channel Bool Y)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P : ProbDist (Bool × (∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j)))
    (hPX : P.fst = PX)
    (hP0 : P.map (fun t => (t.1, (t.2 0 : Option Bool))) = jointOfChannel PX (erasureChannelGen a ha0 ha1))
    (hP1 : P.map (fun t => (t.1, (t.2 1 : Option Bool))) = jointOfChannel PX (erasureChannelGen b hb0 hb1))
    (hP2 : P.map (fun t => (t.1, (t.2 2 : Y))) = jointOfChannel PX W) :
    kSourceRegion P = convexHull ℝ (RmBounded P 3 6) := by
  classical
  apply Set.Subset.antisymm
  · -- kSourceRegion P = closure (kSourceSet P) ⊆ convexHull ℝ (RmBounded P 3 6) (which is closed!)
    have hclosed : IsClosed (convexHull ℝ (RmBounded P 3 6)) :=
      (convexHull_RmBounded_isCompact P 3 6 (by norm_num)).isClosed
    unfold kSourceRegion
    refine closure_minimal ?_ hclosed
    rintro v ⟨n, K, f, hn, hK, rfl⟩
    set v := kSourceTuple P n K f
    have hcard6 : 2 * Fintype.card Bool + 2 = 6 := by simp
    obtain ⟨v_up, hv_up_mem, hv_up0, hv_up1, hv_up2, hv_up3⟩ :=
      two_erasure_upper_endpoint_Rm3 PX W a b ha0 ha1 hb0 hb1 P hPX hP0 hP1 hP2 hn f
    rw [hcard6] at hv_up_mem
    -- Handle degenerate PX (p = 0 or p = 1) where v_up = v!
    set p := PX.pmf true
    have hp0_nn : 0 ≤ p := PX.nonneg true
    have hp1_le : p ≤ 1 := by
      have hs := PX.sum_one; rw [Fintype.sum_bool] at hs; linarith [PX.nonneg false]
    have hPX_bern : PX = bernDist p hp0_nn hp1_le := by
      apply ProbDist.ext_pmf; funext x; cases x
      · dsimp only [bernDist]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hs := PX.sum_one; rw [Fintype.sum_bool] at hs; linarith
      · simp [bernDist, p]
    by_cases hp_deg : p = 0 ∨ p = 1
    · have hL0 : sourceHX P = 0 := by
        unfold sourceHX
        rw [hPX, hPX_bern]
        unfold shannonEntropy
        rw [Fintype.sum_bool]
        rcases hp_deg with h0 | h0 <;> simp [bernDist, h0, negPLogP, log2]
      have hflat (z : Fin 4 → ℝ) (hz : z ∈ kSourceRegion P) : z 3 = sourceHY P 2 := by
        have h := kSourceRegion_universal_bounds P hz
        have hupper : z 3 ≤ sourceHY P 2 := (h.2.1 2).2
        have hlower : z 0 - z 3 ≤ sourceHX P - sourceHY P 2 := h.2.2.2 2
        rw [hL0] at hlower
        exact le_antisymm hupper (by linarith [h.1.1])
      have hv : v ∈ kSourceRegion P :=
        subset_closure ⟨n, K, f, hn, hK, rfl⟩
      have hv_up_region : v_up ∈ kSourceRegion P := by
        obtain ⟨C, c, _, hcost, rfl⟩ := hv_up_mem
        exact RparStoch_clconv_subset_kSourceRegion P
          (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 3 ⟨C, c, hcost, rfl⟩)))
      have hv_eq : v = v_up := by
        funext i
        fin_cases i
        · exact hv_up0.symm
        · exact hv_up1.symm
        · exact hv_up2.symm
        · exact (hflat v hv).trans (hflat v_up hv_up_region).symm
      rw [hv_eq]
      exact subset_convexHull ℝ _ hv_up_mem
    -- Non-degenerate binary X: 0 < p < 1!
    push Not at hp_deg
    have hp0 : 0 < p := lt_of_le_of_ne hp0_nn (Ne.symm hp_deg.1)
    have hp1 : p < 1 := lt_of_le_of_ne hp1_le hp_deg.2
    have hL_pos : 0 < shannonEntropy PX := by
      rw [hPX_bern]
      unfold shannonEntropy; rw [Fintype.sum_bool]
      simp only [bernDist, ↓reduceIte, Bool.false_eq_true]
      have h1 : 0 < negPLogP p := by
        unfold negPLogP log2; rw [if_neg (not_le.mpr hp0)]
        have hlog : Real.log p < 0 := Real.log_neg hp0 hp1
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact mul_pos_of_neg_of_neg (by linarith) (div_neg_of_neg_of_pos hlog hlog2)
      have h2 : 0 < negPLogP (1 - p) := by
        unfold negPLogP log2; rw [if_neg (not_le.mpr (by linarith))]
        have hlog : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact mul_pos_of_neg_of_neg (by linarith) (div_neg_of_neg_of_pos hlog hlog2)
      linarith
    let G := erasureProfile PX n K f
    let Cfun := erasureConj PX n K f
    obtain ⟨hC0, hCL, hClip, _, hC_dual, hC_att⟩ := erasureConj_properties PX hn f
    obtain ⟨ta, hta_mem, hta_eq⟩ := hC_att a ⟨ha0, ha1⟩
    obtain ⟨tb, htb_mem, htb_eq⟩ := hC_att b ⟨hb0, hb1⟩
    -- Sort {0, ta, tb, L} into 0 = σ_0 < ... < σ_{r₀+1} = L with r₀ ≤ 2!
    obtain ⟨r₀, σ, hr0_le, hσ0, hσL, hσ_inc, hσ_mem⟩ :=
      exists_sorted_grid hL_pos [ta, tb] (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact hta_mem; exact htb_mem)
    have hr0_2 : r₀ ≤ 2 := by simpa using hr0_le
    obtain ⟨ra, hra⟩ := hσ_mem ta (by simp)
    obtain ⟨rb, hrb⟩ := hσ_mem tb (by simp)
    -- Apply Lemma 2 (blackwell_contact_set_nesting) to get a NestedChain C_bw on P0 with |U_k| ≤ 4!
    have hσL_bern : σ (Fin.last (r₀ + 1)) = shannonEntropy (bernDist p hp0.le hp1.le) := by
      rw [← hPX_bern]; exact hσL
    obtain ⟨C_bw, hcard_bw, hstage_bw⟩ := blackwell_contact_set_nesting hp0 hp1 W σ hσ0 hσL_bern hσ_inc
    -- Lift C_bw from P0 onto P via its channel Q_bw : Bool → (∀ s : Fin r₀, C_bw.U s)!
    have hmap_bw : C_bw.joint.map (fun t => (t.1, t.2.1, t.2.2)) = C_bw.joint := map_id_eq C_bw.joint
    have hMY_bw : IsMarkovChain C_bw.joint := by rw [← hmap_bw]; exact C_bw.markovY
    obtain ⟨Q_bw, hQ_bw⟩ := exists_channel_of_markov
      ((jointOfChannel (bernDist p hp0.le hp1.le) W).map (fun xy => (xy.1, fun _ : Fin 1 => xy.2)))
      C_bw.joint C_bw.margXY hMY_bw
    let joint_low := coupleAux P Q_bw
    -- C_low has the exact same (U, X) marginal as C_bw, hence the same markovStep and I(U_k; X), I(U_k; Y_2)!
    have hUX_same : joint_low.map (fun t => (t.1, t.2.1)) = C_bw.joint.map (fun t => (t.1, t.2.1)) := by
      rw [← hQ_bw]; apply ProbDist.ext_pmf; funext ⟨u, x⟩
      dsimp only [ProbDist.map, joint_low, coupleAux]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · simp only [↓reduceIte, ← Finset.sum_mul]
              congr 1
              have h1 : (∑ ys : ∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j, P.pmf (x, ys)) = PX.pmf x := by
                rw [← hPX]; rfl
              have h2 : (∑ ys : Fin 1 → Y, ((jointOfChannel (bernDist p hp0.le hp1.le) W).map (fun xy => (xy.1, fun _ : Fin 1 => xy.2))).pmf (x, ys)) = PX.pmf x := by
                have hf : (((jointOfChannel (bernDist p hp0.le hp1.le) W).map (fun xy => (xy.1, fun _ : Fin 1 => xy.2)))).fst = PX := by
                  rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
                  change (jointOfChannel (bernDist p hp0.le hp1.le) W).map Prod.fst = PX
                  rw [← fst_eq_map, jointOfChannel_fst, ← hPX_bern]
                rw [← hf]; rfl
              exact h1.trans h2.symm
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let getY2 : (∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j) → Y := fun ys => ys 2
    have hUY_same : joint_low.map (fun t => (t.1, t.2.1, getY2 t.2.2)) = C_bw.joint.map (fun t => (t.1, t.2.1, t.2.2 0)) := by
      rw [← hQ_bw]; apply ProbDist.ext_pmf; funext ⟨u, x, y⟩
      dsimp only [ProbDist.map, joint_low, coupleAux]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · trans (∑ ys : ∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j, if getY2 ys = y then P.pmf (x, ys) else 0) * (Q_bw x).pmf u
              · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => by by_cases h : getY2 ys = y <;> simp [h]
              · have h1 : (∑ ys : ∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j, if getY2 ys = y then P.pmf (x, ys) else 0) =
                    (jointOfChannel PX W).pmf (x, y) := by
                  have hP2' : P.map (fun t => (t.1, getY2 t.2)) = jointOfChannel PX W := hP2
                  have hpmf := congrArg (fun d => d.pmf (x, y)) hP2'
                  dsimp only [ProbDist.map] at hpmf
                  rw [← hpmf, Fintype.sum_prod_type, Finset.sum_eq_single x]
                  · refine Finset.sum_congr rfl fun ys _ => by by_cases h : getY2 ys = y <;> simp [h]
                  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                have h2 : (∑ ys : Fin 1 → Y, if (u, x, ys 0) = (u, x, y) then
                    ((jointOfChannel (bernDist p hp0.le hp1.le) W).map (fun xy => (xy.1, fun _ : Fin 1 => xy.2))).pmf (x, ys) * (Q_bw x).pmf u else 0) =
                    (jointOfChannel PX W).pmf (x, y) * (Q_bw x).pmf u := by
                  let e1 : (Fin 1 → Y) ≃ Y :=
                    { toFun := fun f => f 0, invFun := fun y' _ => y'
                      left_inv := fun f => funext fun i => (by fin_cases i; rfl)
                      right_inv := fun _ => rfl }
                  rw [Fintype.sum_equiv e1 _ (fun y' => if (u, x, y') = (u, x, y) then
                    ((jointOfChannel (bernDist p hp0.le hp1.le) W).map (fun xy => (xy.1, fun _ : Fin 1 => xy.2))).pmf (x, fun _ : Fin 1 => y') * (Q_bw x).pmf u else 0)
                    (fun f => by have hf : (fun _ : Fin 1 => f 0) = f := funext fun i => (by fin_cases i; rfl); simp only [e1, Equiv.coe_fn_mk, hf])]
                  rw [Finset.sum_eq_single y]
                  · simp only [↓reduceIte]; congr 1
                    dsimp only [ProbDist.map]; rw [Finset.sum_eq_single (x, y)]
                    · simp [← hPX_bern]
                    · intro xy _ hne; simp [show (xy.1, fun _ : Fin 1 => xy.2) ≠ (x, fun _ : Fin 1 => y) from fun h =>
                        hne (Prod.ext (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2 0))]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro y' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [h1, ← h2]
                refine Finset.sum_congr rfl fun ys _ => ?_
                let weight := ((jointOfChannel (bernDist p hp0.le hp1.le) W).map
                  (fun xy => (xy.1, fun _ : Fin 1 => xy.2))).pmf (x, ys) * (Q_bw x).pmf u
                change (if (u, x, ys 0) = (u, x, y) then weight else 0) =
                  @ite ℝ ((u, x, ys 0) = (u, x, y)) (Classical.propDecidable _) weight 0
                by_cases h : (u, x, ys 0) = (u, x, y)
                · exact (ite_eq_left h).trans (ite_eq_left (h := Classical.propDecidable _) h).symm
                · exact (ite_eq_right h).trans (ite_eq_right (h := Classical.propDecidable _) h).symm
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let C_low : NestedChain P r₀ :=
      { U := C_bw.U, instFin := C_bw.instFin, joint := joint_low
        margXY := coupleAux_marg P Q_bw
        markovY := by
          have hmap : joint_low.map (fun t => (t.1, t.2.1, t.2.2)) = joint_low := map_id_eq joint_low
          rw [hmap]; exact coupleAux_isMarkovChain P Q_bw
        markovStep := fun s => by
          have h1 : joint_low.map (fun t => ((fun k : {k : Fin r₀ // k.1 < s.1} => t.1 k.1), t.1 s,
              ((fun k : {k : Fin r₀ // s.1 < k.1} => t.1 k.1), t.2.1))) =
              C_bw.joint.map (fun t => ((fun k : {k : Fin r₀ // k.1 < s.1} => t.1 k.1), t.1 s,
              ((fun k : {k : Fin r₀ // s.1 < k.1} => t.1 k.1), t.2.1))) := by
            have := congrArg (fun d => d.map (fun p : (∀ i : Fin r₀, C_bw.U i) × Bool =>
              ((fun k : {k : Fin r₀ // k.1 < s.1} => p.1 k.1), p.1 s, ((fun k : {k : Fin r₀ // s.1 < k.1} => p.1 k.1), p.2)))) hUX_same
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at this; exact this
          rw [h1]; exact C_bw.markovStep s }
    have hIX_low : ∀ k : Fin (r₀ + 2), mutualInfo (C_low.joint.map (fun t => (C_low.stageVal k t, t.2.1))) = σ k := fun k => by
      have hm : C_low.joint.map (fun t => (C_low.stageVal k t, t.2.1)) =
          C_bw.joint.map (fun t => (C_bw.stageVal k t, t.2.1)) := by
        let f_st : ((∀ i : Fin r₀, C_bw.U i) × Bool) → (C_bw.stageType k × Bool) := fun p =>
          (if h0 : k.1 = 0 then (by unfold NestedChain.stageType; rw [dif_pos h0]; exact ())
           else if hm : k.1 ≤ r₀ then (by unfold NestedChain.stageType; rw [dif_neg h0, dif_pos hm]; exact p.1 ⟨k.1 - 1, by omega⟩)
           else (by unfold NestedChain.stageType; rw [dif_neg h0, dif_neg hm]; exact p.2), p.2)
        have h1 : f_st ∘ (fun t : ((∀ i : Fin r₀, C_bw.U i) × Bool × (∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j)) => (t.1, t.2.1)) =
            fun t => (C_low.stageVal k t, t.2.1) := by
          funext t; dsimp only [f_st, Function.comp_apply, NestedChain.stageVal]; split_ifs <;> rfl
        have h2 : f_st ∘ (fun t : ((∀ i : Fin r₀, C_bw.U i) × Bool × (Fin 1 → Y)) => (t.1, t.2.1)) =
            fun t => (C_bw.stageVal k t, t.2.1) := by
          funext t; dsimp only [f_st, Function.comp_apply, NestedChain.stageVal]; split_ifs <;> rfl
        have := congrArg (fun d => d.map f_st) hUX_same
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, h1, h2] at this; exact this
      rw [hm]; exact (hstage_bw k).1
    have hIY_low : ∀ k : Fin (r₀ + 2), mutualInfo (C_low.joint.map (fun t => (C_low.stageVal k t, (t.2.2 2 : Y)))) =
        lowerBoundary PX W (σ k) := fun k => by
      have hm : C_low.joint.map (fun t => (C_low.stageVal k t, (t.2.2 2 : Y))) =
          C_bw.joint.map (fun t => (C_bw.stageVal k t, t.2.2 0)) := by
        let f_st : ((∀ i : Fin r₀, C_bw.U i) × Bool × Y) → (C_bw.stageType k × Y) := fun p =>
          (if h0 : k.1 = 0 then (by unfold NestedChain.stageType; rw [dif_pos h0]; exact ())
           else if hm : k.1 ≤ r₀ then (by unfold NestedChain.stageType; rw [dif_neg h0, dif_pos hm]; exact p.1 ⟨k.1 - 1, by omega⟩)
           else (by unfold NestedChain.stageType; rw [dif_neg h0, dif_neg hm]; exact p.2.1), p.2.2)
        have h1 : f_st ∘ (fun t : ((∀ i : Fin r₀, C_bw.U i) × Bool × (∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j)) => (t.1, t.2.1, getY2 t.2.2)) =
            fun t => (C_low.stageVal k t, (t.2.2 2 : Y)) := by
          funext t; dsimp only [f_st, Function.comp_apply, NestedChain.stageVal, getY2]; split_ifs <;> rfl
        have h2 : f_st ∘ (fun t : ((∀ i : Fin r₀, C_bw.U i) × Bool × (Fin 1 → Y)) => (t.1, t.2.1, t.2.2 0)) =
            fun t => (C_bw.stageVal k t, t.2.2 0) := by
          funext t; dsimp only [f_st, Function.comp_apply, NestedChain.stageVal]; split_ifs <;> rfl
        have := congrArg (fun d => d.map f_st) hUY_same
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, h1, h2] at this; exact this
      rw [hm, hPX_bern]; exact (hstage_bw k).2
    obtain ⟨hfeas_l, htup0_l, htuper_l, _, htup3_ge⟩ :=
      two_erasure_chain_eval PX W a b ha0 ha1 hb0 hb1 P hPX hP0 hP1 hP2 C_low σ hσ0 hσL hσ_inc hIX_low Cfun hC0 hClip
    let c_low : Fin (r₀ + 2) → ℝ := fun k => Cfun (σ k)
    let v_low := C_low.tuple c_low
    have hv_low_mem : v_low ∈ RmBounded P 3 6 :=
      RmBounded_mono_stages P (by omega) (by norm_num)
        ⟨C_low, c_low, fun s => le_trans (hcard_bw s) (by norm_num), hfeas_l, rfl⟩
    -- Match first 3 coordinates of v_low with v, and v_low 3 ≥ v 3!
    have hG1 := (erasureProfile_properties PX hn f).2.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv0_eq : v 0 = shannonEntropy PX - G 1 := by
      have h0 : v 0 = condEntropy ((prodDist PX n).map (fun x => (x, f x))) / (n : ℝ) := by
        dsimp only [v, kSourceTuple]; simp only [Fin.cases_zero]
        congr 1; congr 1; rw [← hPX, fst_eq_map, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
      linarith [hG1, h0]
    have hv1_eq : v 1 = sourceHY P 0 - G a := by
      let get0 : (∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j) → Option Bool := fun ys => ys 0
      have hmi := erasureProfile_eq_mutualInfo PX hn f a ha0 ha1
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hmi
      have hsw : ((prodDist (jointOfChannel PX (erasureChannelGen a ha0 ha1)) n).map
          (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap =
          (prodDist P n).map (fun z => (fun i => get0 (z i).2, f (fun i => (z i).1))) := by
        rw [InfoTheory.Bridge.map_comp_eq, ← hP0, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((prodDist P n).map (fun z => (fun i => get0 (z i).2, f (fun i => (z i).1)))).fst =
          prodDist (P.map (fun t => get0 t.2)) n := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        exact prodDist_map P (fun t => get0 t.2) n
      rw [hsw, hfst, shannonEntropy_prodDist, sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hmi
      have hv1_def : v 1 = condEntropy ((prodDist P n).map (fun z => (fun i => get0 (z i).2, f (fun i => (z i).1)))) / (n : ℝ) := rfl
      change sourceHY P 0 - _ = G a at hmi; linarith
    have hv2_eq : v 2 = sourceHY P 1 - G b := by
      let get1 : (∀ j : Fin 3, Fin3Out (Option Bool) (Option Bool) Y j) → Option Bool := fun ys => ys 1
      have hmi := erasureProfile_eq_mutualInfo PX hn f b hb0 hb1
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hmi
      have hsw : ((prodDist (jointOfChannel PX (erasureChannelGen b hb0 hb1)) n).map
          (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap =
          (prodDist P n).map (fun z => (fun i => get1 (z i).2, f (fun i => (z i).1))) := by
        rw [InfoTheory.Bridge.map_comp_eq, ← hP1, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((prodDist P n).map (fun z => (fun i => get1 (z i).2, f (fun i => (z i).1)))).fst =
          prodDist (P.map (fun t => get1 t.2)) n := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        exact prodDist_map P (fun t => get1 t.2) n
      rw [hsw, hfst, shannonEntropy_prodDist, sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hmi
      have hv2_def : v 2 = condEntropy ((prodDist P n).map (fun z => (fun i => get1 (z i).2, f (fun i => (z i).1)))) / (n : ℝ) := rfl
      change sourceHY P 1 - _ = G b at hmi; linarith
    have hv3_eq : v 3 = sourceHY P 2 - mutualInfo ((prodDist (jointOfChannel PX W) n).map
        (fun z => (f (fun i => (z i).1), fun i => (z i).2))) / (n : ℝ) := by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : ((prodDist (jointOfChannel PX W) n).map
          (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap =
          (prodDist P n).map (fun z => (fun i => getY2 (z i).2, f (fun i => (z i).1))) := by
        rw [InfoTheory.Bridge.map_comp_eq, ← hP2, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((prodDist P n).map (fun z => (fun i => getY2 (z i).2, f (fun i => (z i).1)))).fst =
          prodDist (P.map (fun t => getY2 t.2)) n := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        exact prodDist_map P (fun t => getY2 t.2) n
      rw [hsw, hfst, shannonEntropy_prodDist, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
      have hv3_def : v 3 = condEntropy ((prodDist P n).map (fun z => (fun i => getY2 (z i).2, f (fun i => (z i).1)))) / (n : ℝ) := rfl
      change _ = sourceHY P 2 - (sourceHY P 2 - _); linarith
    have hv_low0 : v_low 0 = v 0 := by dsimp only [v_low, c_low]; rw [htup0_l, hv0_eq]; exact hCL
    have hv_low1 : v_low 1 = v 1 := by
      have h1 := htuper_l 0 a ha0 ha1 (by simp)
      change v_low 1 = sourceHY P 0 - Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (r₀ + 2) => a * σ r - Cfun (σ r)) at h1
      rw [h1, hv1_eq]
      congr 1; apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro k _; exact hC_dual a ⟨ha0, ha1⟩ (σ k)
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun k : Fin (r₀ + 2) => a * σ k - Cfun (σ k)) (Finset.mem_univ ra))
        rw [hra, hta_eq]
    have hv_low2 : v_low 2 = v 2 := by
      have h2 := htuper_l 1 b hb0 hb1 (by simp)
      change v_low 2 = sourceHY P 1 - Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (r₀ + 2) => b * σ r - Cfun (σ r)) at h2
      rw [h2, hv2_eq]
      congr 1; apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro k _; exact hC_dual b ⟨hb0, hb1⟩ (σ k)
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun k : Fin (r₀ + 2) => b * σ k - Cfun (σ k)) (Finset.mem_univ rb))
        rw [hrb, htb_eq]
    have hv_low3 : v 3 ≤ v_low 3 := by
      have hbr_low := (two_erasure_converse_bracket PX W hn f).1
      rw [hv3_eq]
      refine htup3_ge _ fun k => ?_
      rw [hIY_low k]
      have hσk : σ k ∈ Set.Icc (0 : ℝ) (shannonEntropy PX) :=
        ⟨by rw [← hσ0]; exact hσ_inc.monotone (Fin.zero_le k),
         by rw [← hσL]; exact hσ_inc.monotone (Fin.le_last k)⟩
      exact hbr_low (σ k) hσk
    -- Convex combination of v_up and v_low recovers v identically!
    by_cases heq3 : v_low 3 = v_up 3
    · have hv_eq : v = v_up := by
        funext i; match i with
        | 0 => linarith [hv_up0]
        | 1 => linarith [hv_up1]
        | 2 => linarith [hv_up2]
        | 3 => linarith [hv_up3, hv_low3, heq3]
      rw [hv_eq]; exact subset_convexHull ℝ _ hv_up_mem
    · have hlt3 : v_up 3 < v_low 3 := lt_of_le_of_ne (le_trans hv_up3 hv_low3) (Ne.symm heq3)
      let θ : ℝ := (v 3 - v_up 3) / (v_low 3 - v_up 3)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hv_up3) (sub_pos.mpr hlt3).le
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt3)).mpr (by linarith)
      have hcomb : (1 - θ) • v_up + θ • v_low = v := by
        funext i; match i with
        | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_up0, hv_low0]; ring
        | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_up1, hv_low1]; ring
        | 2 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_up2, hv_low2]; ring
        | 3 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
          have hne : v_low 3 - v_up 3 ≠ 0 := (sub_pos.mpr hlt3).ne'
          field_simp [hne]; ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (RmBounded P 3 6))
        (subset_convexHull ℝ _ hv_up_mem) (subset_convexHull ℝ _ hv_low_mem)
        (sub_nonneg.mpr hθ1) hθ0 (by ring)
  · -- convexHull ℝ (RmBounded P 3 6) ⊆ kSourceRegion P
    refine convexHull_min ?_ (kSourceRegion_convex P)
    intro v hv
    rcases hv with ⟨C, c, _, hfeas, rfl⟩
    exact RparStoch_clconv_subset_kSourceRegion P
      (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 3 ⟨C, c, hfeas, rfl⟩)))

end InfoTheory.PaperProofs.FourSourceEntropyBinning

open Lean InfoTheory.PaperProofs.FourSourceEntropyBinning in
run_cmd do
  for decl in [``two_erasure_upper_endpoint_Rm3, ``two_erasure_upper_endpoint_feasible,
      ``two_erasure_binary_exact] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
