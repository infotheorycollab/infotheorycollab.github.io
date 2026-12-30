import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsLemma7Full

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Lemma 7 (`lem:causality`): Full Averaged World-1 Mutual Information Lower Bound -/

private theorem condEntropy_nonneg_local {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) : 0 ≤ condEntropy P := by
  rw [condEntropy_eq_expect]
  exact distExpect_nonneg _ fun _ =>
    Finset.sum_nonneg fun _ _ =>
      Bridge.negPLogP_nonneg ((Finset.single_le_sum (fun x _ => ProbDist.nonneg _ x) (Finset.mem_univ _)).trans_eq (ProbDist.sum_one _))

/-- For a fixed mask `e`, summing the future mutual information over all unerased Alice slots `tStar`
is bounded by `((1 - eta0) / eta0) * offPathWasteA (strat.noiseless e)`. -/
theorem fixed_mask_sum_future_mi_le_offPathWasteA {T N : ℕ} (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N) (e : Fin N → Bool) :
    let s := strat.noiseless e
    ∑ tStar : Fin N,
      (if h : strat.schedule tStar = false ∧ e tStar = false then
        condEntropy ((treeLaw T).map fun xy =>
          (s.transcript xy.1 xy.2 ⟨tStar, h.2⟩,
           (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
            (xy.2, transcriptBefore s tStar.val xy)))) -
        condEntropy ((treeLaw T).map fun xy =>
          (s.transcript xy.1 xy.2 ⟨tStar, h.2⟩,
           ((treeProtocol T).transcript xy.1 xy.2,
            (xy.2, transcriptBefore s tStar.val xy))))
       else 0) ≤
    ((1 - eta0) / eta0) * offPathWasteA s := by
  intro s
  -- Bound each active `tStar` term using `fixed_mask_future_mi_le_deficit_step`:
  have h1 : ∑ tStar : Fin N,
      (if h : strat.schedule tStar = false ∧ e tStar = false then
        condEntropy ((treeLaw T).map fun xy =>
          (s.transcript xy.1 xy.2 ⟨tStar, h.2⟩,
           (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
            (xy.2, transcriptBefore s tStar.val xy)))) -
        condEntropy ((treeLaw T).map fun xy =>
          (s.transcript xy.1 xy.2 ⟨tStar, h.2⟩,
           ((treeProtocol T).transcript xy.1 xy.2,
            (xy.2, transcriptBefore s tStar.val xy))))
       else 0) ≤
      ∑ tStar : Fin N, ∑ m : {m : Fin T // m.val % 2 = 1},
        if strat.schedule tStar = false ∧ e tStar = false then
          distExpect (treeLaw T) (fun xy =>
            if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
            else 0)
        else 0 := by
    apply Finset.sum_le_sum; intro tStar _
    by_cases h : strat.schedule tStar = false ∧ e tStar = false
    · rw [dif_pos h]
      simp only [h, and_self, ↓reduceIte]
      exact fixed_mask_future_mi_le_deficit_step hTev strat e tStar h.2 h.1
    · rw [dif_neg h]; simp [h]
  -- Swap sums and compare each `m`-summand to `distExpect (treeLaw T) (subtreeDeficitX s m (P_m) (min (hitLowSlot s m xy) N))`:
  have h2 : ∑ m : {m : Fin T // m.val % 2 = 1}, ∑ tStar : Fin N,
        (if strat.schedule tStar = false ∧ e tStar = false then
          distExpect (treeLaw T) (fun xy =>
            if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
            else 0)
        else 0) ≤
      ∑ m : {m : Fin T // m.val % 2 = 1},
        distExpect (treeLaw T) (fun xy =>
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (min (hitLowSlot s m.1 xy) N)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (min (hitLowSlot s m.1 xy) N) xy)) := by
    apply Finset.sum_le_sum; intro m _
    -- Telescope RHS over `t ∈ Finset.range N`:
    have htel : distExpect (treeLaw T) (fun xy =>
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (min (hitLowSlot s m.1 xy) N)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (min (hitLowSlot s m.1 xy) N) xy)) =
        ∑ t : Fin N, distExpect (treeLaw T) (fun xy =>
          if t.val < hitLowSlot s m.1 xy then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t.val + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t.val + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t.val
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t.val xy)
          else 0) := by
      rw [← distExpect_finset_sum]
      congr 1; funext xy
      have h0 : subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) 0
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s 0 xy) = 0 :=
        subtreeDeficitX_zero s m.1 _ xy
      have hsum : ∑ t : Fin N, (if t.val < hitLowSlot s m.1 xy then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t.val + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t.val + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t.val
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t.val xy)
          else 0) =
          ∑ t ∈ Finset.range (min (hitLowSlot s m.1 xy) N),
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t => if t < hitLowSlot s m.1 xy then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (t + 1)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (t + 1) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy) else 0) N]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range N).filter (· < hitLowSlot s m.1 xy) = Finset.range (min (hitLowSlot s m.1 xy) N) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; tauto
        rw [hfilt]
      rw [hsum, Finset.sum_range_sub (fun t => subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t xy)), h0, sub_zero]
    rw [htel]
    apply Finset.sum_le_sum; intro tStar _
    -- Compare termwise at `tStar`!
    -- On every `(V_{m-1} = v, \Pi_{< tStar} = π)` fiber, BOTH `cutIdx = m` and `tStar < hitLowSlot s m`
    -- are CONSTANT (depend only on `(v, π)`), and `cutIdx = m → tStar < hitLowSlot s m`!
    -- Moreover, if `strat.schedule tStar = false ∧ e tStar = false`, the conditional expectation of
    -- `subtreeDeficitX(tStar + 1) - subtreeDeficitX(tStar)` on EVERY `(v, π)` fiber is `≥ 0` (by `subtreeDeficitX_step_ratio`)!
    -- And if `¬ (strat.schedule tStar = false ∧ e tStar = false)`, then `subtreeDeficitX(tStar + 1) = subtreeDeficitX(tStar)` identically!
    by_cases hA : strat.schedule tStar = false ∧ e tStar = false
    · rw [if_pos hA]
      -- Condition on `g xy = (V_{m-1}, \Pi_{< tStar})`:
      let g : TreeInput T 0 × TreeInput T 1 → (Fin m.1.val → Bool) × (DeliveredBefore e tStar.val → Bool) :=
        fun xy => ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s tStar.val xy)
      have hlte : ∀ F : TreeInput T 0 × TreeInput T 1 → ℝ,
          distExpect (treeLaw T) F =
          ∑ vp, ((treeLaw T).map g).pmf vp *
            distExpect (condDist ((treeLaw T).map fun xy => (xy, g xy)) vp) F := by
        intro F; unfold distExpect
        have hsp : ∀ xy, (treeLaw T).pmf xy * F xy = ∑ vp, if g xy = vp then (treeLaw T).pmf xy * F xy else 0 := fun xy => by
          rw [Finset.sum_eq_single (g xy)]; · simp
          · intro vp _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun xy _ => hsp xy, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro vp _
        by_cases hp : ((treeLaw T).map g).pmf vp = 0
        · rw [hp, zero_mul]; apply Finset.sum_eq_zero; intro xy _
          by_cases hg : g xy = vp
          · have hxy0 : (treeLaw T).pmf xy = 0 := by
              have hle := Finset.single_le_sum
                (f := fun xy' => if g xy' = vp then (treeLaw T).pmf xy' else 0)
                (fun xy' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl) (Finset.mem_univ xy)
              simp only [hg, ↓reduceIte] at hle
              have hmp : ((treeLaw T).map g).pmf vp = ∑ xy', if g xy' = vp then (treeLaw T).pmf xy' else 0 := by
                unfold ProbDist.map; apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl
              linarith [ProbDist.nonneg (treeLaw T) xy]
            rw [if_pos hg, hxy0, zero_mul]
          · rw [if_neg hg]
        · have hpos : 0 < ((treeLaw T).map g).pmf vp := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hp)
          have hsnd : ((treeLaw T).map fun xy => (xy, g xy)).snd.pmf vp = ((treeLaw T).map g).pmf vp := by
            rw [probDist_map_snd]
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xy _
          by_cases hg : g xy = vp
          · rw [if_pos hg]
            have hpmf : (condDist ((treeLaw T).map fun xy' => (xy', g xy')) vp).pmf xy =
                (treeLaw T).pmf xy / ((treeLaw T).map g).pmf vp := by
              rw [condDist_pmf _ (hsnd ▸ hpos), hsnd]; congr 1; simp only [ProbDist.map]
              rw [Finset.sum_eq_single xy]; · simp [hg]
              · intro xy' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hpmf, ← mul_assoc, mul_div_cancel₀ _ hp]
          · rw [if_neg hg]
            have hpmf0 : (condDist ((treeLaw T).map fun xy' => (xy', g xy')) vp).pmf xy = 0 := by
              rw [condDist_pmf _ (hsnd ▸ hpos), hsnd]
              have h0 : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, vp) = 0 := by
                simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy' _ => by
                  by_cases he : xy' = xy; · subst he; simp [hg]
                  · simp [he]
              simp [h0]
            simp [hpmf0]
      rw [hlte, hlte]
      apply Finset.sum_le_sum; intro ⟨v, π⟩ _
      by_cases hp : ((treeLaw T).map g).pmf (v, π) = 0
      · simp [hp]
      have hpos : 0 < ((treeLaw T).map g).pmf (v, π) := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hp)
      apply mul_le_mul_of_nonneg_left _ hpos.le
      set P := condDist ((treeLaw T).map fun xy => (xy, g xy)) (v, π)
      have hsnd : ((treeLaw T).map fun xy => (xy, g xy)).snd.pmf (v, π) = ((treeLaw T).map g).pmf (v, π) := by
        rw [probDist_map_snd]
      have hP_supp : ∀ xy, P.pmf xy > 0 → g xy = (v, π) := by
        intro xy hpx; by_contra hne
        have h0 : P.pmf xy = 0 := by
          rw [condDist_pmf _ (hsnd ▸ hpos), hsnd]
          have hnum0 : ((treeLaw T).map fun xy' => (xy', g xy')).pmf (xy, (v, π)) = 0 := by
            simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy' _ => by
              by_cases he : xy' = xy; · subst he; simp [hne]
              · simp [he]
          simp [hnum0]
        linarith
      -- Check if there exists `xy0` on this fiber with `cutStopLen < T / 2 ∧ cutIdx = m.1.val`:
      by_cases hact : ∃ xy0, g xy0 = (v, π) ∧ (cutStopLen strat e tStar xy0).val < T / 2 ∧ cutIdx strat e tStar xy0 = m.1.val
      · -- Then for EVERY `xy` on this fiber, `cutIdx = m` and `tStar < hitLowSlot s m xy`, so LHS = RHS!
        obtain ⟨xy0, hxy0_g, hxy0_st, hxy0_cut⟩ := hact
        have hhit0 : tStar.val < hitLowSlot s m.1 xy0 := by
          unfold cutIdx at hxy0_cut; dsimp only at hxy0_cut
          split_ifs at hxy0_cut with hne
          · have hmem := Finset.min'_mem _ hne
            have hmeq : Finset.min' _ hne = m.1 := Fin.ext hxy0_cut
            rw [hmeq] at hmem; exact (Finset.mem_filter.mp hmem).2.2
          · have := m.1.isLt; omega
        apply le_of_eq; unfold distExpect; apply Finset.sum_congr rfl; intro xy _
        rcases (P.nonneg xy).eq_or_lt with h0 | hpx
        · simp [← h0]
        have hxy_g := hP_supp xy hpx
        have hv_eq : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le =
            (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le :=
          (congrArg Prod.fst hxy_g).trans (congrArg Prod.fst hxy0_g).symm
        have hπ_eq : transcriptBefore s tStar.val xy = transcriptBefore s tStar.val xy0 :=
          (congrArg Prod.snd hxy_g).trans (congrArg Prod.snd hxy0_g).symm
        have hcut_xy : cutIdx strat e tStar xy = m.1.val :=
          (cutIdx_eq_of_prefix_transcript_eq strat e tStar m.1.val m.1.isLt.le xy xy0 hv_eq hπ_eq).mpr hxy0_cut
        have hst_xy : (cutStopLen strat e tStar xy).val < T / 2 := by
          unfold cutStopLen at hxy0_st ⊢; dsimp only at hxy0_st ⊢; rw [hcut_xy, ← hxy0_cut]; exact hxy0_st
        have hhit_xy : tStar.val < hitLowSlot s m.1 xy := by
          rw [lt_hitLowSlot_iff s m.1 xy tStar.isLt.le]
          intro u hu
          have h1 := (lt_hitLowSlot_iff s m.1 xy0 tStar.isLt.le).mp hhit0 u hu
          have hπu : transcriptBefore s u xy = transcriptBefore s u xy0 := by
            funext d; exact congrFun hπ_eq ⟨d.1, lt_of_lt_of_le d.2 hu⟩
          rwa [hv_eq, hπu]
        dsimp only; rw [if_pos ⟨hst_xy, hcut_xy⟩, if_pos hhit_xy]
      · -- LHS = 0 on this fiber; show RHS ≥ 0 via `subtreeDeficitX_step_ratio`!
        push Not at hact
        have hlhs0 : distExpect P (fun xy =>
            if (cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val then
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) -
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy)
            else 0) = 0 := by
          unfold distExpect; apply Finset.sum_eq_zero; intro xy _
          rcases (P.nonneg xy).eq_or_lt with h0 | hpx
          · have h0' : (condDist ((treeLaw T).map fun xy => (xy, ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s tStar.val xy))) (v, π)).pmf xy = 0 := h0.symm
            simp [h0', ← h0]
          have hnot : ¬ ((cutStopLen strat e tStar xy).val < T / 2 ∧ cutIdx strat e tStar xy = m.1.val) := by
            rintro ⟨h1, h2⟩; exact hact xy (hP_supp xy hpx) h1 h2
          dsimp only; rw [if_neg hnot, mul_zero]
        rw [hlhs0]
        by_cases hhit : ∃ xy0, g xy0 = (v, π) ∧ tStar.val < hitLowSlot s m.1 xy0
        · obtain ⟨xy0, hxy0_g, hhit0⟩ := hhit
          have halice : ∀ d : Delivered e, tStar.val ≤ d.1.val → d.1.val < tStar.val + 1 → s.schedule d = false := by
            intro d h1 h2
            have hd : d.1 = tStar := Fin.ext (by omega)
            show strat.schedule d.1 = false; rw [hd]; exact hA.1
          have hrat := (subtreeDeficitX_step_ratio s m.1 m.2 (Nat.le_succ tStar.val) halice v π hpos).1
          refine hrat.trans (le_of_eq ?_)
          unfold distExpect; apply Finset.sum_congr rfl; intro xy _
          rcases (P.nonneg xy).eq_or_lt with h0 | hpx
          · have h0' : (condDist ((treeLaw T).map fun xy => (xy, ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s tStar.val xy))) (v, π)).pmf xy = 0 := h0.symm
            simp [h0', ← h0]
          have hxy_g := hP_supp xy hpx
          have hv_eq : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hxy_g
          have hπ_eq : transcriptBefore s tStar.val xy = π := congrArg Prod.snd hxy_g
          have hhit_xy : tStar.val < hitLowSlot s m.1 xy := by
            rw [lt_hitLowSlot_iff s m.1 xy tStar.isLt.le]
            intro u hu
            have h1 := (lt_hitLowSlot_iff s m.1 xy0 tStar.isLt.le).mp hhit0 u hu
            have hv0 : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le =
                (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le :=
              hv_eq.trans (congrArg Prod.fst hxy0_g).symm
            have hπu : transcriptBefore s u xy = transcriptBefore s u xy0 := by
              funext d; exact congrFun (hπ_eq.trans (congrArg Prod.snd hxy0_g).symm) ⟨d.1, lt_of_lt_of_le d.2 hu⟩
            rwa [hv0, hπu]
          dsimp only; rw [if_pos hhit_xy, hv_eq, hπ_eq]
        · push Not at hhit
          apply le_of_eq; symm; unfold distExpect; apply Finset.sum_eq_zero; intro xy _
          rcases (P.nonneg xy).eq_or_lt with h0 | hpx
          · have h0' : (condDist ((treeLaw T).map fun xy => (xy, ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s tStar.val xy))) (v, π)).pmf xy = 0 := h0.symm
            simp [h0', ← h0]
          have hnot : ¬ (tStar.val < hitLowSlot s m.1 xy) := not_lt.mpr (hhit xy (hP_supp xy hpx))
          dsimp only; rw [if_neg hnot, mul_zero]
    · -- `¬ (strat.schedule tStar = false ∧ e tStar = false)`: no delivered Alice slot at `tStar`, so `subtreeDeficitX` is invariant!
      rw [if_neg hA]
      have hbob : ∀ d : Delivered e, tStar.val ≤ d.1.val → d.1.val < tStar.val + 1 → s.schedule d = true := by
        intro d h1 h2
        have hd : d.1 = tStar := Fin.ext (by omega)
        have hne : strat.schedule tStar ≠ false := fun hs => hA ⟨hs, hd ▸ d.2⟩
        show strat.schedule d.1 = true; rw [hd]; exact Bool.eq_true_of_not_eq_false hne
      have hinv : ∀ xy, subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (tStar.val + 1)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s (tStar.val + 1) xy) =
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) tStar.val
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s tStar.val xy) :=
        fun xy => subtreeDeficitX_invariant_bob_segment s m.1 _ (Nat.le_succ tStar.val) hbob xy
      apply le_of_eq; symm; unfold distExpect; apply Finset.sum_eq_zero; intro xy _
      dsimp only; rw [hinv xy, sub_self, ite_self, mul_zero]
  calc _ ≤ _ := h1
    _ = ∑ m : {m : Fin T // m.val % 2 = 1}, ∑ tStar : Fin N, _ := Finset.sum_comm
    _ ≤ _ := h2
    _ ≤ ((1 - eta0) / eta0) * offPathWasteA s := alice_future_mi_le_offPathWasteA s

/-- Chain rule for Bob's received symbols on a fixed mask `e`:
`∑_{t : s_t = A, e_t = 0} H(U_t | P, Y, Y_{B, < t}^{(e)}) ≤ H(heardBob strat (xy, e) | P, Y)`. -/
theorem fixed_mask_heardBob_chain_rule {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N) (e : Fin N → Bool) :
    ∑ t : Fin N,
      (if h : strat.schedule t = false ∧ e t = false then
        condEntropy ((treeLaw T).map fun xy =>
          ((strat.noiseless e).transcript xy.1 xy.2 ⟨t, h.2⟩,
           ((treeProtocol T).transcript xy.1 xy.2,
            (xy.2, fun u : Fin t.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt t.isLt⟩))))
       else 0) ≤
    condEntropy ((treeLaw T).map fun xy =>
      (heardBob strat (xy, e), ((treeProtocol T).transcript xy.1 xy.2, xy.2))) := by
  -- Prove by induction on `k ≤ N`:
  -- `∑_{t < k} (...) ≤ H(heardBob_{< k} | P, Y)`!
  suffices hind : ∀ (k : ℕ) (hk : k ≤ N),
      ∑ t : Fin k,
        (if h : strat.schedule ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ = false ∧ e ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ = false then
          condEntropy ((treeLaw T).map fun xy =>
            ((strat.noiseless e).transcript xy.1 xy.2 ⟨⟨t.val, lt_of_lt_of_le t.isLt hk⟩, h.2⟩,
             ((treeProtocol T).transcript xy.1 xy.2,
              (xy.2, fun u : Fin t.val => heardBob strat (xy, e) ⟨u.val, lt_of_lt_of_le (lt_trans u.isLt t.isLt) hk⟩))))
         else 0) ≤
      condEntropy ((treeLaw T).map fun xy =>
        (fun u : Fin k => heardBob strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt hk⟩,
         ((treeProtocol T).transcript xy.1 xy.2, xy.2))) by
    have hN := hind N le_rfl
    refine le_trans (le_of_eq ?_) (hN.trans (le_of_eq ?_))
    · apply Finset.sum_congr rfl; intro t _; rfl
    · rfl
  intro k; induction k with
  | zero =>
    intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact condEntropy_nonneg_local _
  | succ k ih =>
    intro hk
    rw [Fin.sum_univ_castSucc]
    -- Apply `condEntropy_pair` to split `heardBob_{< k+1}` into `(heardBob_k, heardBob_{< k})`!
    let eqv : (Fin (k + 1) → Option Bool) ≃ Option Bool × (Fin k → Option Bool) :=
      { toFun := fun f => (f (Fin.last k), fun u => f u.castSucc)
        invFun := fun p u => if h : u.val < k then p.2 ⟨u.val, h⟩ else p.1
        left_inv := fun f => by
          funext u; by_cases h : u.val < k
          · simp [h]
          · have hu : u = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            simp [h, hu]
        right_inv := fun ⟨a, g⟩ => by
          apply Prod.ext
          · simp [Fin.last]
          · funext u; simp [u.isLt] }
    have hsplit := condEntropy_map_equiv_fst ((treeLaw T).map fun xy =>
      (fun u : Fin (k + 1) => heardBob strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt hk⟩,
       ((treeProtocol T).transcript xy.1 xy.2, xy.2))) eqv
    rw [probDist_map_map] at hsplit
    have hpair := condEntropy_pair ((treeLaw T).map fun xy =>
      (heardBob strat (xy, e) ⟨k, hk⟩,
       (fun u : Fin k => heardBob strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hk)⟩,
        ((treeProtocol T).transcript xy.1 xy.2, xy.2))))
    simp_rw [probDist_map_map] at hpair
    dsimp only [Function.comp_def, eqv, Equiv.coe_fn_mk, Fin.val_last, Fin.val_castSucc] at hsplit hpair
    rw [← hsplit, hpair]
    -- Reorder conditioning in the second term: `(heardBob_{<k}, (P, Y)) ≃ (P, (Y, heardBob_{<k}))`!
    let eqvC : ((Fin k → Option Bool) × ((Fin T → Bool) × TreeInput T 1)) ≃
        ((Fin T → Bool) × (TreeInput T 1 × (Fin k → Option Bool))) :=
      { toFun := fun q => (q.2.1, (q.2.2, q.1))
        invFun := fun q => (q.2.2, (q.1, q.2.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hreord := condEntropy_map_equiv_snd ((treeLaw T).map fun xy =>
      (heardBob strat (xy, e) ⟨k, hk⟩,
       (fun u : Fin k => heardBob strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hk)⟩,
        ((treeProtocol T).transcript xy.1 xy.2, xy.2)))) eqvC
    rw [probDist_map_map] at hreord
    simp only [Function.comp_def, eqvC, Equiv.coe_fn_mk] at hreord
    rw [← hreord]
    have hih := ih (Nat.le_of_succ_le hk)
    apply add_le_add hih
    -- Show last term `≤ H(heardBob_k | P, Y, heardBob_{< k})`!
    dsimp only [Fin.val_last]
    by_cases h : strat.schedule ⟨k, hk⟩ = false ∧ e ⟨k, hk⟩ = false
    · rw [dif_pos h]
      -- `heardBob strat (xy, e) ⟨k, hk⟩ = some ((strat.noiseless e).transcript xy.1 xy.2 ⟨⟨k, hk⟩, h.2⟩)`!
      have hhb : ∀ xy, heardBob strat (xy, e) ⟨k, hk⟩ =
          some ((strat.noiseless e).transcript xy.1 xy.2 ⟨⟨k, hk⟩, h.2⟩) := by
        intro xy; unfold heardBob heard
        simp only [Fin.castLE_refl, h.1, Bool.false_eq_true, ↓reduceIte]
        have h1 := strat.run_castLE xy.1 xy.2 e hk le_rfl (Fin.last k)
        have hcast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
        rw [hcast] at h1
        have hrl := strat.run_last xy.1 xy.2 e ⟨k, hk⟩
        dsimp only at hrl
        rw [h1, hrl]; simp only [h.2, Bool.false_eq_true, ↓reduceIte]
        exact congrArg some (send_eq_noiseless_transcript strat e xy ⟨k, hk⟩ h.2)
      simp_rw [hhb]
      -- Same `some`-invariance as before: `H(some X | Z) = H(X | Z)`!
      apply le_of_eq; symm
      set Q := (treeLaw T).map fun xy =>
        ((strat.noiseless e).transcript xy.1 xy.2 ⟨⟨k, hk⟩, h.2⟩,
         ((treeProtocol T).transcript xy.1 xy.2,
          (xy.2, fun u : Fin k => heardBob strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hk)⟩)))
      have hQmap : ((treeLaw T).map fun xy =>
        (some ((strat.noiseless e).transcript xy.1 xy.2 ⟨⟨k, hk⟩, h.2⟩),
         ((treeProtocol T).transcript xy.1 xy.2,
          (xy.2, fun u : Fin k => heardBob strat (xy, e) ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hk)⟩)))) =
          Q.map (fun p => (some p.1, p.2)) := by
        rw [probDist_map_map]; rfl
      rw [hQmap, condEntropy_eq_expect, condEntropy_eq_expect]
      have hsnd : (Q.map fun p => (some p.1, p.2)).snd = Q.snd := by
        apply probDist_eq_of_pmf'; intro b; rw [probDist_map_snd]
        simp only [ProbDist.snd, ProbDist.map]; rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_eq_single b]; · simp
        · intro b' _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsnd]; unfold distExpect; apply Finset.sum_congr rfl; intro b _
      by_cases hb0 : Q.snd.pmf b = 0
      · simp [hb0]
      have hb_pos : 0 < Q.snd.pmf b := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hb0)
      have hnone0 : (condDist (Q.map fun p => (some p.1, p.2)) b).pmf none = 0 := by
        rw [condDist_pmf _ (hsnd ▸ hb_pos)]
        have hnum0 : (Q.map fun p => (some p.1, p.2)).pmf (none, b) = 0 := by
          simp only [ProbDist.map]; exact Finset.sum_eq_zero fun p _ => by simp
        simp [hnum0]
      have hsome_pmf : ∀ x : Bool, (condDist (Q.map fun p => (some p.1, p.2)) b).pmf (some x) = (condDist Q b).pmf x := by
        intro x; rw [condDist_pmf _ (hsnd ▸ hb_pos), condDist_pmf _ hb_pos, hsnd]
        congr 1; simp only [ProbDist.map]
        rw [Finset.sum_eq_single (x, b)]; · simp
        · intro p _ hne
          have hne' : (some p.1, p.2) ≠ (some x, b) := fun hh =>
            hne (Prod.ext (Option.some.inj (congrArg Prod.fst hh)) (congrArg (fun q : Option Bool × _ => q.2) hh))
          simp [hne']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      apply congrArg (Q.snd.pmf b * ·)
      simp only [shannonEntropy, Fintype.sum_option, hnone0, negPLogP, hsome_pmf, le_refl, ↓reduceIte, zero_add]
    · rw [dif_neg h]; exact condEntropy_nonneg_local _

/-- **Lemma 7, World-0 Second Term (via Lemma 3 + `fixed_mask_sum_future_mi_le_offPathWasteA`):**
`∑ r ∈ goodBlocksSafe, ∑ tStar ∈ firstHalfAlice r, H(U_{tStar} | P_{odd, < m₀}, world0BobView r tStar (tBobOf r))`
`≤ (1 / (1 - ε)^(2 * L)) * (Δ / eta0)`. -/
theorem world0_term2_sum_le {T N L K off : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hTev : Even T) (hLeven : Even L) (hL : 2 ≤ L)
    (hK : off + 2 * L * K ≤ N)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε0.le hε1.le ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (tBobOf : Fin K → Fin N)
    (htBobOf : ∀ r ∈ goodBlocksSafe strat.schedule off L K hK, inSecondHalf off L r.val (tBobOf r)) :
    let Δ := (N : ℝ) * (1 - ε) - (T : ℝ) + 2 * δ * (T : ℝ) + 2 * binaryEntropy δ
    let P := jointLaw T N ε hε0.le hε1.le
    ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
      ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world0BobView strat off L r.val tStar (tBobOf r) xye))) ≤
      (1 / (1 - ε) ^ (2 * L)) * (Δ / eta0) := by
  intro Δ P
  have h1m_pos : 0 < 1 - ε := by linarith
  have hpow_pos : 0 < (1 - ε) ^ (2 * L) := pow_pos h1m_pos _
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hpow_pos, Finset.mul_sum]
  -- For each `r ∈ goodBlocksSafe` and `tStar ∈ firstHalfAlice r`:
  -- Drop `Y_{B, (tStar, tBobOf r)}` from `world0BobView` (increases `H`), and note `E_out` ALREADY fixes `e0 = maskW0 off L r e`,
  -- so `H(U_{tStar} | P_odd, Y, E_out, Y_{B, < tStar}^{(e0)}) = E_e[H(U_{tStar}(e0) | P_odd(e0), Y, Y_{B, < tStar}^{(e0)})]`!
  have hper_r : ∀ r ∈ goodBlocksSafe strat.schedule off L K hK,
      (1 - ε) ^ (2 * L) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world0BobView strat off L r.val tStar (tBobOf r) xye))) ≤
      maskExpect ε hε0.le hε1.le (fun e =>
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          if h : strat.schedule tStar = false ∧ e tStar = false then
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
                (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
          else 0) := by
    intro r hr
    have hr_bound : blockStart off L r.val + 2 * L ≤ N := by
      unfold blockStart; have : r.val + 1 ≤ K := r.isLt; nlinarith
    -- Define `f_r(e)` for each mask `e`:
    let f_r (e : Fin N → Bool) : ℝ :=
      ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        if h : strat.schedule tStar = false ∧ e tStar = false then
          condEntropy ((treeLaw T).map fun xy =>
            ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
             (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
              (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
        else 0
    have hfr_nn : ∀ e, 0 ≤ f_r e := fun e => Finset.sum_nonneg fun tStar _ => by
      split_ifs; exact condEntropy_nonneg_local _; exact le_rfl
    -- Show LHS `≤ (1 - ε)^(2L) * maskExpect ε (fun e => f_r (maskW0 off L r e))`:
    have hstep1 : ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world0BobView strat off L r.val tStar (tBobOf r) xye))) ≤
        maskExpect ε hε0.le hε1.le (fun e => f_r (maskW0 off L r.val e)) := by
      -- Pull `∑ tStar` outside `maskExpect`!
      have hswap_sum : maskExpect ε hε0.le hε1.le (fun e => f_r (maskW0 off L r.val e)) =
          ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            maskExpect ε hε0.le hε1.le (fun e =>
              if h : strat.schedule tStar = false ∧ maskW0 off L r.val e tStar = false then
                condEntropy ((treeLaw T).map fun xy =>
                  ((strat.noiseless (maskW0 off L r.val e)).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
                   (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val e) tStar xy) (alicePathBits hTev xy),
                    (xy.2, transcriptBefore (strat.noiseless (maskW0 off L r.val e)) tStar.val xy))))
              else 0) := by
        unfold maskExpect; exact distExpect_finset_sum _ _ _
      rw [hswap_sum]
      apply Finset.sum_le_sum; intro tStar htStar
      have htA : strat.schedule tStar = false := (Finset.mem_filter.mp htStar).2.2
      have ht_in : inBlock off L r.val tStar :=
        ⟨(Finset.mem_filter.mp htStar).2.1.1, by have := (Finset.mem_filter.mp htStar).2.1.2; omega⟩
      have ht_lt_tBob : tStar.val < (tBobOf r).val :=
        lt_of_lt_of_le (Finset.mem_filter.mp htStar).2.1.2 (htBobOf r hr).1
      -- Construct the deterministic map from `(P_odd, world0BobView)` to `((P_odd, (Y, \Pi_{< tStar}^{(e0)})), E_out)`!
      -- Wait: `world0BobView` has `((Y, E_out), Y_{B, < tBob \ {tStar}}^{(e0)})`.
      -- `E_out` determines `e0 = maskW0 off L r e`! And `(Y, Y_{B, < tStar}^{(e0)})` determines `transcriptBefore (strat.noiseless e0) tStar xy`!
      let recE0 : ({t : Fin N // ¬ inBlock off L r.val t} → Bool) → (Fin N → Bool) :=
        fun eOut t => if h : inBlock off L r.val t then false else eOut ⟨t, h⟩
      have hrecE0 : ∀ e : Fin N → Bool, recE0 (fun t => e t.1) = maskW0 off L r.val e := by
        intro e; funext t; unfold recE0 maskW0; by_cases h : inBlock off L r.val t <;> simp [h]
      let proj : (StoppedPrefix (T / 2) ×
          ((TreeInput T 1 × ({t : Fin N // ¬ inBlock off L r.val t} → Bool)) × (Fin (tBobOf r).val → Option Bool))) →
          ((StoppedPrefix (T / 2) × (TreeInput T 1 × (Fin tStar.val → Option Bool))) ×
           ({t : Fin N // ¬ inBlock off L r.val t} → Bool)) :=
        fun q => ((q.1, (q.2.1.1, fun u => q.2.2 ⟨u.val, lt_trans u.isLt ht_lt_tBob⟩)), q.2.1.2)
      have hdp1 := condEntropy_map_snd_le (P.map fun xye =>
        (strat.send xye.1.1 xye.1.2 tStar
          (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
         (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
          world0BobView strat off L r.val tStar (tBobOf r) xye))) proj
      rw [probDist_map_map] at hdp1
      -- Now conditioning on `xye.2` DOES NOT CHANGE `condEntropy` because `xye.2` only enters via `eOut` (which is already conditioned on!)
      -- Actually, even simpler: `eOut` is a deterministic function of `xye.2`, AND `(U, P_odd, Y, Y_{B, < tStar}^{(e0)})`
      -- depends on `xye.2` ONLY through `eOut` (since `e0 = recE0 eOut`)!
      -- So adding `xye.2` to the conditioning leaves `condEntropy` UNCHANGED (by `condEntropy_drop_indep` or direct equality)!
      -- Wait: `H(U | A, E_out) = E_{e}[H(U(e0) | A(e0))]` directly by `condEntropy_eq_expect` (since `E_in` is independent of `(X, Y, E_out)`!)
      -- Actually: `H(U | A, E_out) ≥ H(U | A, E)` goes the WRONG way! We need `H(U | A, E_out) = H(U | A, E)`!
      -- Let's prove `H(U | A, E_out) = E_e[H(U(e0) | A(e0))]` in 10 lines using `mask_split_prob`!
      have hcond_eq_mask : condEntropy (P.map ((fun p : Bool × _ => (p.1, proj p.2)) ∘ fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world0BobView strat off L r.val tStar (tBobOf r) xye)))) =
          maskExpect ε hε0.le hε1.le (fun e =>
            condEntropy ((treeLaw T).map fun xy =>
              (strat.send xy.1 xy.2 tStar
                (strat.run xy.1 xy.2 (maskW0 off L r.val e) tStar.val tStar.isLt.le),
               (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val e) tStar xy) (alicePathBits hTev xy),
                (xy.2, fun u : Fin tStar.val => heardBob strat (xy, maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩))))) := by
        -- Notice `((fun p => (p.1, proj p.2)) ∘ ...) xye` depends on `xye.2` ONLY via `eOut := fun t => xye.2 t.1`!
        -- So we can factor `P = treeLaw.prod (iidDist)` and compare `condEntropy` with `E_e[condEntropy]`!
        -- Even cleaner: by `condEntropy_jointLaw_eq_maskExpect`, RHS = `condEntropy (P.map fun xye => (U(e0), (A(e0), xye.2)))`!
        -- And `E_in := fun t : blockFinset => xye.2 t.1` is INDEPENDENT of `(U(e0), A(e0), E_out)`!
        -- So `condEntropy_drop_indep` gives `H(U(e0) | A(e0), E_out) = H(U(e0) | A(e0), E_out, E_in) = H(U(e0) | A(e0), E)`!
        let S : Finset (Fin N) := blockFinset off L r.val
        let eqvE : (Fin N → Bool) ≃ ({t : Fin N // t ∈ S} → Bool) × ({t : Fin N // ¬ inBlock off L r.val t} → Bool) :=
          { toFun := fun e => (fun t => e t.1, fun t => e t.1)
            invFun := fun p t => if h : t ∈ S then p.1 ⟨t, h⟩ else p.2 ⟨t, by simpa [S, blockFinset] using h⟩
            left_inv := fun e => by funext t; by_cases h : t ∈ S <;> simp [h]
            right_inv := fun ⟨eS, eC⟩ => by
              apply Prod.ext
              · funext t; simp [t.2]
              · funext t; have hns : t.1 ∉ S := by simpa [S, blockFinset] using t.2
                simp [hns] }
        -- Express `iidDist` as `P_in.prod P_out` via `eqvE`, then use `condEntropy_drop_indep`!
        -- Wait: even faster (zero `P_in.prod P_out` boilerplate!): `condEntropy_jointLaw_eq_maskExpect` ALREADY gives
        -- `RHS = condEntropy (P.map fun xye => (U(e0), ((A(e0), eOut), xye.2)))` — and we prove `LHS = RHS` directly
        -- by checking `condDist` at `(a, eOut)` equals `condDist` at `((a, eOut), e)` for every `e` extending `eOut`!
        have hrhs_eq : maskExpect ε hε0.le hε1.le (fun e =>
            condEntropy ((treeLaw T).map fun xy =>
              (strat.send xy.1 xy.2 tStar
                (strat.run xy.1 xy.2 (maskW0 off L r.val e) tStar.val tStar.isLt.le),
               (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val e) tStar xy) (alicePathBits hTev xy),
                (xy.2, fun u : Fin tStar.val => heardBob strat (xy, maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩))))) =
          condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 tStar
              (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
             ((stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
               (xye.1.2, fun u : Fin tStar.val => heardBob strat (xye.1, maskW0 off L r.val xye.2) ⟨u.val, lt_trans u.isLt tStar.isLt⟩)),
              xye.2))) :=
          (condEntropy_jointLaw_eq_maskExpect hε0.le hε1.le _ _).symm
        rw [hrhs_eq]
        -- Simplify LHS map function:
        have hlhs_fn : ((fun p : Bool × _ => (p.1, proj p.2)) ∘ fun xye =>
            (strat.send xye.1.1 xye.1.2 tStar
              (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
             (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
              world0BobView strat off L r.val tStar (tBobOf r) xye))) =
            (fun xye =>
              (strat.send xye.1.1 xye.1.2 tStar
                (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
               ((stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
                 (xye.1.2, fun u : Fin tStar.val => heardBob strat (xye.1, maskW0 off L r.val xye.2) ⟨u.val, lt_trans u.isLt tStar.isLt⟩)),
                fun t : {t : Fin N // ¬ inBlock off L r.val t} => xye.2 t.1))) := by
          funext xye; dsimp only [Function.comp_def, proj, world0BobView]
          congr 1; congr 1; congr 1; congr 1; funext u
          have hne : u.val ≠ tStar.val := ne_of_lt u.isLt
          rw [if_neg hne]
        rw [hlhs_fn]
        -- Now prove `condEntropy (P.map (U(e0), (A(e0), eOut))) = condEntropy (P.map (U(e0), (A(e0), e)))`!
        -- `≤` is `condEntropy_map_snd_le` (Wait: `eOut` is a function of `e`, so `RHS ≤ LHS`!).
        -- For `LHS ≤ RHS`, expand both with `condEntropy_eq_expect` and show `condDist` at `(a, eOut)` = `condDist` at `(a, e)`!
        rw [condEntropy_eq_expect, condEntropy_eq_expect, probDist_map_snd, probDist_map_snd, distExpect_map, distExpect_map]
        unfold distExpect
        apply Finset.sum_congr rfl; intro ⟨xy, e⟩ _
        by_cases hP0 : P.pmf (xy, e) = 0
        · simp [hP0]
        have hP_pos : 0 < P.pmf (xy, e) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hP0)
        apply congrArg (P.pmf (xy, e) * ·); apply congrArg shannonEntropy
        -- Set abbreviations for the functions of `(xy, eOut)`:
        let eOut (e' : Fin N → Bool) : {t : Fin N // ¬ inBlock off L r.val t} → Bool := fun t => e' t.1
        let fU (xy' : TreeInput T 0 × TreeInput T 1) (e' : Fin N → Bool) : Bool :=
          strat.send xy'.1 xy'.2 tStar (strat.run xy'.1 xy'.2 (maskW0 off L r.val e') tStar.val tStar.isLt.le)
        let fA (xy' : TreeInput T 0 × TreeInput T 1) (e' : Fin N → Bool) :=
          (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val e') tStar xy') (alicePathBits hTev xy'),
           (xy'.2, fun u : Fin tStar.val => heardBob strat (xy', maskW0 off L r.val e') ⟨u.val, lt_trans u.isLt tStar.isLt⟩))
        have hdep : ∀ xy' e1 e2, eOut e1 = eOut e2 → fU xy' e1 = fU xy' e2 ∧ fA xy' e1 = fA xy' e2 := by
          intro xy' e1 e2 heq
          have hm : maskW0 off L r.val e1 = maskW0 off L r.val e2 := by
            rw [← hrecE0 e1, ← hrecE0 e2]; exact congrArg recE0 heq
          exact ⟨by dsimp [fU]; rw [hm], by dsimp [fA]; rw [hm]⟩
        -- Both `condDist`s equal `condDist ((treeLaw T).map fun xy' => (fU xy' e, fA xy' e)) (fA xy e)`!
        have hpos1 : 0 < (P.map fun xye => (fU xye.1 xye.2, (fA xye.1 xye.2, eOut xye.2))).snd.pmf (fA xy e, eOut e) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]
          have hle := Finset.single_le_sum
            (f := fun p : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
              if (fA p.1 p.2, eOut p.2) = (fA xy e, eOut e) then P.pmf p else 0)
            (fun p _ => by split_ifs; exact P.nonneg _; exact le_rfl) (Finset.mem_univ (xy, e))
          simp only [↓reduceIte] at hle; exact lt_of_lt_of_le hP_pos (by convert hle)
        have hpos2 : 0 < (P.map fun xye => (fU xye.1 xye.2, (fA xye.1 xye.2, xye.2))).snd.pmf (fA xy e, e) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]
          have hle := Finset.single_le_sum
            (f := fun p : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
              if (fA p.1 p.2, p.2) = (fA xy e, e) then P.pmf p else 0)
            (fun p _ => by split_ifs; exact P.nonneg _; exact le_rfl) (Finset.mem_univ (xy, e))
          simp only [↓reduceIte] at hle; exact lt_of_lt_of_le hP_pos (by convert hle)
        -- Sum of `iidDist.pmf e'` over `{e' | eOut e' = eOut e}` is `P_out(eOut e) > 0`:
        set cOut := ∑ e' : Fin N → Bool, if eOut e' = eOut e then (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N).pmf e' else 0
        have he_pmf_pos : 0 < (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N).pmf e := by
          by_contra hle; push Not at hle
          have h0 : (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N).pmf e = 0 :=
            le_antisymm hle (ProbDist.nonneg _ _)
          have : P.pmf (xy, e) = 0 := by simp [P, jointLaw, ProbDist.prod, h0]
          linarith
        have hcOut_pos : 0 < cOut := by
          have hle := Finset.single_le_sum
            (f := fun e' : Fin N → Bool => if eOut e' = eOut e then (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N).pmf e' else 0)
            (fun e' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl) (Finset.mem_univ e)
          simp only [↓reduceIte] at hle; exact lt_of_lt_of_le he_pmf_pos hle
        apply probDist_eq_of_pmf'; intro u
        rw [condDist_pmf _ hpos1, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
        -- Factor both numerators and denominators into `(treeLaw sum) * (cOut or iid.pmf e)`!
        have hnum1 : (P.map fun xye => (fU xye.1 xye.2, (fA xye.1 xye.2, eOut xye.2))).pmf (u, (fA xy e, eOut e)) =
            ((treeLaw T).map fun xy' => (fU xy' e, fA xy' e)).pmf (u, fA xy e) * cOut := by
          simp only [ProbDist.map, P, jointLaw, ProbDist.prod, cOut, Finset.sum_mul, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro xy' _
          apply Finset.sum_congr rfl; intro e' _
          by_cases he' : eOut e' = eOut e
          · have ⟨h1, h2⟩ := hdep xy' e' e he'
            by_cases hUA : (fU xy' e, fA xy' e) = (u, fA xy e)
            · have hp : (fU xy' e', (fA xy' e', eOut e')) = (u, (fA xy e, eOut e)) := by
                rw [h1, h2, he']; rw [Prod.mk.injEq] at hUA ⊢; exact ⟨hUA.1, Prod.ext hUA.2 rfl⟩
              rw [if_pos hp, if_pos hUA, if_pos he']
            · have hp : (fU xy' e', (fA xy' e', eOut e')) ≠ (u, (fA xy e, eOut e)) := fun hh => by
                rw [h1, h2, Prod.mk.injEq, Prod.mk.injEq] at hh
                exact hUA (Prod.ext hh.1 hh.2.1)
              rw [if_neg hp, if_neg hUA, zero_mul]
          · have hp : (fU xy' e', (fA xy' e', eOut e')) ≠ (u, (fA xy e, eOut e)) := fun hh =>
              he' (congrArg (fun q : Bool × (_ × _) => q.2.2) hh)
            rw [if_neg hp, if_neg he', mul_zero]
        have hden1 : (P.map fun xye => (fA xye.1 xye.2, eOut xye.2)).pmf (fA xy e, eOut e) =
            ((treeLaw T).map fun xy' => fA xy' e).pmf (fA xy e) * cOut := by
          simp only [ProbDist.map, P, jointLaw, ProbDist.prod, cOut, Finset.sum_mul, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro xy' _
          apply Finset.sum_congr rfl; intro e' _
          by_cases he' : eOut e' = eOut e
          · have h2 := (hdep xy' e' e he').2
            by_cases hA' : fA xy' e = fA xy e
            · have hp : (fA xy' e', eOut e') = (fA xy e, eOut e) := Prod.ext (h2.trans hA') he'
              rw [if_pos hp, if_pos hA', if_pos he']
            · have hp : (fA xy' e', eOut e') ≠ (fA xy e, eOut e) := fun hh => hA' (h2.symm.trans (congrArg Prod.fst hh))
              rw [if_neg hp, if_neg hA', zero_mul]
          · have hp : (fA xy' e', eOut e') ≠ (fA xy e, eOut e) := fun hh => he' (congrArg Prod.snd hh)
            rw [if_neg hp, if_neg he', mul_zero]
        have hnum2 : (P.map fun xye => (fU xye.1 xye.2, (fA xye.1 xye.2, xye.2))).pmf (u, (fA xy e, e)) =
            ((treeLaw T).map fun xy' => (fU xy' e, fA xy' e)).pmf (u, fA xy e) *
            (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N).pmf e := by
          simp only [ProbDist.map, P, jointLaw, ProbDist.prod, Finset.sum_mul]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro xy' _
          rw [Finset.sum_eq_single e]
          · by_cases hUA : (fU xy' e, fA xy' e) = (u, fA xy e)
            · have hp : (fU xy' e, (fA xy' e, e)) = (u, (fA xy e, e)) := by
                rw [Prod.mk.injEq] at hUA ⊢; exact ⟨hUA.1, Prod.ext hUA.2 rfl⟩
              rw [if_pos hp, if_pos hUA]
            · have hp : (fU xy' e, (fA xy' e, e)) ≠ (u, (fA xy e, e)) := fun hh => by
                rw [Prod.mk.injEq, Prod.mk.injEq] at hh
                exact hUA (Prod.ext hh.1 hh.2.1)
              rw [if_neg hp, if_neg hUA, zero_mul]
          · intro e' _ hne
            have hp : (fU xy' e', (fA xy' e', e')) ≠ (u, (fA xy e, e)) := fun hh => hne (congrArg (fun q : Bool × (_ × _) => q.2.2) hh)
            rw [if_neg hp]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have hden2 : (P.map fun xye => (fA xye.1 xye.2, xye.2)).pmf (fA xy e, e) =
            ((treeLaw T).map fun xy' => fA xy' e).pmf (fA xy e) *
            (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N).pmf e := by
          simp only [ProbDist.map, P, jointLaw, ProbDist.prod, Finset.sum_mul]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro xy' _
          rw [Finset.sum_eq_single e]
          · by_cases hA' : fA xy' e = fA xy e
            · have hp : (fA xy' e, e) = (fA xy e, e) := Prod.ext hA' rfl
              rw [if_pos hp, if_pos hA']
            · have hp : (fA xy' e, e) ≠ (fA xy e, e) := fun hh => hA' (congrArg Prod.fst hh)
              rw [if_neg hp, if_neg hA', zero_mul]
          · intro e' _ hne
            have hp : (fA xy' e', e') ≠ (fA xy e, e) := fun hh => hne (congrArg Prod.snd hh)
            rw [if_neg hp]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hnum1, hden1, hnum2, hden2, mul_div_mul_right _ _ hcOut_pos.ne', mul_div_mul_right _ _ he_pmf_pos.ne']
      refine hdp1.trans (hcond_eq_mask.le.trans ?_)
      apply distExpect_mono; intro e
      have he0_t : maskW0 off L r.val e tStar = false := by simp [maskW0, ht_in]
      rw [dif_pos ⟨htA, he0_t⟩]
      -- Use `send_eq_noiseless_transcript` and `transcriptBefore_of_bobView` (`(Y, Y_{B, < tStar}^{(e0)})` determines `\Pi_{< tStar}^{(e0)}`)!
      have hsend : ∀ xy : TreeInput T 0 × TreeInput T 1,
          strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 (maskW0 off L r.val e) tStar.val tStar.isLt.le) =
          (strat.noiseless (maskW0 off L r.val e)).transcript xy.1 xy.2 ⟨tStar, he0_t⟩ :=
        fun xy => send_eq_noiseless_transcript strat (maskW0 off L r.val e) xy tStar he0_t
      simp_rw [hsend]
      let recTr : (StoppedPrefix (T / 2) × (TreeInput T 1 × (Fin tStar.val → Option Bool))) →
          (StoppedPrefix (T / 2) × (TreeInput T 1 × (DeliveredBefore (maskW0 off L r.val e) tStar.val → Bool))) :=
        fun q =>
          if h : ∃ xy : TreeInput T 0 × TreeInput T 1,
              (xy.2, fun u : Fin tStar.val => heardBob strat (xy, maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩) = q.2 then
            (q.1, (q.2.1, transcriptBefore (strat.noiseless (maskW0 off L r.val e)) tStar.val (Classical.choose h)))
          else (q.1, (q.2.1, fun _ => false))
      have hdp2 := condEntropy_map_snd_le ((treeLaw T).map fun xy =>
        ((strat.noiseless (maskW0 off L r.val e)).transcript xy.1 xy.2 ⟨tStar, he0_t⟩,
         (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val e) tStar xy) (alicePathBits hTev xy),
          (xy.2, fun u : Fin tStar.val => heardBob strat (xy, maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩)))) recTr
      rw [probDist_map_map] at hdp2
      have hcomp2 : ((fun p : Bool × _ => (p.1, recTr p.2)) ∘ fun xy =>
          ((strat.noiseless (maskW0 off L r.val e)).transcript xy.1 xy.2 ⟨tStar, he0_t⟩,
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val e) tStar xy) (alicePathBits hTev xy),
            (xy.2, fun u : Fin tStar.val => heardBob strat (xy, maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩)))) =
          (fun xy =>
            ((strat.noiseless (maskW0 off L r.val e)).transcript xy.1 xy.2 ⟨tStar, he0_t⟩,
             (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val e) tStar xy) (alicePathBits hTev xy),
              (xy.2, transcriptBefore (strat.noiseless (maskW0 off L r.val e)) tStar.val xy)))) := by
        funext xy; dsimp only [Function.comp_def, recTr]
        have hex : ∃ xy' : TreeInput T 0 × TreeInput T 1,
            (xy'.2, fun u : Fin tStar.val => heardBob strat (xy', maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩) =
            (xy.2, fun u : Fin tStar.val => heardBob strat (xy, maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩) := ⟨xy, rfl⟩
        rw [dif_pos hex]
        have hspec := Classical.choose_spec hex
        have htr := transcriptBefore_of_bobView strat (maskW0 off L r.val e) tStar (Classical.choose hex) xy
          (congrArg Prod.fst hspec) (fun u => congrFun (congrArg Prod.snd hspec) u)
        rw [htr]
      rw [hcomp2] at hdp2; exact hdp2
    exact (mul_le_mul_of_nonneg_left hstep1 hpow_pos.le).trans (maskW0_expect_le hε0.le hε1.le off L r.val hr_bound f_r hfr_nn)
  -- Sum `hper_r` over `r ∈ goodBlocksSafe`:
  have hsum_r := Finset.sum_le_sum hper_r
  have hrew_r : ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
      maskExpect ε hε0.le hε1.le (fun e =>
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          if h : strat.schedule tStar = false ∧ e tStar = false then
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
                (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
          else 0) =
      maskExpect ε hε0.le hε1.le (fun e =>
        ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
          ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
            if h : strat.schedule tStar = false ∧ e tStar = false then
              condEntropy ((treeLaw T).map fun xy =>
                ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
                 (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
                  (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
            else 0) := (distExpect_finset_sum _ _ _).symm
  rw [hrew_r] at hsum_r
  -- For each fixed mask `e`, the disjoint union of `firstHalfAlice r` is a subset of `Finset.univ : Finset (Fin N)`,
  -- so the inner sum is bounded by `∑ tStar : Fin N, ...`!
  have hbound_e : ∀ e : Fin N → Bool,
      ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          (if h : strat.schedule tStar = false ∧ e tStar = false then
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
                (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
          else 0) ≤
      ((1 - eta0) / eta0) * offPathWasteA (strat.noiseless e) +
      condEntropy ((treeLaw T).map fun xy =>
        (heardBob strat (xy, e), ((treeProtocol T).transcript xy.1 xy.2, xy.2))) := by
    intro e
    -- Disjointness of `firstHalfAlice r` across `r`:
    have hdisj : (goodBlocksSafe strat.schedule off L K hK : Set (Fin K)).PairwiseDisjoint
        (fun r => firstHalfAlice strat.schedule off L r.val) := by
      intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro t h1 h2
      have h1in := (Finset.mem_filter.mp h1).2.1
      have h2in := (Finset.mem_filter.mp h2).2.1
      unfold inFirstHalf blockStart at h1in h2in
      have hval : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have : r1.val + 1 ≤ r2.val := hlt; nlinarith only [h1in.1, h1in.2, h2in.1, h2in.2, this]
      · have : r2.val + 1 ≤ r1.val := hgt; nlinarith only [h1in.1, h1in.2, h2in.1, h2in.2, this]
    rw [← Finset.sum_biUnion hdisj]
    have hall_le : ∑ tStar ∈ (goodBlocksSafe strat.schedule off L K hK).biUnion (fun r => firstHalfAlice strat.schedule off L r.val),
        (if h : strat.schedule tStar = false ∧ e tStar = false then
          condEntropy ((treeLaw T).map fun xy =>
            ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
             (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
              (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
        else 0) ≤
        ∑ tStar : Fin N,
          (if h : strat.schedule tStar = false ∧ e tStar = false then
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
                (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
          else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun tStar => by split_ifs; exact condEntropy_nonneg_local _; exact le_rfl
    -- Split each `tStar` term into `(H(U | P_odd, Y, \Pi) - H(U | P, Y, \Pi)) + H(U | P, Y, \Pi)`:
    have hsplit_sum : ∑ tStar : Fin N,
        (if h : strat.schedule tStar = false ∧ e tStar = false then
          condEntropy ((treeLaw T).map fun xy =>
            ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
             (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
              (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
        else 0) ≤
        (∑ tStar : Fin N,
          if h : strat.schedule tStar = false ∧ e tStar = false then
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
                (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy)))) -
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               ((treeProtocol T).transcript xy.1 xy.2,
                (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
          else 0) +
        (∑ tStar : Fin N,
          if h : strat.schedule tStar = false ∧ e tStar = false then
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               ((treeProtocol T).transcript xy.1 xy.2,
                (xy.2, fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩))))
          else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro tStar _
      by_cases h : strat.schedule tStar = false ∧ e tStar = false
      · rw [dif_pos h, dif_pos h, dif_pos h]
        -- Need `H(U | P, Y, \Pi_{< tStar}) ≤ H(U | P, Y, Y_{B, < tStar})`?
        -- WAIT: `(Y, Y_{B, < tStar})` determines `\Pi_{< tStar}` (by `transcriptBefore_of_bobView`),
        -- so `H(U | P, Y, Y_{B, < tStar}) ≤ H(U | P, Y, \Pi_{< tStar})` — AND conversely `\Pi_{< tStar}`
        -- determines `Y_{B, < tStar}` (since `e` is FIXED: `heardBob u = some (transcript u)` if `s_u = A ∧ e_u = 0`, else `none`)!
        -- So they are EQUAL! Let's prove `H(U | P, Y, \Pi) ≤ H(U | P, Y, Y_{B, < tStar})` via `recHB`!
        let recHB : ((Fin T → Bool) × (TreeInput T 1 × (DeliveredBefore e tStar.val → Bool))) →
            ((Fin T → Bool) × (TreeInput T 1 × (Fin tStar.val → Option Bool))) :=
          fun q => (q.1, (q.2.1, fun u =>
            if hu : strat.schedule ⟨u.val, lt_trans u.isLt tStar.isLt⟩ = false ∧ e ⟨u.val, lt_trans u.isLt tStar.isLt⟩ = false then
              some (q.2.2 ⟨⟨⟨u.val, lt_trans u.isLt tStar.isLt⟩, hu.2⟩, u.isLt⟩)
            else none))
        have hdp := condEntropy_map_snd_le ((treeLaw T).map fun xy =>
          ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
           ((treeProtocol T).transcript xy.1 xy.2,
            (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy)))) recHB
        rw [probDist_map_map] at hdp
        have hcomp : ((fun p : Bool × _ => (p.1, recHB p.2)) ∘ fun xy =>
            ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
             ((treeProtocol T).transcript xy.1 xy.2,
              (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy)))) =
            (fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               ((treeProtocol T).transcript xy.1 xy.2,
                (xy.2, fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩)))) := by
          funext xy; dsimp only [Function.comp_def, recHB]
          congr 1; congr 1; congr 1; funext u
          set v : Fin N := ⟨u.val, lt_trans u.isLt tStar.isLt⟩
          by_cases hu : strat.schedule v = false ∧ e v = false
          · rw [dif_pos hu]
            change some ((strat.noiseless e).transcript xy.1 xy.2 ⟨v, hu.2⟩) = heardBob strat (xy, e) v
            unfold heardBob heard
            simp only [Fin.castLE_refl, hu.1, Bool.false_eq_true, ↓reduceIte]
            have h1 := strat.run_castLE xy.1 xy.2 e v.isLt le_rfl (Fin.last v.val)
            have hcast : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
            rw [hcast] at h1; rw [h1, strat.run_last]
            simp only [hu.2, Bool.false_eq_true, ↓reduceIte]
            exact congrArg some (send_eq_noiseless_transcript strat e xy v hu.2).symm
          · rw [dif_neg hu]
            change none = heardBob strat (xy, e) v
            unfold heardBob heard
            by_cases hs : strat.schedule v = false
            · have hev : e v = true := Bool.eq_true_of_not_eq_false (fun h0 => hu ⟨hs, h0⟩)
              simp only [Fin.castLE_refl, hs, Bool.false_eq_true, ↓reduceIte]
              have h1 := strat.run_castLE xy.1 xy.2 e v.isLt le_rfl (Fin.last v.val)
              have hcast : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
              rw [hcast] at h1; rw [h1, strat.run_last]
              simp only [hev, ↓reduceIte]
            · have hsT : strat.schedule v = true := Bool.eq_true_of_not_eq_false hs
              simp only [Fin.castLE_refl, hsT, ↓reduceIte]
        rw [hcomp] at hdp; linarith
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
    exact hall_le.trans (hsplit_sum.trans (add_le_add
      (fixed_mask_sum_future_mi_le_offPathWasteA hTev strat e)
      (fixed_mask_heardBob_chain_rule strat e)))
  -- Take `maskExpect ε` of `hbound_e` and apply Lemma 3 (`global_entropy_and_offpath_budgets`)!
  have hbud := global_entropy_and_offpath_budgets hε0.le hε1.le hTev strat herr hδ1
  dsimp only at hbud
  have hoff_le : maskExpect ε hε0.le hε1.le (fun e => offPathWasteA (strat.noiseless e)) ≤ Δ := by
    have hnn : ∀ e, 0 ≤ offPathWasteB (strat.noiseless e) := fun e =>
      Finset.sum_nonneg fun m _ => distExpect_nonneg _ fun xy => subtreeDeficitY_nonneg _ _ _ _ _ _
    exact (distExpect_mono _ fun e => le_add_of_nonneg_right (hnn e)).trans hbud.2.1
  have hhb_le : maskExpect ε hε0.le hε1.le (fun e =>
      condEntropy ((treeLaw T).map fun xy =>
        (heardBob strat (xy, e), ((treeProtocol T).transcript xy.1 xy.2, xy.2)))) ≤ Δ := by
    rw [← condEntropy_jointLaw_eq_maskExpect hε0.le hε1.le
      (fun xy e => heardBob strat (xy, e))
      (fun xy _ => ((treeProtocol T).transcript xy.1 xy.2, xy.2))]
    -- Condition on `(Y, P, E_A)` instead of `((P, Y), E)` (increases `H` since `(Y, P, E_A)` is a function of `((P, Y), E)`!):
    let projE : (((Fin T → Bool) × TreeInput T 1) × (Fin N → Bool)) →
        (TreeInput T 1 × (Fin T → Bool) × ({t : Fin N // t ∈ aliceSlots strat.schedule} → Bool)) :=
      fun q => (q.1.2, (q.1.1, erasuresOn (aliceSlots strat.schedule) q.2))
    have hdp := condEntropy_map_snd_le (P.map fun xye =>
      (heardBob strat xye, (((treeProtocol T).transcript xye.1.1 xye.1.2, xye.1.2), xye.2))) projE
    rw [probDist_map_map] at hdp
    dsimp only [P, projE, Function.comp_def] at hdp
    have hnnA := condEntropy_nonneg_local ((jointLaw T N ε hε0.le hε1.le).map fun xye =>
      (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2)))
    linarith [hdp, hbud.1, hnnA]
  have hη0_pos : 0 < eta0 := by unfold eta0; norm_num
  have hη0_le1 : eta0 ≤ 1 := by unfold eta0; norm_num
  have hsum_final : maskExpect ε hε0.le hε1.le (fun e =>
      ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          if h : strat.schedule tStar = false ∧ e tStar = false then
            condEntropy ((treeLaw T).map fun xy =>
              ((strat.noiseless e).transcript xy.1 xy.2 ⟨tStar, h.2⟩,
               (stoppedPrefixOf (fun _ => cutStopLen strat e tStar xy) (alicePathBits hTev xy),
                (xy.2, transcriptBefore (strat.noiseless e) tStar.val xy))))
          else 0) ≤
      ((1 - eta0) / eta0) * Δ + Δ := by
    have h1 := distExpect_mono (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) hbound_e
    rw [distExpect_add, distExpect_const_mul] at h1
    change maskExpect ε hε0.le hε1.le _ ≤
      ((1 - eta0) / eta0) * maskExpect ε hε0.le hε1.le (fun e => offPathWasteA (strat.noiseless e)) +
      maskExpect ε hε0.le hε1.le (fun e => condEntropy ((treeLaw T).map fun xy =>
        (heardBob strat (xy, e), ((treeProtocol T).transcript xy.1 xy.2, xy.2)))) at h1
    have h2 : ((1 - eta0) / eta0) * maskExpect ε hε0.le hε1.le (fun e => offPathWasteA (strat.noiseless e)) ≤
        ((1 - eta0) / eta0) * Δ :=
      mul_le_mul_of_nonneg_left hoff_le (div_nonneg (by linarith) hη0_pos.le)
    linarith [h1, h2, hhb_le]
  have hsimp : ((1 - eta0) / eta0) * Δ + Δ = Δ / eta0 := by field_simp [hη0_pos.ne']; ring
  linarith [hsum_r, hsum_final, hsimp]

/-- **Lemma 7 (`lem:causality`): Full Averaged World-1 Mutual Information Lower Bound (`main.tex` eq. (451)–(452)).**
For any `ε ∈ (0, 1)`, even `T`, even `L ≥ 2`, `off + 2 * L * K ≤ N`, strategy `strat` with `avgTreeError ≤ δ ≤ 1/2`,
any choice of second-half Bob slots `tBobOf r ∈ B_r^{second}`, and `R_good' := goodBlocksSafe` (with `K' = |R_good'| > 0`):
letting `bar_ζ := (1 / K') * ∑ r ∈ R_good', blockZeta r`,
```
1 - 2 * (binaryEntropy bar_ζ + bar_ζ)
  - (2 / (K' * L * (1 - ε)^(2L))) * (L + (L + 1) * Δ / (1 - ε) + Δ / eta0)
≤ (1 / K') * ∑ r ∈ R_good', (2 / L) * ∑ tStar ∈ firstHalfAlice r, I_1(r, tStar, tBobOf r).
``` -/
theorem lemma7_avg_world1_mi {T N L K off : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hTev : Even T) (hLeven : Even L) (hL : 2 ≤ L)
    (hK : off + 2 * L * K ≤ N)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε0.le hε1.le ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (tBobOf : Fin K → Fin N)
    (htBobOf : ∀ r ∈ goodBlocksSafe strat.schedule off L K hK, inSecondHalf off L r.val (tBobOf r))
    (hK'_pos : 0 < (goodBlocksSafe strat.schedule off L K hK).card) :
    let Δ := (N : ℝ) * (1 - ε) - (T : ℝ) + 2 * δ * (T : ℝ) + 2 * binaryEntropy δ
    let P := jointLaw T N ε hε0.le hε1.le
    let R' := goodBlocksSafe strat.schedule off L K hK
    let bar_ζ := (1 / (R'.card : ℝ)) * ∑ r ∈ R', blockZeta strat off L K hK r hε0.le hε1.le
    1 - 2 * (binaryEntropy bar_ζ + bar_ζ) -
      (2 / ((R'.card : ℝ) * (L : ℝ) * (1 - ε) ^ (2 * L))) *
        ((L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) + Δ / eta0) ≤
    (1 / (R'.card : ℝ)) * ∑ r ∈ R', (2 / (L : ℝ)) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
      (condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           world1BobView strat off L r.val tStar (tBobOf r) xye)) -
       condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world1BobView strat off L r.val tStar (tBobOf r) xye)))) := by
  intro Δ P R' bar_ζ
  have hK'_r : (0 : ℝ) < (R'.card : ℝ) := by exact_mod_cast hK'_pos
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h1m_pos : 0 < 1 - ε := by linarith
  have hpow_pos : 0 < (1 - ε) ^ (2 * L) := pow_pos h1m_pos _
  -- Step 1: Apply pointwise World-0 → World-1 transfer `world0_local_causality_and_transfer` to every `(r, tStar)`:
  have htr : ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
      ((condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           world0BobView strat off L r.val tStar (tBobOf r) xye)) -
        condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world0BobView strat off L r.val tStar (tBobOf r) xye)))) -
       2 * (binaryEntropy (distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1)) +
            distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1))) ≤
      ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        (condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           world1BobView strat off L r.val tStar (tBobOf r) xye)) -
         condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world1BobView strat off L r.val tStar (tBobOf r) xye)))) := by
    apply Finset.sum_le_sum; intro r hr
    apply Finset.sum_le_sum; intro tStar htStar
    exact world0_local_causality_and_transfer hε0 hε1 hTev hK strat r tStar htStar (tBobOf r) (htBobOf r hr)
  -- Step 2: Combine `world0_term1_sum_le` and `world0_term2_sum_le`:
  have ht1 := world0_term1_sum_le hε0 hε1 hTev hLeven hL hK strat herr hδ1 tBobOf htBobOf
  have ht2 := world0_term2_sum_le hε0 hε1 hTev hLeven hL hK strat herr hδ1 tBobOf htBobOf
  -- Card of `firstHalfAlice r` is `L / 2` for every `r ∈ R'`:
  have hcard_half : ∀ r ∈ R', ((firstHalfAlice strat.schedule off L r.val).card : ℝ) = (L : ℝ) / 2 := by
    intro r hr
    have hc := firstHalfAlice_card strat.schedule off L K hLeven hL hK (Finset.mem_filter.mp hr).1
    obtain ⟨m, rfl⟩ := hLeven
    have : (m + m) / 2 = m := by omega
    rw [hc, this]; push_cast; ring
  have hones : ∑ r ∈ R', ∑ _tStar ∈ firstHalfAlice strat.schedule off L r.val, (1 : ℝ) =
      (R'.card : ℝ) * ((L : ℝ) / 2) := by
    trans (∑ r ∈ R', ((L : ℝ) / 2))
    · apply Finset.sum_congr rfl; intro r hr
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_half r hr]
    · rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 3: Jensen's inequality (`binaryEntropy_concaveOn`) on the `(r, tStar)`-average of `ζ(r, tStar)`:
  -- Note `ζ(r, tStar) ∈ [0, 1]` and its average over `r ∈ R'` and `tStar ∈ firstHalfAlice r` equals `bar_ζ`!
  let ζ_rt (r : Fin K) (tStar : Fin N) : ℝ :=
    distExpect P (fun xye => if blockAgreeEvent hK strat r tStar xye then (0 : ℝ) else 1)
  have hζ_avg : ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val, ζ_rt r tStar =
      (R'.card : ℝ) * ((L : ℝ) / 2) * bar_ζ := by
    have hper : ∀ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val, ζ_rt r tStar =
        ((L : ℝ) / 2) * blockZeta strat off L K hK r hε0.le hε1.le := by
      intro r hr
      unfold blockZeta
      rw [hcard_half r hr]
      have hL2_ne : ((L : ℝ) / 2) ≠ 0 := by linarith
      field_simp [hL2_ne]
      apply Finset.sum_congr rfl; intro tStar _
      unfold ζ_rt blockAgreeEvent distExpect
      apply Finset.sum_congr rfl; intro xye _
      by_cases h : heardAliceBlock strat off L K hK r (xye.1, maskW1 off L r.val xye.2 tStar) =
          heardAliceBlock strat off L K hK r (xye.1, maskW0 off L r.val xye.2) <;> simp [h, P]
    rw [Finset.sum_congr rfl hper, ← Finset.mul_sum]
    dsimp only [bar_ζ]; field_simp [hK'_r.ne']
  have hζ_conc : ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val, binaryEntropy (ζ_rt r tStar) ≤
      (R'.card : ℝ) * ((L : ℝ) / 2) * binaryEntropy bar_ζ := by
    let S_all := R'.sigma (fun r => firstHalfAlice strat.schedule off L r.val)
    have hS_card : (S_all.card : ℝ) = (R'.card : ℝ) * ((L : ℝ) / 2) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      trans (∑ r ∈ R', ((L : ℝ) / 2))
      · exact Finset.sum_congr rfl fun r hr => hcard_half r hr
      · rw [Finset.sum_const, nsmul_eq_mul]
    have hS_pos : (0 : ℝ) < (S_all.card : ℝ) := by rw [hS_card]; positivity
    have hj := binaryEntropy_concaveOn.le_map_sum (t := S_all)
      (w := fun _ => (1 : ℝ) / (S_all.card : ℝ))
      (p := fun q => ζ_rt q.1 q.2)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hS_pos.ne'])
      (fun q _ => ⟨distExpect_nonneg _ fun _ => by split_ifs <;> norm_num,
        (distExpect_mono _ fun _ => by split_ifs <;> norm_num).trans (distExpect_const _ 1).le⟩)
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
    have hsum_sig : ∑ q ∈ S_all, ζ_rt q.1 q.2 = (S_all.card : ℝ) * bar_ζ := by
      rw [Finset.sum_sigma, hζ_avg, hS_card]
    have hsum_sig_h : ∑ q ∈ S_all, binaryEntropy (ζ_rt q.1 q.2) =
        ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val, binaryEntropy (ζ_rt r tStar) :=
      Finset.sum_sigma _ _ _
    rw [hsum_sig, hsum_sig_h] at hj
    have hmul : (1 : ℝ) / (S_all.card : ℝ) * ((S_all.card : ℝ) * bar_ζ) = bar_ζ := by
      field_simp [hS_pos.ne']
    rw [hmul] at hj
    have hmul2 := mul_le_mul_of_nonneg_left hj hS_pos.le
    rw [← mul_assoc, mul_one_div_cancel hS_pos.ne', one_mul] at hmul2
    rwa [hS_card] at hmul2
  -- Combine Steps 1–3 and divide by `R'.card * (L / 2)`!
  have hcomb : (R'.card : ℝ) * ((L : ℝ) / 2) * (1 - 2 * (binaryEntropy bar_ζ + bar_ζ)) -
      (1 / (1 - ε) ^ (2 * L)) * ((L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) + Δ / eta0) ≤
      ∑ r ∈ R', ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        (condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           world1BobView strat off L r.val tStar (tBobOf r) xye)) -
         condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world1BobView strat off L r.val tStar (tBobOf r) xye)))) := by
    have hdist1 : (1 / (1 - ε) ^ (2 * L)) * ((L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) + Δ / eta0) =
        (1 / (1 - ε) ^ (2 * L)) * ((L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε)) +
        (1 / (1 - ε) ^ (2 * L)) * (Δ / eta0) := by ring
    have hdist2 : (R'.card : ℝ) * ((L : ℝ) / 2) * (1 - 2 * (binaryEntropy bar_ζ + bar_ζ)) =
        (R'.card : ℝ) * ((L : ℝ) / 2) - 2 * ((R'.card : ℝ) * ((L : ℝ) / 2) * binaryEntropy bar_ζ +
          (R'.card : ℝ) * ((L : ℝ) / 2) * bar_ζ) := by ring
    dsimp only at ht1 ht2
    dsimp only [R', P, Δ, ζ_rt] at htr hones hζ_avg hζ_conc hdist1 hdist2 ⊢
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at htr ht1 ⊢
    linarith [htr, ht1, ht2, hones, hζ_avg, hζ_conc, hdist1, hdist2]
  have hden_pos : (0 : ℝ) < (R'.card : ℝ) * ((L : ℝ) / 2) := by positivity
  have hdiv := div_le_div_of_nonneg_right hcomb hden_pos.le
  refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
  · field_simp [hK'_r.ne', hL_r.ne', hpow_pos.ne']
  · simp_rw [← Finset.mul_sum]
    field_simp [hK'_r.ne', hL_r.ne']

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
