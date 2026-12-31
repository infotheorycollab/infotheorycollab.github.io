import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorPart2

/-!
# Theorem 6 Parts 2b and 3: `(s, m, j)`-Key Theorem and Cycle / `K_{2,m}` Corollaries

This module formalizes:
- Theorem 6 Part 2b (`thm_separator_smj_key`, Eq. (16)): the `(s, m, j)`-separator key bound;
- Definitions of `Hypergraph.cycleGraph` (`C_K`, `K ≥ 4`) and `Hypergraph.completeBipartiteTwo`
  (`K_{2,m}`, `m ≥ 2`);
- Theorem 6 Part 3 (`thm_separator_cycle_corollaries`, Eqs. (17)–(19), and
  `thm_separator_k2m_converse`).
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

section SeparatorPart3

set_option maxHeartbeats 1200000 in
/-- **Theorem 6, Part 2b (Eq. (16)): `(s, m, j)`-Separator Key Bound (entropy form).** -/
theorem thm_separator_smj_key_entropy {K U T : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U T) (hvalid : sch.IsValid)
    (A C S : Finset (Fin K)) (hA : U ≤ A.card) (hCT : C.card ≤ T)
    (hSsub : S ⊆ A \ C) (hSne : S.Nonempty)
    {m : ℕ} (hm : 2 ≤ m) (P : Fin m → Finset (Fin K))
    (hPne : ∀ r : Fin m, (P r).Nonempty)
    (hPdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂))
    (hPunion : Finset.univ.biUnion P = (A \ C) \ S)
    (hnoCross : ∀ e ∈ H.edges, Disjoint e C →
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ¬Disjoint e (P r₁) → Disjoint e (P r₂))
    (J : Finset (Fin m)) (hJne : J.Nonempty) (hJne_univ : J ≠ Finset.univ)
    (E0' : Finset ↥H.edges)
    (hE0' : ∀ e ∈ E0', Disjoint e.1 C ∧ ¬Disjoint e.1 S ∧ ∀ r : Fin m, Disjoint e.1 (P r)) :
    let Esc : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ ¬Disjoint e.1 S
    let Er : Fin m → Finset ↥H.edges := fun r => Esc.filter fun e => ¬Disjoint e.1 (P r)
    let EJ' : Finset ↥H.edges := E0' ∪ J.biUnion Er
    ∑ e ∈ EJ', Hq sch.q sch.dist (sch.Z e) ≥
      ((S.card + J.card : ℕ) : ℝ) * (sch.L : ℝ) -
        HqCond sch.q sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω,
          restrictTuple (fun e ω => sch.Z e ω) EJ' ω)) := by
  classical
  intro Esc Er EJ'
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hPsubA : ∀ r : Fin m, P r ⊆ A := fun r x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1
  have hSsubA : S ⊆ A := fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1
  have hSC : Disjoint S C := Finset.disjoint_left.mpr fun x hxS hxC => (Finset.mem_sdiff.mp (hSsub hxS)).2 hxC
  have hPC : ∀ r : Fin m, Disjoint (P r) C := fun r =>
    Finset.disjoint_left.mpr fun x hxP hxC =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hxP⟩)).1).2 hxC
  have hPS : ∀ r : Fin m, Disjoint (P r) S := fun r =>
    Finset.disjoint_left.mpr fun x hxP hxS =>
      (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hxP⟩)).2 hxS
  -- Pick `r0 ∉ J` since `J ≠ Finset.univ`.
  have hr0_ex : ∃ r0 : Fin m, r0 ∉ J := by
    by_contra hall; push_neg at hall
    exact hJne_univ (Finset.eq_univ_iff_forall.mpr hall)
  rcases hr0_ex with ⟨r0, hr0_notJ⟩
  -- Abbreviations
  let Sigr (r : Fin m) (ω : sch.Omega) : Fin sch.L → sch.F := sch.Sigma (P r) ω
  let SigJ (ω : sch.Omega) : ∀ _ : ↥J, Fin sch.L → sch.F := fun r => Sigr r.1 ω
  let V (ω : sch.Omega) := (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)
  let ZEJ (ω : sch.Omega) := restrictTuple (fun e ω => sch.Z e ω) EJ' ω
  -- Step 1: `H2Cond (WSet S, SigJ) (V, D C) ≥ (S.card + J.card) * L * log2 q` via security!
  -- First, `H2Cond (WSet S, SigJ) (Sigma (A \ C), D C) = (S.card + J.card) * L * log2 q`.
  have hWS_SigJ_ind : H2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) =
      ((S.card + J.card : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
    -- Pick a representative `v0 ∈ P r0` and use `W_{v0}` to mask `Sigma (A \ C)` independently of `(WSet S, SigJ, D C)`!
    rcases hPne r0 with ⟨v0, hv0⟩
    have hv0_AC : v0 ∈ A \ C := Finset.mem_sdiff.mpr ⟨hPsubA r0 hv0, Finset.disjoint_left.mp (hPC r0) hv0⟩
    have hv0_notS : v0 ∉ S := Finset.disjoint_left.mp (hPS r0) hv0
    have hv0_notJ : ∀ r : ↥J, v0 ∉ P r.1 := fun r hv =>
      Finset.disjoint_left.mp (hPdisj r0 r.1 (fun h => hr0_notJ (h ▸ r.2))) hv0 hv
    -- Let `Rest := (A \ C) \ {v0}`, so `Sigma (A \ C) = W_{v0} + Sigma Rest` and `W_{v0} ⊥ (WSet S, SigJ, Sigma Rest, D C)`!
    -- Even simpler: prove `H2Cond (WSet S, SigJ) (D C) = (S.card + J.card) * L * log2 q` AND
    -- `I2Cond (WSet S, SigJ) (Sigma (A \ C)) (D C) = 0`!
    -- Wait: `(WSet S, SigJ)` depends only on `S ∪ J.biUnion P`, whereas `W_{v0}` is outside `S ∪ J.biUnion P ∪ C`!
    let Uset := S ∪ J.biUnion P
    have hv0_notU : v0 ∉ Uset := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hv0_notS h1
      · rcases Finset.mem_biUnion.mp h2 with ⟨r, hrJ, hvr⟩
        exact hv0_notJ ⟨r, hrJ⟩ hvr
    have hUC : Disjoint Uset C := by
      rw [Finset.disjoint_union_left]
      exact ⟨hSC, Finset.disjoint_left.mpr fun x hx hxC => by
        rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
        exact Finset.disjoint_left.mp (hPC r) hxr hxC⟩
    -- (1a) `H2Cond (WSet S, SigJ) (D C) = (S.card + J.card) * L * log2 q` by induction on `J`!
    have hH_D : H2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) (sch.D C) =
        ((S.card + J.card : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
      -- Induct on `Tset : Finset (Fin m)` for `H2Cond (WSet S, restrictTuple Sigr Tset) (D C)`!
      have hgen : ∀ Tset : Finset (Fin m),
          H2Cond sch.dist (fun ω => (sch.WSet S ω, restrictTuple Sigr Tset ω)) (sch.D C) =
          ((S.card + Tset.card : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
        intro Tset
        induction Tset using Finset.induction_on with
        | empty =>
          have h1 := sch.HqCond_WSet_D_of_disjoint C S hSC
          unfold HqCond at h1
          have h2 : H2Cond sch.dist (sch.WSet S) (sch.D C) = (S.card : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
            have := (div_eq_iff (ne_of_gt hqpos)).mp h1; linarith
          have heq := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.WSet S ω, restrictTuple Sigr ∅ ω)) (sch.WSet S) (sch.D C)
            Prod.fst (fun w => (w, fun r => False.elim (Finset.notMem_empty r.1 r.2))) rfl
            (by funext ω; exact Prod.ext rfl (funext fun r => False.elim (Finset.notMem_empty r.1 r.2)))
          simp only [Finset.card_empty, add_zero]; linarith
        | @insert r Tset hrT ih =>
          have hbij : H2Cond sch.dist (fun ω => (sch.WSet S ω, restrictTuple Sigr (insert r Tset) ω)) (sch.D C) =
              H2Cond sch.dist (fun ω => (Sigr r ω, (sch.WSet S ω, restrictTuple Sigr Tset ω))) (sch.D C) :=
            H2Cond_left_eq_of_bij sch.dist _ _ (sch.D C)
              (fun p => (p.2 ⟨r, Finset.mem_insert_self _ _⟩, (p.1, fun x => p.2 ⟨x.1, Finset.mem_insert_of_mem x.2⟩)))
              (fun p => (p.2.1, fun x => if h : x.1 = r then p.1 else p.2.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩))
              rfl (by
                funext ω; refine Prod.ext rfl (funext fun x => ?_)
                rcases x with ⟨x, hx⟩; dsimp only [Function.comp_apply, restrictTuple]
                split_ifs with h
                · subst h; rfl
                · rfl)
          have hc := H2Cond_pair_left sch.dist (Sigr r) (fun ω => (sch.WSet S ω, restrictTuple Sigr Tset ω)) (sch.D C)
          -- `Sigr r ⊥ (WSet S, restrictTuple Sigr Tset) | D C` via `I2Cond_piDist_eq_zero`!
          have hind : I2Cond sch.dist (Sigr r) (fun ω => (sch.WSet S ω, restrictTuple Sigr Tset ω)) (sch.D C) = 0 := by
            let pIdx : Finset (PrimIdx H) := (P r).image Sum.inl
            let qIdx : Finset (PrimIdx H) := (S ∪ Tset.biUnion P).image Sum.inl
            have hsep : pIdx ∩ qIdx ⊆ SecAggScheme.DIdx H C := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
              rcases Finset.mem_image.mp h1 with ⟨u, huP, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨v, hvQ, hveq⟩
              injection hveq with huv; subst huv
              rcases Finset.mem_union.mp hvQ with hS | hT
              · exact False.elim (Finset.disjoint_left.mp (hPS r) huP hS)
              · rcases Finset.mem_biUnion.mp hT with ⟨q, hqT, huq⟩
                exact False.elim (Finset.disjoint_left.mp (hPdisj r q (fun h => hrT (h ▸ hqT))) huP huq)
            let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) → (Fin sch.L → sch.F) :=
              fun p l => ∑ k ∈ (P r).attach, p ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩ l
            let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
                ((∀ _ : ↥S, Fin sch.L → sch.F) × (∀ x : ↥Tset, Fin sch.L → sch.F)) :=
              fun q =>
                (fun k => q ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, Finset.mem_union_left _ k.2, rfl⟩⟩,
                 fun x l => ∑ k ∈ (P x.1).attach, q ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x.1, x.2, k.2⟩), rfl⟩⟩ l)
            have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx (SecAggScheme.DIdx H C) hsep fP fQ
            have hfP : (fun ω => fP (restrictTuple (fun idx ω => ω idx) pIdx ω)) = Sigr r := by
              funext ω l; exact Finset.sum_attach (P r) (fun k => sch.W k ω l)
            have hfQ : (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω)) = fun ω => (sch.WSet S ω, restrictTuple Sigr Tset ω) := by
              funext ω; exact Prod.ext rfl (funext fun x => funext fun l => Finset.sum_attach (P x.1) (fun k => sch.W k ω l))
            change I2Cond sch.dist (fun ω => fP (restrictTuple (fun idx ω => ω idx) pIdx ω))
              (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω))
              (restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C)) = 0 at hi
            rw [hfP, hfQ, I2Cond_eq_sub] at hi
            rw [I2Cond_eq_sub]
            let toD : ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) →
                ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) :=
              fun d => (fun k => d ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩)⟩,
                        fun e => d ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩, rfl⟩)⟩)
            let fromD : ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) →
                ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) :=
              fun d idx => match idx with
                | ⟨Sum.inl k, hk⟩ => d.1 ⟨k, by
                    rcases Finset.mem_union.mp hk with h1 | h2
                    · rcases Finset.mem_image.mp h1 with ⟨k', hk', heq⟩; injection heq with hkk; exact hkk ▸ hk'
                    · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq⟩
                | ⟨Sum.inr e, he⟩ => d.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, by
                    rcases Finset.mem_union.mp he with h1 | h2
                    · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact nomatch heq
                    · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; injection heq with hee; subst hee; exact (Finset.mem_filter.mp he').2⟩⟩
            have hD1 : toD ∘ restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) = sch.D C := rfl
            have hD2 : fromD ∘ sch.D C = restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) := by
              funext ω idx; rcases idx with ⟨k | e, h⟩ <;> rfl
            have he1 := H2Cond_eq_of_bij sch.dist (Sigr r) (sch.D C) _ fromD toD hD2 hD1
            have he2 := H2Cond_eq_of_bij sch.dist (Sigr r)
              (fun ω => ((sch.WSet S ω, restrictTuple Sigr Tset ω), sch.D C ω))
              (fun ω => ((sch.WSet S ω, restrictTuple Sigr Tset ω), restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) ω))
              (fun p => (p.1, fromD p.2)) (fun p => (p.1, toD p.2))
              (by funext ω; exact Prod.ext rfl (congrFun hD2 ω))
              (by funext ω; exact Prod.ext rfl (congrFun hD1 ω))
            linarith
          have hSr := sch.HqCond_Sigma_D C (P r) (hPne r) (hPC r)
          unfold HqCond at hSr
          have hSr2 : H2Cond sch.dist (Sigr r) (sch.D C) = (sch.L : ℝ) * log2 sch.q :=
            (div_eq_iff (ne_of_gt hqpos)).mp hSr
          rw [I2Cond_eq_sub] at hind
          rw [Finset.card_insert_of_notMem hrT]
          push_cast at ih ⊢; linarith
      exact hgen J
    -- (1b) `I2Cond (WSet S, SigJ) (Sigma (A \ C)) (D C) = 0`:
    -- Because `H(Sigma (A \ C) | D C) = L * log2 q` and `H(Sigma (A \ C) | WSet S, SigJ, D C) = L * log2 q`
    -- (since `W_{v0}` is uniform and independent of `(WSet S, SigJ, Sigma ((A \ C) \ {v0}), D C)`!).
    have hSigAC_D : H2Cond sch.dist (sch.Sigma (A \ C)) (sch.D C) = (sch.L : ℝ) * log2 sch.q := by
      have h1 := sch.HqCond_Sigma_D C (A \ C) ⟨v0, hv0_AC⟩ disjoint_sdiff_self_left
      unfold HqCond at h1; exact (div_eq_iff (ne_of_gt hqpos)).mp h1
    have hSigAC_cond : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => ((sch.WSet S ω, SigJ ω), sch.D C ω)) =
        (sch.L : ℝ) * log2 sch.q := by
      have hle1 : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => ((sch.WSet S ω, SigJ ω), sch.D C ω)) ≤
          H2Cond sch.dist (sch.Sigma (A \ C)) (sch.D C) :=
        H2Cond_comp_right_le sch.dist (sch.Sigma (A \ C)) (fun ω => ((sch.WSet S ω, SigJ ω), sch.D C ω)) Prod.snd
      -- Condition further on `Sigma ((A \ C) \ {v0})`!
      let Rest := (A \ C).erase v0
      have hle2 : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) ≤
          H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => ((sch.WSet S ω, SigJ ω), sch.D C ω)) :=
        H2Cond_comp_right_le sch.dist (sch.Sigma (A \ C)) (fun ω => (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) Prod.snd
      -- Shift: `H(Sigma (A \ C) | Sigma Rest, WSet S, SigJ, D C) = H(W v0 | Sigma Rest, WSet S, SigJ, D C)`!
      have hshift : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) =
          H2Cond sch.dist (sch.W v0) (fun ω => (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) := by
        have hsum : ∀ ω l, sch.Sigma (A \ C) ω l = sch.W v0 ω l + sch.Sigma Rest ω l := fun ω l => by
          dsimp only [SecAggScheme.Sigma, Rest]
          exact (Finset.add_sum_erase (A \ C) (fun k => sch.W k ω l) hv0_AC).symm
        unfold H2Cond
        have hH : H2 sch.dist (fun ω => (sch.Sigma (A \ C) ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω)))) =
            H2 sch.dist (fun ω => (sch.W v0 ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω)))) := by
          apply le_antisymm
          · have h1 := H2_comp_le sch.dist
              (fun ω => (sch.W v0 ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))))
              (fun p => (fun l => p.1 l + p.2.1 l, p.2))
            have hc : ((fun p => (fun l => p.1 l + p.2.1 l, p.2)) ∘
                fun ω => (sch.W v0 ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω)))) =
                fun ω => (sch.Sigma (A \ C) ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) := by
              funext ω; exact Prod.ext (funext fun l => (hsum ω l).symm) rfl
            rw [hc] at h1; exact h1
          · have h1 := H2_comp_le sch.dist
              (fun ω => (sch.Sigma (A \ C) ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))))
              (fun p => (fun l => p.1 l - p.2.1 l, p.2))
            have hc : ((fun p => (fun l => p.1 l - p.2.1 l, p.2)) ∘
                fun ω => (sch.Sigma (A \ C) ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω)))) =
                fun ω => (sch.W v0 ω, (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) := by
              funext ω; exact Prod.ext (funext fun l => by dsimp only [Function.comp_apply]; rw [hsum ω l]; ring) rfl
            rw [hc] at h1; exact h1
        linarith
      -- `W v0` is independent of `(Sigma Rest, WSet S, SigJ, D C)` since `v0 ∉ Rest ∪ Uset ∪ C`!
      have hv0_ind : H2Cond sch.dist (sch.W v0) (fun ω => (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) =
          (sch.L : ℝ) * log2 sch.q := by
        let pIdx : Finset (PrimIdx H) := {Sum.inl v0}
        let qIdx : Finset (PrimIdx H) := (Rest ∪ Uset).image Sum.inl ∪ SecAggScheme.DIdx H C
        have hsep : pIdx ∩ qIdx ⊆ ∅ := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          rw [Finset.mem_singleton] at h1; subst h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · rcases Finset.mem_image.mp h2 with ⟨u, hu, heq⟩; injection heq with huv; subst huv
            rcases Finset.mem_union.mp hu with hR | hU
            · exact False.elim ((Finset.mem_erase.mp hR).1 rfl)
            · exact False.elim (hv0_notU hU)
          · rcases Finset.mem_union.mp h2 with hC | hE
            · rcases Finset.mem_image.mp hC with ⟨u, huC, heq⟩; injection heq with huv; subst huv
              exact False.elim ((Finset.mem_sdiff.mp hv0_AC).2 huC)
            · rcases Finset.mem_image.mp hE with ⟨_, _, heq⟩; exact nomatch heq
        let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) → (Fin sch.L → sch.F) :=
          fun p => p ⟨Sum.inl v0, Finset.mem_singleton_self _⟩
        let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
            ((Fin sch.L → sch.F) × (((∀ _ : ↥S, Fin sch.L → sch.F) × (∀ _ : ↥J, Fin sch.L → sch.F)) ×
              ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) := fun q =>
          ((fun l => ∑ k ∈ Rest.attach, q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, Finset.mem_union_left _ k.2, rfl⟩)⟩ l),
           ((fun k : ↥S => q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, Finset.mem_union_right _ (Finset.mem_union_left _ k.2), rfl⟩)⟩,
             fun r : ↥J => fun l => ∑ k ∈ (P r.1).attach, q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r.1, r.2, k.2⟩)), rfl⟩)⟩ l),
            (fun k : ↥C => q ⟨Sum.inl k.1, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩,
             fun e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C} => q ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩, rfl⟩))⟩)))
        have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx ∅ hsep fP fQ
        have hfP : (fun ω => fP (restrictTuple (fun idx ω => ω idx) pIdx ω)) = sch.W v0 := rfl
        have hfQ : (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω)) =
            fun ω => (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω)) := by
          funext ω; refine Prod.ext (funext fun l => Finset.sum_attach Rest (fun k => sch.W k ω l))
            (Prod.ext (Prod.ext rfl (funext fun r => funext fun l => Finset.sum_attach (P r.1) (fun k => sch.W k ω l))) rfl)
        change I2Cond sch.dist (fun ω => fP (restrictTuple (fun idx ω => ω idx) pIdx ω))
          (fun ω => fQ (restrictTuple (fun idx ω => ω idx) qIdx ω))
          (restrictTuple (fun idx ω => ω idx) ∅) = 0 at hi
        rw [hfP, hfQ, I2Cond_eq_sub] at hi
        have he1 : H2Cond sch.dist (sch.W v0) (restrictTuple (fun idx ω => ω idx) ∅) = H2 sch.dist (sch.W v0) := by
          have h := H2Cond_eq_of_bij sch.dist (sch.W v0) (restrictTuple (fun idx ω => ω idx) ∅) (fun _ => ())
            (fun _ => ()) (fun _ x => False.elim (Finset.notMem_empty x.1 x.2)) rfl
            (by funext ω x; exact False.elim (Finset.notMem_empty x.1 x.2))
          rw [h]; unfold H2Cond
          have h0 : H2 sch.dist (fun _ => ()) = 0 := by
            have ha := H2_nonneg sch.dist (fun _ => ())
            have hb := H2_le_log2_card sch.dist (fun _ => ())
            simp [log2] at hb; linarith
          have hp : H2 sch.dist (fun ω => (sch.W v0 ω, ())) = H2 sch.dist (sch.W v0) :=
            le_antisymm (H2_comp_le sch.dist (sch.W v0) (fun x => (x, ())))
              (H2_comp_le sch.dist (fun ω => (sch.W v0 ω, ())) Prod.fst)
          linarith
        have he2 : H2Cond sch.dist (sch.W v0) (fun ω => ((sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω)),
            restrictTuple (fun idx ω => ω idx) ∅ ω)) =
            H2Cond sch.dist (sch.W v0) (fun ω => (sch.Sigma Rest ω, ((sch.WSet S ω, SigJ ω), sch.D C ω))) :=
          H2Cond_eq_of_bij sch.dist (sch.W v0) _ _ Prod.fst
            (fun p => (p, fun x => False.elim (Finset.notMem_empty x.1 x.2))) rfl
            (by funext ω; exact Prod.ext rfl (funext fun x => False.elim (Finset.notMem_empty x.1 x.2)))
        have hW0 : H2 sch.dist (sch.W v0) = (sch.L : ℝ) * log2 sch.q := by
          have h1 := sch.HqCond_WSet_D_of_disjoint ∅ {v0} (Finset.disjoint_empty_right _)
          unfold HqCond at h1
          have h2 : H2Cond sch.dist (sch.WSet {v0}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
            have := (div_eq_iff (ne_of_gt hqpos)).mp h1; simp at this; linarith
          have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {v0}) (sch.W v0) (sch.D ∅)
            (fun f => f ⟨v0, Finset.mem_singleton_self _⟩)
            (fun w _ => w) rfl
            (by funext ω k; rcases k with ⟨k, hk⟩; have hkv := Finset.mem_singleton.mp hk; subst hkv; rfl)
          have heD : H2Cond sch.dist (sch.W v0) (sch.D ∅) = H2 sch.dist (sch.W v0) := by
            have h := H2Cond_eq_of_bij sch.dist (sch.W v0) (sch.D ∅) (fun _ => ())
              (fun _ => ()) (fun _ => (fun k => False.elim (Finset.notMem_empty k.1 k.2),
                fun e => False.elim (by
                  have he := (Finset.mem_filter.mp e.2).2
                  exact he (Finset.disjoint_empty_right _)))) rfl
              (by
                funext ω; refine Prod.ext (funext fun k => False.elim (Finset.notMem_empty k.1 k.2))
                  (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))))
            rw [h]; unfold H2Cond
            have h0 : H2 sch.dist (fun _ => ()) = 0 := by
              have ha := H2_nonneg sch.dist (fun _ => ())
              have hb := H2_le_log2_card sch.dist (fun _ => ())
              simp [log2] at hb; linarith
            have hp : H2 sch.dist (fun ω => (sch.W v0 ω, ())) = H2 sch.dist (sch.W v0) :=
              le_antisymm (H2_comp_le sch.dist (sch.W v0) (fun x => (x, ())))
                (H2_comp_le sch.dist (fun ω => (sch.W v0 ω, ())) Prod.fst)
            linarith
          linarith
        linarith
      linarith
    -- Now `I((WSet S, SigJ); Sigma (A \ C) | D C) = 0` by `I2Cond_comm`!
    have hcomm := I2Cond_comm sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) (sch.Sigma (A \ C)) (sch.D C)
    rw [I2Cond_eq_sub, I2Cond_eq_sub] at hcomm
    linarith
  -- Step 2: Delayed-dropout security gives `H2Cond (WSet S, SigJ) (V, D C) ≥ (S.card + J.card) * L * log2 q`!
  have hWS_SigJ_V : H2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) (fun ω => (V ω, sch.D C ω)) ≥
      ((S.card + J.card : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) := by
    have hsec0 := hvalid.2 A C hA hCT
    unfold I2Cond at hsec0
    -- `I(W_{H_C}; (X_{[K]}, Y_A^A) | Sigma (A \ C), D C) = 0` → `I((WSet S, SigJ); V | Sigma (A \ C), D C) = 0`!
    have hsec : I2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) V (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 := by
      have hge := I2Cond_nonneg sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) V (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω))
      have ha : I2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) V (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
          I2Cond sch.dist (sch.WSet (Finset.univ \ C)) V (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet (Finset.univ \ C)), I2Cond_eq_sub, I2Cond_eq_sub]
        let fProj : ((∀ _ : ↥(Finset.univ \ C), Fin sch.L → sch.F) × ((Fin sch.L → sch.F) ×
            ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) →
            (((∀ _ : ↥S, Fin sch.L → sch.F) × (∀ _ : ↥J, Fin sch.L → sch.F)) × ((Fin sch.L → sch.F) ×
            ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) :=
          fun p =>
            ((fun k => p.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hSC k.2⟩⟩,
              fun r l => ∑ k ∈ (P r.1).attach, p.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hPC r.1) k.2⟩⟩ l),
             p.2)
        have hcomp : fProj ∘ (fun ω => (sch.WSet (Finset.univ \ C) ω, (sch.Sigma (A \ C) ω, sch.D C ω))) =
            fun ω => ((sch.WSet S ω, SigJ ω), (sch.Sigma (A \ C) ω, sch.D C ω)) := by
          funext ω; exact Prod.ext (Prod.ext rfl (funext fun r => funext fun l => Finset.sum_attach (P r.1) (fun k => sch.W k ω l))) rfl
        have hle := H2Cond_comp_right_le sch.dist V (fun ω => (sch.WSet (Finset.univ \ C) ω, (sch.Sigma (A \ C) ω, sch.D C ω))) fProj
        rw [hcomp] at hle; linarith
      have hb : I2Cond sch.dist (sch.WSet (Finset.univ \ C)) V (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
          I2Cond sch.dist (sch.WSet (Finset.univ \ C)) (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
            (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have hle := H2Cond_comp_right_le sch.dist (sch.WSet (Finset.univ \ C))
          (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω)))
          (fun p => ((fun k : ↥A => p.1.1 k.1, p.1.2), p.2))
        change H2Cond sch.dist (sch.WSet (Finset.univ \ C))
          (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω))) ≤
          H2Cond sch.dist (sch.WSet (Finset.univ \ C)) (fun ω => (V ω, (sch.Sigma (A \ C) ω, sch.D C ω))) at hle
        linarith
      have hsec2 : I2Cond sch.dist (sch.WSet (Finset.univ \ C))
          (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
          (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 := by
        have h := hvalid.2 A C hA hCT
        unfold IqCond at h
        exact (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hqpos)
      linarith
    rw [I2Cond_eq_sub] at hsec
    have hle : H2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) (fun ω => (V ω, (sch.Sigma (A \ C) ω, sch.D C ω))) ≤
        H2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) (fun ω => (V ω, sch.D C ω)) :=
      H2Cond_comp_right_le sch.dist (fun ω => (sch.WSet S ω, SigJ ω))
        (fun ω => (V ω, (sch.Sigma (A \ C) ω, sch.D C ω))) (fun p => (p.1, p.2.2))
    linarith
  -- Step 3: Component determinacy `H(SigJ | V, D C, ZEJ) = 0`!
  -- Wait: for each `r ∈ J`, `H(Sigr r | V, D C, ZEJ) = 0`!
  -- Let's prove directly: for each `r ∈ J`, `(X_{P r}, Y_{P r}^A, D C, Z_{Er r})` determines `Sigr r`!
  -- Actually, even shorter: by `hvalid.1 A A hA Finset.Subset.rfl hA`, `Sigma (A \ C)` is determined by `(V, D C)`.
  -- Given `(X_{P r}, Y_{P r}^A, D C, Z_{Er r})` and ALL primitives outside `P r` and `eComp r`, we can reconstruct
  -- `(V, D C)` AND `Sigma ((A \ C) \ P r)`, so `Sigr r` is determined; since `(Sigr r, X_{P r}, Y_{P r}^A, Z_{Er r})`
  -- is independent of those outside primitives given `D C`, `H(Sigr r | X_{P r}, Y_{P r}^A, D C, Z_{Er r}) = 0`!
  have hcomp_det : ∀ r : ↥J, H2Cond sch.dist (Sigr r.1) (fun ω => (V ω, sch.D C ω, ZEJ ω)) = 0 := by
    intro r
    let Br (ω : sch.Omega) := (sch.XSet (P r.1) ω, sch.YSet A (P r.1) hA (hPsubA r.1) ω)
    let ZEr (ω : sch.Omega) := restrictTuple (fun e ω => sch.Z e ω) (Er r.1) ω
    -- Suffices to show `H(Sigr r.1 | Br, D C, ZEr) = 0`!
    have hdet_r : H2Cond sch.dist (Sigr r.1) (fun ω => (Br ω, sch.D C ω, ZEr ω)) = 0 := by
      let eComp : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ ¬Disjoint e.1 (P r.1)
      let pIdx : Finset (PrimIdx H) := (P r.1).image Sum.inl ∪ eComp.image Sum.inr ∪ SecAggScheme.DIdx H C
      let outV : Finset (Fin K) := (A \ C) \ P r.1
      let outE : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ Disjoint e.1 (P r.1)
      let qIdx : Finset (PrimIdx H) := outV.image Sum.inl ∪ outE.image Sum.inr ∪ SecAggScheme.DIdx H C
      have hsep : pIdx ∩ qIdx ⊆ SecAggScheme.DIdx H C := by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h2 with h2 | h2
          · rcases Finset.mem_union.mp h1 with h1V | h1E
            · rcases Finset.mem_image.mp h1V with ⟨u, huP, rfl⟩
              rcases Finset.mem_union.mp h2 with h2V | h2E
              · rcases Finset.mem_image.mp h2V with ⟨v, hvO, heq⟩; injection heq with huv; subst huv
                exact False.elim ((Finset.mem_sdiff.mp hvO).2 huP)
              · rcases Finset.mem_image.mp h2E with ⟨_, _, heq⟩; exact nomatch heq
            · rcases Finset.mem_image.mp h1E with ⟨e, he1, rfl⟩
              rcases Finset.mem_union.mp h2 with h2V | h2E
              · rcases Finset.mem_image.mp h2V with ⟨_, _, heq⟩; exact nomatch heq
              · rcases Finset.mem_image.mp h2E with ⟨e', he2, heq⟩; injection heq with hee; subst hee
                exact False.elim ((Finset.mem_filter.mp he1).2.2 (Finset.mem_filter.mp he2).2.2)
          · exact h2
        · exact h1
      -- `Other` = primitives on `outV` and `outE`!
      let Other (ω : sch.Omega) := (sch.WSet outV ω, restrictTuple (fun e ω => sch.Z e ω) outE ω)
      have hind : I2Cond sch.dist (fun ω => (Sigr r.1 ω, (Br ω, ZEr ω))) Other (sch.D C) = 0 := by
        let getP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) →
            ((Fin sch.L → sch.F) ×
             (((∀ k : ↥(P r.1), sch.XType k.1) × (∀ k : ↥(P r.1), sch.YType A hA k.1)) ×
              (∀ e : ↥(Er r.1), sch.KeyType e.1))) := fun p =>
          let getZ (k : ↥(P r.1)) (e : {e : ↥H.edges // k.1 ∈ e.1}) : sch.KeyType e.1 :=
            if hdC : Disjoint e.1.1 C then
              p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩⟩, rfl⟩))⟩
            else
              p ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC⟩, rfl⟩))⟩
          (fun l => ∑ k ∈ (P r.1).attach, p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩ l,
           ((fun k => sch.enc1 k.1 (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩) (getZ k),
             fun k => sch.enc2 A hA k.1 (hPsubA r.1 k.2) (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩) (getZ k)),
            fun e => p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).2.1, (Finset.mem_filter.mp e.2).2⟩, rfl⟩))⟩))
        let getQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
            ((∀ _ : ↥outV, Fin sch.L → sch.F) × (∀ e : ↥outE, sch.KeyType e.1)) := fun q =>
          (fun k => q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩,
           fun e => q ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩))⟩)
        have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx (SecAggScheme.DIdx H C) hsep getP getQ
        have hPeq : (fun ω => getP (restrictTuple (fun idx ω => ω idx) pIdx ω)) = fun ω => (Sigr r.1 ω, (Br ω, ZEr ω)) := by
          funext ω; refine Prod.ext (funext fun l => Finset.sum_attach (P r.1) (fun k => sch.W k ω l)) (Prod.ext (Prod.ext ?_ ?_) rfl)
          · funext k; dsimp only [getP, Br, SecAggScheme.XSet, SecAggScheme.X, restrictTuple]
            congr 1; funext e; change (if hdC : Disjoint e.1.1 C then sch.Z e.1 ω else sch.Z e.1 ω) = sch.Z e.1 ω
            split_ifs <;> rfl
          · funext k; dsimp only [getP, Br, SecAggScheme.YSet, SecAggScheme.Y, restrictTuple]
            congr 1; funext e; change (if hdC : Disjoint e.1.1 C then sch.Z e.1 ω else sch.Z e.1 ω) = sch.Z e.1 ω
            split_ifs <;> rfl
        have hQeq : (fun ω => getQ (restrictTuple (fun idx ω => ω idx) qIdx ω)) = Other := rfl
        change I2Cond sch.dist (fun ω => getP (restrictTuple (fun idx ω => ω idx) pIdx ω))
          (fun ω => getQ (restrictTuple (fun idx ω => ω idx) qIdx ω))
          (restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C)) = 0 at hi
        rw [hPeq, hQeq, I2Cond_eq_sub] at hi
        rw [I2Cond_eq_sub]
        let toD : ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) →
            ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) :=
          fun d => (fun k => d ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩)⟩,
                    fun e => d ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩, rfl⟩)⟩)
        let fromD : ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) →
            ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) :=
          fun d idx => match idx with
            | ⟨Sum.inl k, hk⟩ => d.1 ⟨k, by
                rcases Finset.mem_union.mp hk with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨k', hk', heq⟩; injection heq with hkk; exact hkk ▸ hk'
                · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq⟩
            | ⟨Sum.inr e, he⟩ => d.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, by
                rcases Finset.mem_union.mp he with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact nomatch heq
                · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; injection heq with hee; subst hee; exact (Finset.mem_filter.mp he').2⟩⟩
        have hD1 : toD ∘ restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) = sch.D C := rfl
        have hD2 : fromD ∘ sch.D C = restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) := by
          funext ω idx; rcases idx with ⟨k | e, h⟩ <;> rfl
        have he1 := H2Cond_eq_of_bij sch.dist (fun ω => (Sigr r.1 ω, (Br ω, ZEr ω))) (sch.D C) _ fromD toD hD2 hD1
        have he2 := H2Cond_eq_of_bij sch.dist (fun ω => (Sigr r.1 ω, (Br ω, ZEr ω)))
          (fun ω => (Other ω, sch.D C ω))
          (fun ω => (Other ω, restrictTuple (fun idx ω => ω idx) (SecAggScheme.DIdx H C) ω))
          (fun p => (p.1, fromD p.2)) (fun p => (p.1, toD p.2))
          (by funext ω; exact Prod.ext rfl (congrFun hD2 ω))
          (by funext ω; exact Prod.ext rfl (congrFun hD1 ω))
        linarith
      -- From `hind`, `H(Sigr r.1 | Br, D C, ZEr) = H(Sigr r.1 | Other, Br, D C, ZEr)`.
      have hdropO : H2Cond sch.dist (Sigr r.1) (fun ω => (Br ω, sch.D C ω, ZEr ω)) =
          H2Cond sch.dist (Sigr r.1) (fun ω => (Other ω, (Br ω, sch.D C ω, ZEr ω))) := by
        have hnn1 := I2Cond_nonneg sch.dist (Sigr r.1) Other (fun ω => ((Br ω, ZEr ω), sch.D C ω))
        have hnn2 := I2Cond_nonneg sch.dist (fun ω => (Br ω, ZEr ω)) Other (sch.D C)
        rw [I2Cond_eq_sub] at hind hnn1 hnn2
        have hc1 := H2Cond_pair_left sch.dist (Sigr r.1) (fun ω => (Br ω, ZEr ω)) (sch.D C)
        have hc2 := H2Cond_pair_left sch.dist (Sigr r.1) (fun ω => (Br ω, ZEr ω)) (fun ω => (Other ω, sch.D C ω))
        have hrb := H2Cond_reord_3b sch.dist (Sigr r.1) (fun ω => (Br ω, ZEr ω)) Other (sch.D C)
        have he1 := H2Cond_eq_of_bij sch.dist (Sigr r.1) (fun ω => ((Br ω, ZEr ω), sch.D C ω))
          (fun ω => (Br ω, sch.D C ω, ZEr ω)) (fun p => (p.1.1, p.2, p.1.2)) (fun p => ((p.1, p.2.2), p.2.1)) rfl rfl
        have he2 := H2Cond_eq_of_bij sch.dist (Sigr r.1) (fun ω => (Other ω, ((Br ω, ZEr ω), sch.D C ω)))
          (fun ω => (Other ω, (Br ω, sch.D C ω, ZEr ω))) (fun p => (p.1, (p.2.1.1, p.2.2, p.2.1.2)))
          (fun p => (p.1, ((p.2.1, p.2.2.2), p.2.2.1))) rfl rfl
        linarith
      rw [hdropO]
      -- Now `(Other, (Br, D C, ZEr))` determines `V` (since every `k ∈ outV` only uses keys in `outE ∪ Er r.1 ∪ colludingEdges C`!).
      -- Wait: if `k ∈ outV` and `k ∈ e` with `Disjoint e C`, then either `Disjoint e (P r.1)` (so `e ∈ outE`),
      -- OR `¬Disjoint e (P r.1)`. Since `k ∈ (A \ C) \ P r.1 = S ∪ ⋃_{q ≠ r.1} P q`, and no edge crosses between
      -- `P r.1` and `P q` (`q ≠ r.1`), we MUST have `k ∈ S`, so `¬Disjoint e S`, hence `e ∈ Er r.1`!!
      have hkey_in : ∀ (k : Fin K), k ∈ outV → ∀ (e : ↥H.edges), k ∈ e.1 → Disjoint e.1 C →
          e ∈ outE ∨ e ∈ Er r.1 := by
        intro k hkO e hke hdC
        by_cases hdP : Disjoint e.1 (P r.1)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, hdP⟩)
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, ?_⟩, hdP⟩
          by_cases hkS : k ∈ S
          · exact Finset.not_disjoint_iff.mpr ⟨k, hke, hkS⟩
          · have hkP : k ∈ (A \ C) \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hkO).1, hkS⟩
            rw [← hPunion] at hkP
            rcases Finset.mem_biUnion.mp hkP with ⟨q, _, hkq⟩
            have hqr : q ≠ r.1 := fun h => (Finset.mem_sdiff.mp hkO).2 (h ▸ hkq)
            exact False.elim (Finset.disjoint_left.mp (hnoCross e.1 e.2 hdC r.1 q hqr.symm hdP) hke hkq)
      let obs (ω : sch.Omega) := (Other ω, (Br ω, sch.D C ω, ZEr ω))
      let toV : (((∀ _ : ↥outV, Fin sch.L → sch.F) × (∀ e : ↥outE, sch.KeyType e.1)) ×
          (((∀ k : ↥(P r.1), sch.XType k.1) × (∀ k : ↥(P r.1), sch.YType A hA k.1)) ×
           ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
           (∀ e : ↥(Er r.1), sch.KeyType e.1))) →
          ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥A, sch.YType A hA k.1)) := fun p =>
        let getZ_O (k : Fin K) (hkO : k ∈ outV) (e : {e : ↥H.edges // k ∈ e.1}) : sch.KeyType e.1 :=
          if hdC : Disjoint e.1.1 C then
            if hdP : Disjoint e.1.1 (P r.1) then p.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, hdP⟩⟩
            else p.2.2.2 ⟨e.1, (hkey_in k hkO e.1 e.2 hdC).resolve_left (fun h => hdP (Finset.mem_filter.mp h).2.2)⟩
          else p.2.2.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, hdC⟩⟩
        (fun k =>
          if hkC : k.1 ∈ C then
            sch.enc1 k.1 (p.2.2.1.1 ⟨k.1, hkC⟩)
              (fun e => p.2.2.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, hkC⟩⟩⟩)
          else if hkP : k.1 ∈ P r.1 then p.2.1.1 ⟨k.1, hkP⟩
          else
            have hkO : k.1 ∈ outV := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨k.2, hkC⟩, hkP⟩
            sch.enc1 k.1 (p.1.1 ⟨k.1, hkO⟩) (getZ_O k.1 hkO),
         fun k =>
          if hkC : k.1 ∈ C then
            sch.enc2 A hA k.1 k.2 (p.2.2.1.1 ⟨k.1, hkC⟩)
              (fun e => p.2.2.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, hkC⟩⟩⟩)
          else if hkP : k.1 ∈ P r.1 then p.2.1.2 ⟨k.1, hkP⟩
          else
            have hkO : k.1 ∈ outV := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨k.2, hkC⟩, hkP⟩
            sch.enc2 A hA k.1 k.2 (p.1.1 ⟨k.1, hkO⟩) (getZ_O k.1 hkO))
      have htoV : toV ∘ obs = V := by
        funext ω; refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · dsimp only [Function.comp_apply, toV, obs, V, Br, Other, SecAggScheme.XSet, SecAggScheme.X]
          by_cases hkC : k.1 ∈ C
          · rw [dif_pos hkC]; rfl
          · rw [dif_neg hkC]
            by_cases hkP : k.1 ∈ P r.1
            · rw [dif_pos hkP]
            · rw [dif_neg hkP]; congr 1; funext e
              change (if hdC : Disjoint e.1.1 C then (if hdP : Disjoint e.1.1 (P r.1) then sch.Z e.1 ω else sch.Z e.1 ω) else sch.Z e.1 ω) = sch.Z e.1 ω
              split_ifs <;> rfl
        · dsimp only [Function.comp_apply, toV, obs, V, Br, Other, SecAggScheme.YSet, SecAggScheme.Y]
          by_cases hkC : k.1 ∈ C
          · rw [dif_pos hkC]; rfl
          · rw [dif_neg hkC]
            by_cases hkP : k.1 ∈ P r.1
            · rw [dif_pos hkP]
            · rw [dif_neg hkP]; congr 1; funext e
              change (if hdC : Disjoint e.1.1 C then (if hdP : Disjoint e.1.1 (P r.1) then sch.Z e.1 ω else sch.Z e.1 ω) else sch.Z e.1 ω) = sch.Z e.1 ω
              split_ifs <;> rfl
      have hdec0 := hvalid.1 A A hA Finset.Subset.rfl hA
      unfold HqCond at hdec0
      have hdec2 : H2Cond sch.dist (sch.Sigma A) V = 0 := (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
      have hSigA0 : H2Cond sch.dist (sch.Sigma A) obs = 0 := by
        have hge := H2Cond_nonneg sch.dist (sch.Sigma A) obs
        have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A) obs toV
        rw [htoV] at hle; linarith
      -- Subtract `∑_{k ∈ A ∩ C} W_k + ∑_{k ∈ outV} W_k` from `Sigma A` to get `Sigr r.1`!
      let subO : (Fin sch.L → sch.F) ×
          (((∀ _ : ↥outV, Fin sch.L → sch.F) × (∀ e : ↥outE, sch.KeyType e.1)) ×
           (((∀ k : ↥(P r.1), sch.XType k.1) × (∀ k : ↥(P r.1), sch.YType A hA k.1)) ×
            ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
            (∀ e : ↥(Er r.1), sch.KeyType e.1))) → (Fin sch.L → sch.F) := fun p l =>
        p.1 l - (∑ k ∈ (A ∩ C).attach, p.2.2.2.1.1 ⟨k.1, (Finset.mem_inter.mp k.2).2⟩ l) -
          ∑ k ∈ outV.attach, p.2.1.1 k l
      have hsubO : (fun ω => subO (sch.Sigma A ω, obs ω)) = Sigr r.1 := by
        funext ω l; dsimp only [subO, obs, Other, Sigr, SecAggScheme.Sigma, SecAggScheme.D, SecAggScheme.WSet]
        rw [Finset.sum_attach (A ∩ C) (fun k => sch.W k ω l), Finset.sum_attach outV (fun k => sch.W k ω l)]
        have h1 : (∑ k ∈ A \ C, sch.W k ω l) + (∑ k ∈ A ∩ C, sch.W k ω l) = ∑ k ∈ A, sch.W k ω l := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2),
              Finset.sdiff_union_inter]
        have hPsubAC : P r.1 ⊆ A \ C := fun x hx => Finset.mem_sdiff.mpr ⟨hPsubA r.1 hx, Finset.disjoint_left.mp (hPC r.1) hx⟩
        have h2 : (∑ k ∈ P r.1, sch.W k ω l) + (∑ k ∈ outV, sch.W k ω l) = ∑ k ∈ A \ C, sch.W k ω l := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPsubAC]
        rw [← h1, ← h2]; ring
      have hle := H2Cond_comp_pair_le sch.dist (sch.Sigma A) obs subO
      rw [hsubO] at hle
      have hge := H2Cond_nonneg sch.dist (Sigr r.1) obs
      linarith
    -- Project `(V, D C, ZEJ)` onto `(Br, D C, ZEr)`!
    have hge := H2Cond_nonneg sch.dist (Sigr r.1) (fun ω => (V ω, sch.D C ω, ZEJ ω))
    have hle := H2Cond_comp_right_le sch.dist (Sigr r.1) (fun ω => (V ω, sch.D C ω, ZEJ ω))
      (fun p => (((fun k : ↥(P r.1) => p.1.1 ⟨k.1, hPsubA r.1 k.2⟩),
                  (fun k : ↥(P r.1) => p.1.2 ⟨k.1, hPsubA r.1 k.2⟩)),
                 p.2.1,
                 fun e : ↥(Er r.1) => p.2.2 ⟨e.1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r.1, r.2, e.2⟩)⟩))
    change H2Cond sch.dist (Sigr r.1) (fun ω => (V ω, sch.D C ω, ZEJ ω)) ≤
      H2Cond sch.dist (Sigr r.1) (fun ω => (Br ω, sch.D C ω, ZEr ω)) at hle
    linarith
  -- From `hcomp_det`, `H(SigJ | V, D C, ZEJ) = 0` by induction on `J`!
  have hSigJ_det : H2Cond sch.dist SigJ (fun ω => (V ω, sch.D C ω, ZEJ ω)) = 0 := by
    let cond (ω : sch.Omega) := (V ω, sch.D C ω, ZEJ ω)
    have hgen : ∀ Tset : Finset (Fin m), Tset ⊆ J → H2Cond sch.dist (restrictTuple Sigr Tset) cond = 0 := by
      intro Tset
      induction Tset using Finset.induction_on with
      | empty =>
        intro _
        have hge := H2Cond_nonneg sch.dist (restrictTuple Sigr ∅) cond
        have hle1 := H2Cond_le sch.dist (restrictTuple Sigr ∅) cond
        have hle2 := H2_le_log2_card sch.dist (restrictTuple Sigr ∅)
        have hcard1 : Fintype.card (∀ _ : ↥(∅ : Finset (Fin m)), Fin sch.L → sch.F) = 1 := Fintype.card_unique
        rw [hcard1] at hle2; simp [log2] at hle2; linarith
      | @insert r Tset hrT ih =>
        intro hsub
        have hih := ih ((Finset.subset_insert _ _).trans hsub)
        have hbij : H2Cond sch.dist (restrictTuple Sigr (insert r Tset)) cond =
            H2Cond sch.dist (fun ω => (Sigr r ω, restrictTuple Sigr Tset ω)) cond :=
          H2Cond_left_eq_of_bij sch.dist _ _ cond
            (fun p => (p ⟨r, Finset.mem_insert_self _ _⟩, fun x => p ⟨x.1, Finset.mem_insert_of_mem x.2⟩))
            (fun p x => if h : x.1 = r then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)
            rfl (by
              funext ω x; rcases x with ⟨x, hx⟩; dsimp only [Function.comp_apply, restrictTuple]
              split_ifs with h
              · subst h; rfl
              · rfl)
        have hc := H2Cond_pair_left sch.dist (Sigr r) (restrictTuple Sigr Tset) cond
        have hge := H2Cond_nonneg sch.dist (Sigr r) (fun ω => (restrictTuple Sigr Tset ω, cond ω))
        have hle := H2Cond_comp_right_le sch.dist (Sigr r) (fun ω => (restrictTuple Sigr Tset ω, cond ω)) Prod.snd
        dsimp only [Function.comp_def] at hle
        linarith [hcomp_det ⟨r, hsub (Finset.mem_insert_self _ _)⟩]
    exact hgen J Finset.Subset.rfl
  -- Step 4: `∑_{e ∈ EJ'} H2(Z_e) ≥ H2(ZEJ) ≥ H2Cond ZEJ (V, D C) ≥ I2Cond ZEJ (WSet S, SigJ) (V, D C)`
  -- `= H2Cond (WSet S, SigJ) (V, D C) - H2Cond (WSet S, SigJ) (ZEJ, (V, D C))`
  -- and `H2Cond (WSet S, SigJ) (ZEJ, (V, D C)) = H2Cond (WSet S) (ZEJ, (V, D C)) ≤ H2Cond (WSet S) (X_S, D C, ZEJ)`!
  have hsum_Z : H2 sch.dist ZEJ ≤ ∑ e ∈ EJ', H2 sch.dist (sch.Z e) := by
    have hgen : ∀ F : Finset ↥H.edges, H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) F) ≤ ∑ e ∈ F, H2 sch.dist (sch.Z e) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        have hle := H2_le_log2_card sch.dist (restrictTuple (fun e ω => sch.Z e ω) ∅)
        have hcard1 : Fintype.card (∀ e : ↥(∅ : Finset ↥H.edges), sch.KeyType e.1) = 1 := Fintype.card_unique
        rw [hcard1] at hle; simp [log2] at hle; exact hle
      | @insert e F heF ih =>
        rw [Finset.sum_insert heF]
        have hbij : H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) (insert e F)) ≤
            H2 sch.dist (fun ω => (sch.Z e ω, restrictTuple (fun e ω => sch.Z e ω) F ω)) := by
          let toIns : (sch.KeyType e × (∀ x : ↥F, sch.KeyType x.1)) → (∀ x : ↥(insert e F), sch.KeyType x.1) :=
            fun p x => if h : x.1 = e then cast (congrArg sch.KeyType h.symm) p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
          have hc : toIns ∘ (fun ω => (sch.Z e ω, restrictTuple (fun e ω => sch.Z e ω) F ω)) =
              restrictTuple (fun e ω => sch.Z e ω) (insert e F) := by
            funext ω x; rcases x with ⟨x, hx⟩; dsimp only [Function.comp_apply, toIns, restrictTuple]
            split_ifs with h'
            · subst h'; rfl
            · rfl
          rw [← hc]; exact H2_comp_le sch.dist (fun ω => (sch.Z e ω, restrictTuple (fun e ω => sch.Z e ω) F ω)) toIns
        have hsub : H2 sch.dist (fun ω => (sch.Z e ω, restrictTuple (fun e ω => sch.Z e ω) F ω)) ≤
            H2 sch.dist (sch.Z e) + H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) F) := by
          have hc := H2Cond_le sch.dist (sch.Z e) (restrictTuple (fun e ω => sch.Z e ω) F)
          unfold H2Cond at hc; linarith
        linarith
    exact hgen EJ'
  have hZ_cond : H2Cond sch.dist ZEJ (fun ω => (V ω, sch.D C ω)) ≤ H2 sch.dist ZEJ :=
    H2Cond_le sch.dist ZEJ (fun ω => (V ω, sch.D C ω))
  have hI_le : I2Cond sch.dist ZEJ (fun ω => (sch.WSet S ω, SigJ ω)) (fun ω => (V ω, sch.D C ω)) ≤
      H2Cond sch.dist ZEJ (fun ω => (V ω, sch.D C ω)) := by
    rw [I2Cond_eq_sub]
    have hnn := H2Cond_nonneg sch.dist ZEJ (fun ω => ((sch.WSet S ω, SigJ ω), (V ω, sch.D C ω)))
    linarith
  have hI_comm := I2Cond_comm sch.dist ZEJ (fun ω => (sch.WSet S ω, SigJ ω)) (fun ω => (V ω, sch.D C ω))
  rw [I2Cond_eq_sub, I2Cond_eq_sub] at hI_comm
  rw [I2Cond_eq_sub] at hI_le
  have hWS_SigJ_ZEJ : H2Cond sch.dist (fun ω => (sch.WSet S ω, SigJ ω)) (fun ω => (ZEJ ω, (V ω, sch.D C ω))) ≤
      H2Cond sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω, ZEJ ω)) := by
    have hc := H2Cond_pair_left sch.dist (sch.WSet S) SigJ (fun ω => (ZEJ ω, (V ω, sch.D C ω)))
    have hSigJ0 : H2Cond sch.dist SigJ (fun ω => (ZEJ ω, (V ω, sch.D C ω))) = 0 := by
      have heq := H2Cond_eq_of_bij sch.dist SigJ (fun ω => (ZEJ ω, (V ω, sch.D C ω)))
        (fun ω => (V ω, sch.D C ω, ZEJ ω)) (fun p => (p.2.1, p.2.2, p.1)) (fun p => (p.2.2, (p.1, p.2.1))) rfl rfl
      linarith
    have hle := H2Cond_comp_right_le sch.dist (sch.WSet S) (fun ω => (SigJ ω, (ZEJ ω, (V ω, sch.D C ω))))
      (fun p => ((fun k : ↥S => p.2.2.1.1 ⟨k.1, hSsubA k.2⟩), p.2.2.2, p.2.1))
    change H2Cond sch.dist (sch.WSet S) (fun ω => (SigJ ω, (ZEJ ω, (V ω, sch.D C ω)))) ≤
      H2Cond sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω, ZEJ ω)) at hle
    linarith
  -- Divide by `log2 sch.q > 0`!
  unfold Hq HqCond
  rw [← Finset.sum_div]
  have hmain : ((S.card + J.card : ℕ) : ℝ) * ((sch.L : ℝ) * log2 sch.q) -
      H2Cond sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω, ZEJ ω)) ≤
      ∑ e ∈ EJ', H2 sch.dist (sch.Z e) := by linarith
  have hdiv : ((S.card + J.card : ℕ) : ℝ) * (sch.L : ℝ) -
      H2Cond sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω, ZEJ ω)) / log2 sch.q ≤
      (∑ e ∈ EJ', H2 sch.dist (sch.Z e)) / log2 sch.q := by
    rw [← mul_div_cancel_right₀ (((S.card + J.card : ℕ) : ℝ) * (sch.L : ℝ)) (ne_of_gt hqpos), ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hqpos)
  exact hdiv

/-- **Theorem 6, Part 2b (Eq. (16)): `(s, m, j)`-Separator Key Rate Bound.** -/
theorem thm_separator_smj_key {K U T : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U T) (hvalid : sch.IsValid)
    {R1 R2 : ℝ} {Re : ↥H.edges → ℝ} (hach : sch.AchievesRates R1 R2 Re)
    (A C S : Finset (Fin K)) (hA : U ≤ A.card) (hCT : C.card ≤ T)
    (hSsub : S ⊆ A \ C) (hSne : S.Nonempty)
    {m : ℕ} (hm : 2 ≤ m) (P : Fin m → Finset (Fin K))
    (hPne : ∀ r : Fin m, (P r).Nonempty)
    (hPdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂))
    (hPunion : Finset.univ.biUnion P = (A \ C) \ S)
    (hnoCross : ∀ e ∈ H.edges, Disjoint e C →
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ¬Disjoint e (P r₁) → Disjoint e (P r₂))
    (J : Finset (Fin m)) (hJne : J.Nonempty) (hJne_univ : J ≠ Finset.univ)
    (E0' : Finset ↥H.edges)
    (hE0' : ∀ e ∈ E0', Disjoint e.1 C ∧ ¬Disjoint e.1 S ∧ ∀ r : Fin m, Disjoint e.1 (P r)) :
    let Esc : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ ¬Disjoint e.1 S
    let Er : Fin m → Finset ↥H.edges := fun r => Esc.filter fun e => ¬Disjoint e.1 (P r)
    let EJ' : Finset ↥H.edges := E0' ∪ J.biUnion Er
    ∑ e ∈ EJ', Re e ≥
      ((S.card + J.card : ℕ) : ℝ) -
        (1 / (sch.L : ℝ)) * HqCond sch.q sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω,
          restrictTuple (fun e ω => sch.Z e ω) EJ' ω)) := by
  intro Esc Er EJ'
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hent := thm_separator_smj_key_entropy sch hvalid A C S hA hCT hSsub hSne hm P hPne hPdisj hPunion hnoCross J hJne hJne_univ E0' hE0'
  have hRe : ∑ e ∈ EJ', Hq sch.q sch.dist (sch.Z e) ≤ (∑ e ∈ EJ', Re e) * (sch.L : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => (div_le_iff₀ hLpos).mp (hach.2.2.2 e)
  have h1 : ((S.card + J.card : ℕ) : ℝ) * (sch.L : ℝ) -
      HqCond sch.q sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) EJ' ω)) ≤
      (∑ e ∈ EJ', Re e) * (sch.L : ℝ) := le_trans hent hRe
  have h2 := (le_div_iff₀ hLpos).mpr (show (((S.card + J.card : ℕ) : ℝ) -
      (1 / (sch.L : ℝ)) * HqCond sch.q sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) EJ' ω))) * (sch.L : ℝ) ≤
      (∑ e ∈ EJ', Re e) * (sch.L : ℝ) by
    rw [sub_mul, one_div, inv_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt hLpos)]; exact h1)
  rw [mul_div_cancel_right₀ _ (ne_of_gt hLpos)] at h2
  exact h2

/-! ### Cycle `C_K` (`K ≥ 4`) and Complete Bipartite `K_{2,m}` (`m ≥ 2`) Definitions -/

/-- The `i`-th edge `{i, (i + 1) mod K}` of the `K`-cycle `C_K`. -/
def cycleEdge (K : ℕ) (hK : 4 ≤ K) (i : Fin K) : Finset (Fin K) :=
  {i, ⟨(i.1 + 1) % K, Nat.mod_lt _ (by omega)⟩}

lemma cycleEdge_card (K : ℕ) (hK : 4 ≤ K) (i : Fin K) : (cycleEdge K hK i).card = 2 := by
  unfold cycleEdge
  rw [Finset.card_pair]
  intro h
  have h1 := congrArg Fin.val h
  dsimp at h1
  by_cases hi : i.1 + 1 < K
  · rw [Nat.mod_eq_of_lt hi] at h1; omega
  · have hiK : i.1 + 1 = K := by omega
    rw [hiK, Nat.mod_self] at h1; omega

/-- The `K`-cycle graph `C_K` (`K ≥ 4`) as a 2-uniform hypergraph. -/
def Hypergraph.cycleGraph (K : ℕ) (hK : 4 ≤ K) : Hypergraph K where
  edges := Finset.univ.image (cycleEdge K hK)
  nonempty := fun e he => by
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_insert_self _ _⟩

/-- The complete bipartite graph `K_{2,m}` (`m ≥ 2`) on `m + 2` vertices with bipartition
    `{0, 1} ⊔ {2, ..., m + 1}`. -/
def k2mEdge (m : ℕ) (b : Fin 2) (r : Fin m) : Finset (Fin (m + 2)) :=
  {⟨b.1, by omega⟩, ⟨r.1 + 2, by omega⟩}

lemma k2mEdge_card (m : ℕ) (b : Fin 2) (r : Fin m) : (k2mEdge m b r).card = 2 := by
  unfold k2mEdge
  rw [Finset.card_pair]
  intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega

def Hypergraph.completeBipartiteTwo (m : ℕ) (hm : 2 ≤ m) : Hypergraph (m + 2) where
  edges := (Finset.univ : Finset (Fin 2 × Fin m)).image (fun p => k2mEdge m p.1 p.2)
  nonempty := fun e he => by
    rcases Finset.mem_image.mp he with ⟨⟨b, r⟩, _, rfl⟩
    exact ⟨⟨b.1, by omega⟩, Finset.mem_insert_self _ _⟩

/-- **Theorem 6, Part 3 (`K_{2,m}` converse):**
    On `K_{2,m}` (`K = m + 2`, `U = m + 1`, `T = 0`, `m ≥ 2`), every achievable `(R1, R2, Re)` satisfies
    `(m - 1) * R1 + (2m - 1) * R2 ≥ 2m - 1`, and in particular `R2 ≥ m / (2m - 1)` when `R1 = 1`. -/
theorem thm_separator_k2m_converse (m : ℕ) (hm : 2 ≤ m)
    (sch : SecAggScheme (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0) (hvalid : sch.IsValid)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.completeBipartiteTwo m hm).edges → ℝ}
    (hach : sch.AchievesRates R1 R2 Re) :
    ((m - 1 : ℕ) : ℝ) * R1 + ((2 * m - 1 : ℕ) : ℝ) * R2 ≥ ((2 * m - 1 : ℕ) : ℝ) := by
  classical
  let H := Hypergraph.completeBipartiteTwo m hm
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  -- Drop vertex `1` of the size-2 part: `A = univ.erase ⟨1, _⟩`, `S = {⟨0, _⟩}`, `P r = {⟨r + 2, _⟩}`!
  let v0 : Fin (m + 2) := ⟨0, by omega⟩
  let v1 : Fin (m + 2) := ⟨1, by omega⟩
  let A : Finset (Fin (m + 2)) := Finset.univ.erase v1
  have hA : m + 1 ≤ A.card := by
    dsimp only [A]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let S : Finset (Fin (m + 2)) := {v0}
  have hSsub : S ⊆ A \ ∅ := by
    rw [Finset.sdiff_empty, Finset.singleton_subset_iff]
    exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega, Finset.mem_univ _⟩
  let P : Fin m → Finset (Fin (m + 2)) := fun r => {⟨r.1 + 2, by omega⟩}
  have hPne : ∀ r : Fin m, (P r).Nonempty := fun r => Finset.singleton_nonempty _
  have hPdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂) := fun r₁ r₂ hne => by
    rw [Finset.disjoint_singleton]
    intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; omega
  have hPunion : Finset.univ.biUnion P = (A \ ∅) \ S := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.sdiff_empty,
      Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, P, A, S]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨⟨fun h => by have h1 := congrArg Fin.val h; change r.1 + 2 = 1 at h1; omega, trivial⟩,
             fun h => by have h1 := congrArg Fin.val h; change r.1 + 2 = 0 at h1; omega⟩
    · rintro ⟨⟨hx1, _⟩, hx0⟩
      have hx2 : 2 ≤ x.1 := by
        have h0 : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
        have h1 : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
        omega
      exact ⟨⟨x.1 - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hnoCross : ∀ e ∈ H.edges, Disjoint e ∅ →
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ¬Disjoint e (P r₁) → Disjoint e (P r₂) := by
    intro e he _ r₁ r₂ hne hnd
    rcases Finset.mem_image.mp he with ⟨⟨b, r⟩, _, rfl⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxe, hxr1⟩
    rw [Finset.mem_singleton] at hxr1; subst hxr1
    have hrr1 : r = r₁ := by
      rcases Finset.mem_insert.mp hxe with h1 | h2
      · have := congrArg Fin.val h1; dsimp at this; omega
      · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val h2; dsimp at this; exact Fin.ext (by omega)
    subst hrr1
    rw [Finset.disjoint_singleton_right]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · have := congrArg Fin.val h1; dsimp at this; omega
    · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val h2; dsimp at this; apply hne; exact Fin.ext (by omega)
  have hE0_empty : (Finset.univ.filter fun e : ↥H.edges =>
      Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S ∧ ∀ r : Fin m, Disjoint e.1 (P r)) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro _ hnd hall
    rcases Finset.mem_image.mp e.2 with ⟨⟨b, r⟩, _, heq⟩
    have := hall r
    rw [← heq] at this
    exact Finset.disjoint_right.mp this (Finset.mem_singleton_self _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Apply `thm_separator_sm_comm` with `C = ∅`, `S' = S`, `E0part = fun _ => ∅`!
  have hsm := thm_separator_sm_comm (K := m + 2) (U := m + 1) (T := 0) (H := H)
    (by omega) (by omega) sch hvalid A ∅ S S hA (by simp) hSsub (Finset.singleton_nonempty _)
    Finset.Subset.rfl (by simpa using hA) hm P hPne hPdisj hPunion hnoCross
    (fun _ => ∅) (fun _ _ _ => Finset.disjoint_empty_left _)
    (by rw [hE0_empty]; ext e; simp)
  dsimp only at hsm
  -- Bound `HqCond U' B ≤ (R1 + R2) * L`!
  have hU'_le : HqCond sch.q sch.dist
      (fun ω => (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω))
      (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))) ≤
      (R1 + R2) * (sch.L : ℝ) := by
    have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
    have h1 : H2Cond sch.dist
        (fun ω => (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω))
        (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))) ≤
        H2 sch.dist (sch.X v0) + H2 sch.dist (sch.Y A hA v0 (by exact (Finset.mem_sdiff.mp (hSsub (Finset.mem_singleton_self _))).1)) := by
      have ha := H2Cond_le sch.dist
        (fun ω => (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω))
        (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)))
      have hb : H2 sch.dist (fun ω => (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω)) ≤
          H2 sch.dist (sch.XSet S) + H2 sch.dist (sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1)) := by
        have hc := H2Cond_le sch.dist (sch.XSet S) (sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1))
        unfold H2Cond at hc; linarith
      have hX : H2 sch.dist (sch.XSet S) ≤ H2 sch.dist (sch.X v0) := by
        have h := H2_comp_le sch.dist (sch.X v0) (fun x (k : ↥S) => (Finset.mem_singleton.mp k.2).symm ▸ x)
        have hc : ((fun x (k : ↥S) => (Finset.mem_singleton.mp k.2).symm ▸ x) ∘ sch.X v0) = sch.XSet S := by
          funext ω k; rcases k with ⟨k, hk⟩; have hkv := Finset.mem_singleton.mp hk; subst hkv; rfl
        rw [hc] at h; exact h
      have hY : H2 sch.dist (sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1)) ≤
          H2 sch.dist (sch.Y A hA v0 (by exact (Finset.mem_sdiff.mp (hSsub (Finset.mem_singleton_self _))).1)) := by
        have h := H2_comp_le sch.dist (sch.Y A hA v0 (by exact (Finset.mem_sdiff.mp (hSsub (Finset.mem_singleton_self _))).1))
          (fun y (k : ↥S) => (Finset.mem_singleton.mp k.2).symm ▸ y)
        have hc : ((fun y (k : ↥S) => (Finset.mem_singleton.mp k.2).symm ▸ y) ∘
            sch.Y A hA v0 (by exact (Finset.mem_sdiff.mp (hSsub (Finset.mem_singleton_self _))).1)) =
            sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) := by
          funext ω k; rcases k with ⟨k, hk⟩; have hkv := Finset.mem_singleton.mp hk; subst hkv; rfl
        rw [hc] at h; exact h
      linarith
    have hXrate : Hq sch.q sch.dist (sch.X v0) ≤ R1 * (sch.L : ℝ) := (div_le_iff₀ hLpos).mp (hach.2.1 v0)
    have hYrate : Hq sch.q sch.dist (sch.Y A hA v0 (by exact (Finset.mem_sdiff.mp (hSsub (Finset.mem_singleton_self _))).1)) ≤
        R2 * (sch.L : ℝ) := (div_le_iff₀ hLpos).mp (hach.2.2.1 A hA v0 _)
    unfold HqCond
    unfold Hq at hXrate hYrate
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
    rw [add_div] at hdiv; linarith
  -- Bound each Keep-`v0` term `≤ R2 * L`!
  have hkeep_r : ∀ r : Fin m,
      HqCond sch.q sch.dist (sch.WSet S)
        (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
          (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω),
          restrictTuple (fun e ω => sch.Z e ω)
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
              ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅)) ω)) ≤
      R2 * (sch.L : ℝ) := by
    intro r
    let Ar : Finset (Fin (m + 2)) := Finset.univ.erase ⟨r.1 + 2, by omega⟩
    have hAr_card : Ar.card = m + 1 := by
      dsimp only [Ar]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hv0_Ar : v0 ∈ Ar := Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega, Finset.mem_univ _⟩
    have hkeep := sch.keep_i_bound hvalid.1 ∅ v0 (Finset.notMem_empty _) Ar hAr_card (by simpa using hv0_Ar)
    dsimp only at hkeep
    have hYrate : Hq sch.q sch.dist (sch.Y Ar (le_of_eq hAr_card.symm) v0 hv0_Ar) ≤ R2 * (sch.L : ℝ) :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 Ar (le_of_eq hAr_card.symm) v0 hv0_Ar)
    -- Every edge in `Eic \ P` lies in `Esc \ Er r`!
    have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
    unfold HqCond at hkeep ⊢
    have hle : H2Cond sch.dist (sch.WSet S)
        (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
          (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω),
          restrictTuple (fun e ω => sch.Z e ω)
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
              ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅)) ω)) ≤
        H2Cond sch.dist (sch.W v0)
          (fun ω => (sch.X v0 ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω)
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1) \
                (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1).filter fun e => e.1 ∩ Ar = {v0})) ω)) := by
      have hleft := H2Cond_left_eq_of_bij sch.dist (sch.WSet S) (sch.W v0)
        (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
          (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω),
          restrictTuple (fun e ω => sch.Z e ω)
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
              ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅)) ω))
        (fun f => f ⟨v0, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
        (by funext ω k; rcases k with ⟨k, hk⟩; have hkv := Finset.mem_singleton.mp hk; subst hkv; rfl)
      rw [hleft]
      have hsubE : ((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1) \
            (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1).filter fun e => e.1 ∩ Ar = {v0}) ⊆
          (Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅) := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
        have hv0e : v0 ∈ e.1 := (Finset.mem_filter.mp he1).2.2
        have hEsc : e ∈ Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _, Finset.not_disjoint_iff.mpr ⟨v0, hv0e, Finset.mem_singleton_self _⟩⟩
        refine Finset.mem_sdiff.mpr ⟨hEsc, ?_⟩
        rw [Finset.union_empty, Finset.mem_filter]; push_neg
        intro _
        -- If `¬Disjoint e.1 (P r)`, then `e.1 = {v0, r + 2}` so `e.1 ∩ Ar = {v0}`, contradicting `he2`!
        rw [Finset.disjoint_singleton_right]
        intro hmem
        apply he2
        refine Finset.mem_filter.mpr ⟨he1, ?_⟩
        rcases Finset.mem_image.mp e.2 with ⟨⟨b, r'⟩, _, heq⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Ar, Finset.mem_erase, Finset.mem_univ, and_true]
        rw [← heq] at hv0e hmem ⊢
        have hb0 : b.1 = 0 := by
          rcases Finset.mem_insert.mp hv0e with h1 | h2
          · exact (congrArg Fin.val h1).symm
          · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val h2; dsimp [v0] at this; omega
        have hrr' : r'.1 = r.1 := by
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · have := congrArg Fin.val h1; dsimp at this; omega
          · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val h2; dsimp at this; omega
        constructor
        · rintro ⟨hx, hne⟩
          rcases Finset.mem_insert.mp hx with h1 | h2
          · exact h1.trans (Fin.ext hb0)
          · rw [Finset.mem_singleton] at h2; exfalso; apply hne; exact h2.trans (Fin.ext (by dsimp; omega))
        · rintro rfl
          exact ⟨Finset.mem_insert.mpr (Or.inl (Fin.ext hb0.symm)),
                 fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega⟩
      let projE : ((((∀ _ : ↥(∅ : Finset (Fin (m + 2))), Fin sch.L → sch.F) ×
            (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges ∅}, sch.KeyType e.1)) ×
           (∀ q : Fin m, (∀ k : ↥(P q), sch.XType k.1) × (∀ k : ↥(P q), sch.YType A hA k.1))) ×
          (((∀ k : ↥S, sch.XType k.1) × (∀ k : ↥S, sch.YType A hA k.1)) ×
           (∀ e : ↥((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
             ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅)),
             sch.KeyType e.1))) →
          (sch.XType v0 ×
           (((∀ _ : ↥(∅ : Finset (Fin (m + 2))), Fin sch.L → sch.F) ×
             (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges ∅}, sch.KeyType e.1)) ×
            (∀ e : ↥(((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1) \
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1).filter fun e => e.1 ∩ Ar = {v0})),
              sch.KeyType e.1))) :=
        fun p => (p.2.1.1 ⟨v0, Finset.mem_singleton_self _⟩, p.1.1, fun e => p.2.2 ⟨e.1, hsubE e.2⟩)
      have hcompE : projE ∘
          (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
            (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω),
            restrictTuple (fun e ω => sch.Z e ω)
              ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
                ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅)) ω)) =
          fun ω => (sch.X v0 ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω)
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1) \
                (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ v0 ∈ e.1).filter fun e => e.1 ∩ Ar = {v0})) ω) := rfl
      rw [← hcompE]
      exact H2Cond_comp_right_le sch.dist (sch.W v0)
        (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
          (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω),
          restrictTuple (fun e ω => sch.Z e ω)
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
              ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅)) ω))
        projE
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hqpos)
    linarith
  -- Combine `hsm`, `hU'_le`, and `hkeep_r`!
  have hsum_keep : (∑ r : Fin m, HqCond sch.q sch.dist (sch.WSet S)
      (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P r)) ∪ ∅)) ω))) ≤
      (m : ℝ) * (R2 * (sch.L : ℝ)) := by
    calc _ ≤ ∑ _r : Fin m, (R2 * (sch.L : ℝ)) := Finset.sum_le_sum fun r _ => hkeep_r r
      _ = (m : ℝ) * (R2 * (sch.L : ℝ)) := by simp
  have hS1 : S.card = 1 := Finset.card_singleton v0
  rw [hS1] at hsm
  have hmul : ((2 * m - 1 : ℕ) : ℝ) * (sch.L : ℝ) ≤
      (((m - 1 : ℕ) : ℝ) * R1 + ((2 * m - 1 : ℕ) : ℝ) * R2) * (sch.L : ℝ) := by
    have h1 : ((m - 1 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
    have h2 : ((m - 1 : ℕ) : ℝ) * HqCond sch.q sch.dist
        (fun ω => (sch.XSet S ω, sch.YSet A S hA (fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1) ω))
        (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))) ≤
        ((m - 1 : ℕ) : ℝ) * ((R1 + R2) * (sch.L : ℝ)) :=
      mul_le_mul_of_nonneg_left hU'_le h1
    have hcast1 : ((m * (1 + 1) - 1 : ℕ) : ℝ) = ((2 * m - 1 : ℕ) : ℝ) := by
      congr 1; omega
    have hcast2 : ((m - 1 : ℕ) : ℝ) + (m : ℝ) = ((2 * m - 1 : ℕ) : ℝ) := by
      have : (m - 1) + m = 2 * m - 1 := by omega
      exact_mod_cast this
    rw [hcast1] at hsm
    calc ((2 * m - 1 : ℕ) : ℝ) * (sch.L : ℝ)
        ≤ ((m - 1 : ℕ) : ℝ) * ((R1 + R2) * (sch.L : ℝ)) + (m : ℝ) * (R2 * (sch.L : ℝ)) := by linarith
      _ = (((m - 1 : ℕ) : ℝ) * R1 + (((m - 1 : ℕ) : ℝ) + (m : ℝ)) * R2) * (sch.L : ℝ) := by ring
      _ = (((m - 1 : ℕ) : ℝ) * R1 + ((2 * m - 1 : ℕ) : ℝ) * R2) * (sch.L : ℝ) := by rw [hcast2]
  exact le_of_mul_le_mul_right hmul hLpos

end SeparatorPart3

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
