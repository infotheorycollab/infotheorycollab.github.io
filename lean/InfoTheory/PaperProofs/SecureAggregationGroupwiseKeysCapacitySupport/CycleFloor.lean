import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CycleConversesPart2

/-!
# Theorem 6 Part 3 (Cycles, Eq. (19)): Unconditional Floor `∑ e, Re e ≥ (K + 6) / 2` on `C_K`

This module proves Eq. (19) (`thm_separator_cycle_eq19`) and packages all of Theorem 6 Part 3
on `C_K` (`thm_separator_cycle_corollaries`).
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

section CycleFloor

/-- For any valid scheme on `C_K` (`K ≥ 4`, `U = K - 1`, `T = 0`) and any dropout `d`,
    `H_2(X_{A_d}, Y_{A_d}^{A_d}) ≤ ∑ e, H_2(Z_e)`. -/
lemma cycle_H2_XY_le_sum_Z (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    (d : Fin K) :
    let H := Hypergraph.cycleGraph K hK
    let A : Finset (Fin K) := Finset.univ.erase d
    have hA : K - 1 ≤ A.card := by
      dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    H2 sch.dist (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) ≤
      ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) := by
  classical
  intro H A hA
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let V (ω : sch.Omega) := (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)
  let Vfull (ω : sch.Omega) := (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω)
  -- Step 1: `H2(Vfull) ≤ L * log2 q + ∑ e, H2(Z e)` by decodability + security at `(A, ∅)`!
  have hVfull_le : H2 sch.dist Vfull ≤ (sch.L : ℝ) * log2 sch.q + ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) := by
    have hdec := hvalid.1 A A hA Finset.Subset.rfl hA
    unfold HqCond at hdec
    have hdec2 : H2Cond sch.dist (sch.Sigma A) V = 0 := (div_eq_zero_iff.mp hdec).resolve_right (ne_of_gt hqpos)
    have hdecFull : H2Cond sch.dist (sch.Sigma A) Vfull = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.Sigma A) Vfull
      have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A) Vfull (fun p => (fun k : ↥A => p.1 k.1, p.2))
      change H2Cond sch.dist (sch.Sigma A) Vfull ≤ H2Cond sch.dist (sch.Sigma A) V at hle
      linarith
    -- `H2(Vfull) = H2(Vfull, Sigma A) = H2(Sigma A) + H2Cond Vfull (Sigma A)`.
    have hSigmaA : H2 sch.dist (sch.Sigma A) = (sch.L : ℝ) * log2 sch.q := by
      have h1 := sch.HqCond_Sigma_D ∅ A ⟨⟨(d.1 + 1) % K, Nat.mod_lt _ (by omega)⟩,
        Finset.mem_erase.mpr ⟨by
          intro h; have h2 := congrArg Fin.val h; dsimp at h2
          by_cases hd : d.1 + 1 < K
          · rw [Nat.mod_eq_of_lt hd] at h2; omega
          · have hdK : d.1 + 1 = K := by omega
            rw [hdK, Nat.mod_self] at h2; omega, Finset.mem_univ _⟩⟩ (Finset.disjoint_empty_right _)
      unfold HqCond at h1
      have h2 : H2Cond sch.dist (sch.Sigma A) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q :=
        (div_eq_iff (ne_of_gt hqpos)).mp h1
      have hD0 : H2Cond sch.dist (sch.Sigma A) (sch.D ∅) = H2 sch.dist (sch.Sigma A) := by
        have h := H2Cond_eq_of_bij sch.dist (sch.Sigma A) (sch.D ∅) (fun _ => ())
          (fun _ => ()) (fun _ => (fun k => False.elim (Finset.notMem_empty k.1 k.2),
            fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _)))) rfl
          (by funext ω; refine Prod.ext (funext fun k => False.elim (Finset.notMem_empty k.1 k.2))
                (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))))
        rw [h]; unfold H2Cond
        have h0 : H2 sch.dist (fun _ => ()) = 0 := by
          have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
          simp [log2] at hb; linarith
        have hp : H2 sch.dist (fun ω => (sch.Sigma A ω, ())) = H2 sch.dist (sch.Sigma A) :=
          le_antisymm (H2_comp_le sch.dist (sch.Sigma A) (fun x => (x, ())))
            (H2_comp_le sch.dist (fun ω => (sch.Sigma A ω, ())) Prod.fst)
        linarith
      linarith
    -- Security: `I(WAll; Vfull | Sigma A, D ∅) = 0`, so `H2Cond Vfull (Sigma A) = H2Cond Vfull (WAll, Sigma A) = H2Cond Vfull WAll ≤ ∑ e, H2(Z e)`!
    have hsec := hvalid.2 A ∅ hA (by simp)
    unfold IqCond at hsec
    have hI0 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) Vfull (fun ω => (sch.Sigma (A \ ∅) ω, sch.D ∅ ω)) = 0 :=
      (div_eq_zero_iff.mp hsec).resolve_right (ne_of_gt hqpos)
    rw [I2Cond_comm, I2Cond_eq_sub] at hI0
    have hS1 : H2Cond sch.dist Vfull (fun ω => (sch.Sigma (A \ ∅) ω, sch.D ∅ ω)) = H2Cond sch.dist Vfull (sch.Sigma A) := by
      have hAs : A \ ∅ = A := Finset.sdiff_empty
      exact H2Cond_eq_of_bij sch.dist Vfull (fun ω => (sch.Sigma (A \ ∅) ω, sch.D ∅ ω)) (sch.Sigma A)
        Prod.fst (fun s => (s, (fun k => False.elim (Finset.notMem_empty k.1 k.2),
          fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _)))))
        (by funext ω; simp [hAs])
        (by funext ω; refine Prod.ext (by simp [hAs]) (Prod.ext (funext fun k => False.elim (Finset.notMem_empty k.1 k.2))
              (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _)))))
    have hS2 : H2Cond sch.dist Vfull (fun ω => (sch.WSet (Hypergraph.honestUsers ∅) ω, (sch.Sigma (A \ ∅) ω, sch.D ∅ ω))) ≤
        H2Cond sch.dist Vfull (sch.WSet Finset.univ) :=
      H2Cond_comp_right_le sch.dist Vfull
        (fun ω => (sch.WSet (Hypergraph.honestUsers ∅) ω, (sch.Sigma (A \ ∅) ω, sch.D ∅ ω)))
        (fun p (k : ↥(Finset.univ : Finset (Fin K))) => p.1 ⟨k.1, by simp [Hypergraph.honestUsers]⟩)
    -- `Vfull` is deterministic given `(WSet univ, ZAll)`, so `H2Cond Vfull (WSet univ) ≤ ∑ e, H2(Z e)`!
    let ZAll (ω : sch.Omega) : ∀ e : ↥H.edges, sch.KeyType e := fun e => sch.Z e ω
    have hVW_le_Z : H2Cond sch.dist Vfull (sch.WSet Finset.univ) ≤ H2 sch.dist ZAll := by
      have hc := H2Cond_pair_left sch.dist Vfull ZAll (sch.WSet Finset.univ)
      have hdet : H2Cond sch.dist Vfull (fun ω => (ZAll ω, sch.WSet Finset.univ ω)) = 0 := by
        let encV : ((∀ e : ↥H.edges, sch.KeyType e) × (∀ _ : ↥(Finset.univ : Finset (Fin K)), Fin sch.L → sch.F)) →
            ((∀ k : Fin K, sch.XType k) × (∀ k : ↥A, sch.YType A hA k.1)) :=
          fun p => (fun k => sch.enc1 k (p.2 ⟨k, Finset.mem_univ _⟩) (fun e => p.1 e.1),
                    fun k => sch.enc2 A hA k.1 k.2 (p.2 ⟨k.1, Finset.mem_univ _⟩) (fun e => p.1 e.1))
        have henc : encV ∘ (fun ω => (ZAll ω, sch.WSet Finset.univ ω)) = Vfull := rfl
        have hge := H2Cond_nonneg sch.dist Vfull (fun ω => (ZAll ω, sch.WSet Finset.univ ω))
        have hle := H2Cond_comp_right_le sch.dist Vfull (fun ω => (ZAll ω, sch.WSet Finset.univ ω)) encV
        rw [henc] at hle
        have hself : H2Cond sch.dist Vfull Vfull = 0 := by
          unfold H2Cond
          have h1 : H2 sch.dist (fun ω => (Vfull ω, Vfull ω)) = H2 sch.dist Vfull :=
            le_antisymm (H2_comp_le sch.dist Vfull (fun x => (x, x)))
              (H2_comp_le sch.dist (fun ω => (Vfull ω, Vfull ω)) Prod.fst)
          linarith
        linarith
      have hle1 : H2Cond sch.dist Vfull (sch.WSet Finset.univ) ≤
          H2Cond sch.dist (fun ω => (Vfull ω, ZAll ω)) (sch.WSet Finset.univ) :=
        H2Cond_comp_left_le sch.dist (fun ω => (Vfull ω, ZAll ω)) Prod.fst (sch.WSet Finset.univ)
      have hle2 := H2Cond_le sch.dist ZAll (sch.WSet Finset.univ)
      linarith
    have hZ_sum : H2 sch.dist ZAll ≤ ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) := by
      have hgen : ∀ F : Finset ↥H.edges, H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) F) ≤ ∑ e ∈ F, H2 sch.dist (sch.Z e) := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          have hle := H2_le_log2_card sch.dist (restrictTuple (fun e ω => sch.Z e ω) ∅)
          have hcard1 : Fintype.card (∀ e : ↥(∅ : Finset ↥H.edges), sch.KeyType e.1) = 1 := Fintype.card_unique
          rw [hcard1] at hle; simp [log2] at hle; exact hle
        | @insert e F heF ih =>
          rw [Finset.sum_insert heF]
          let toIns : (sch.KeyType e × (∀ x : ↥F, sch.KeyType x.1)) → (∀ x : ↥(insert e F), sch.KeyType x.1) :=
            fun p x => if h : x.1 = e then cast (congrArg sch.KeyType h.symm) p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
          have hc : toIns ∘ (fun ω => (sch.Z e ω, restrictTuple (fun e ω => sch.Z e ω) F ω)) =
              restrictTuple (fun e ω => sch.Z e ω) (insert e F) := by
            funext ω x; rcases x with ⟨x, hx⟩; dsimp only [Function.comp_apply, toIns, restrictTuple]
            split_ifs with h'
            · subst h'; rfl
            · rfl
          have h1 : H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) (insert e F)) ≤
              H2 sch.dist (fun ω => (sch.Z e ω, restrictTuple (fun e ω => sch.Z e ω) F ω)) := by
            rw [← hc]; exact H2_comp_le sch.dist (fun ω => (sch.Z e ω, restrictTuple (fun e ω => sch.Z e ω) F ω)) toIns
          have h2 := H2Cond_le sch.dist (sch.Z e) (restrictTuple (fun e ω => sch.Z e ω) F)
          unfold H2Cond at h2; linarith
      have heq : H2 sch.dist ZAll ≤ H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) Finset.univ) :=
        H2_comp_le sch.dist (restrictTuple (fun e ω => sch.Z e ω) Finset.univ) (fun f e => f ⟨e, Finset.mem_univ _⟩)
      linarith [hgen Finset.univ]
    have hsw : H2 sch.dist (fun ω => (sch.Sigma A ω, Vfull ω)) = H2 sch.dist (fun ω => (Vfull ω, sch.Sigma A ω)) :=
      le_antisymm (H2_comp_le sch.dist (fun ω => (Vfull ω, sch.Sigma A ω)) Prod.swap)
        (H2_comp_le sch.dist (fun ω => (sch.Sigma A ω, Vfull ω)) Prod.swap)
    rw [hS1] at hI0
    have hS3 : H2Cond sch.dist Vfull (sch.Sigma A) ≤ H2 sch.dist ZAll := by linarith
    unfold H2Cond at hdecFull hS3
    linarith
  -- Step 2: `H2(Vfull) = H2(V) + H2Cond (X d) V` and `H2Cond (X d) V ≥ L * log2 q`!
  have hXd_ge : H2Cond sch.dist (sch.X d) V ≥ (sch.L : ℝ) * log2 sch.q := by
    let ZAll (ω : sch.Omega) : ∀ e : ↥H.edges, sch.KeyType e := fun e => sch.Z e ω
    -- `(WSet A, ZAll)` determines `V`, so `H2Cond (X d) V ≥ H2Cond (X d) (WSet A, ZAll)`.
    have h1 : H2Cond sch.dist (sch.X d) (fun ω => (sch.WSet A ω, ZAll ω)) ≤ H2Cond sch.dist (sch.X d) V := by
      let toV : ((∀ _ : ↥A, Fin sch.L → sch.F) × (∀ e : ↥H.edges, sch.KeyType e)) →
          ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥A, sch.YType A hA k.1)) :=
        fun p => (fun k => sch.enc1 k.1 (p.1 k) (fun e => p.2 e.1),
                  fun k => sch.enc2 A hA k.1 k.2 (p.1 k) (fun e => p.2 e.1))
      have hc : toV ∘ (fun ω => (sch.WSet A ω, ZAll ω)) = V := rfl
      rw [← hc]
      exact H2Cond_comp_right_le sch.dist (sch.X d) (fun ω => (sch.WSet A ω, ZAll ω)) toV
    -- By Lemma 1 Part 2 (`lem_prelim_individual_det`), `H(W d | X d, ZAll) = 0`, so
    -- `H2Cond (X d) (WSet A, ZAll) ≥ H2Cond (W d) (WSet A, ZAll) = L * log2 q`!
    have hdet := sch.lem_prelim_individual_det hvalid.1 (by omega) d
    unfold HqCond at hdet
    have hdet2 : H2Cond sch.dist (sch.W d) (fun ω => (sch.X d ω, sch.ZUser d ω)) = 0 :=
      (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
    have hdetAll : H2Cond sch.dist (sch.W d) (fun ω => (sch.X d ω, (sch.WSet A ω, ZAll ω))) = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.W d) (fun ω => (sch.X d ω, (sch.WSet A ω, ZAll ω)))
      have hle := H2Cond_comp_right_le sch.dist (sch.W d) (fun ω => (sch.X d ω, (sch.WSet A ω, ZAll ω)))
        (fun p => (p.1, fun e : {e : ↥H.edges // d ∈ e.1} => p.2.2 e.1))
      change H2Cond sch.dist (sch.W d) (fun ω => (sch.X d ω, (sch.WSet A ω, ZAll ω))) ≤
        H2Cond sch.dist (sch.W d) (fun ω => (sch.X d ω, sch.ZUser d ω)) at hle
      linarith
    have hW_le_X : H2Cond sch.dist (sch.W d) (fun ω => (sch.WSet A ω, ZAll ω)) ≤
        H2Cond sch.dist (sch.X d) (fun ω => (sch.WSet A ω, ZAll ω)) := by
      have hc := H2Cond_pair_left sch.dist (sch.W d) (sch.X d) (fun ω => (sch.WSet A ω, ZAll ω))
      have hle : H2Cond sch.dist (sch.W d) (fun ω => (sch.WSet A ω, ZAll ω)) ≤
          H2Cond sch.dist (fun ω => (sch.W d ω, sch.X d ω)) (fun ω => (sch.WSet A ω, ZAll ω)) :=
        H2Cond_comp_left_le sch.dist (fun ω => (sch.W d ω, sch.X d ω)) Prod.fst (fun ω => (sch.WSet A ω, ZAll ω))
      linarith
    -- `W d` is independent of `(WSet A, ZAll)` because `d ∉ A`!
    have hWd_ind : H2Cond sch.dist (sch.W d) (fun ω => (sch.WSet A ω, ZAll ω)) = (sch.L : ℝ) * log2 sch.q := by
      let pIdx : Finset (PrimIdx H) := {Sum.inl d}
      let qIdx : Finset (PrimIdx H) := A.image Sum.inl ∪ Finset.univ.image Sum.inr
      have hsep : pIdx ∩ qIdx ⊆ ∅ := by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
        rw [Finset.mem_singleton] at h1; subst h1
        rcases Finset.mem_union.mp h2 with h2 | h2
        · rcases Finset.mem_image.mp h2 with ⟨u, huA, heq⟩; injection heq with hud; subst hud
          exact False.elim ((Finset.mem_erase.mp huA).1 rfl)
        · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
      let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) → (Fin sch.L → sch.F) :=
        fun p => p ⟨Sum.inl d, Finset.mem_singleton_self _⟩
      let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
          ((∀ _ : ↥A, Fin sch.L → sch.F) × (∀ e : ↥H.edges, sch.KeyType e)) :=
        fun q => (fun k => q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩)⟩,
                  fun e => q ⟨Sum.inr e, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)⟩)
      have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx ∅ hsep fP fQ
      change I2Cond sch.dist (sch.W d) (fun ω => (sch.WSet A ω, ZAll ω)) (restrictTuple (fun idx ω => ω idx) ∅) = 0 at hi
      rw [I2Cond_eq_sub] at hi
      have he1 : H2Cond sch.dist (sch.W d) (restrictTuple (fun idx ω => ω idx) ∅) = H2 sch.dist (sch.W d) := by
        have h := H2Cond_eq_of_bij sch.dist (sch.W d) (restrictTuple (fun idx ω => ω idx) ∅) (fun _ => ())
          (fun _ => ()) (fun _ x => False.elim (Finset.notMem_empty x.1 x.2)) rfl
          (by funext ω x; exact False.elim (Finset.notMem_empty x.1 x.2))
        rw [h]; unfold H2Cond
        have h0 : H2 sch.dist (fun _ => ()) = 0 := by
          have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
          simp [log2] at hb; linarith
        have hp : H2 sch.dist (fun ω => (sch.W d ω, ())) = H2 sch.dist (sch.W d) :=
          le_antisymm (H2_comp_le sch.dist (sch.W d) (fun x => (x, ())))
            (H2_comp_le sch.dist (fun ω => (sch.W d ω, ())) Prod.fst)
        linarith
      have he2 : H2Cond sch.dist (sch.W d) (fun ω => ((sch.WSet A ω, ZAll ω), restrictTuple (fun idx ω => ω idx) ∅ ω)) =
          H2Cond sch.dist (sch.W d) (fun ω => (sch.WSet A ω, ZAll ω)) :=
        H2Cond_eq_of_bij sch.dist (sch.W d) _ _ Prod.fst
          (fun p => (p, fun x => False.elim (Finset.notMem_empty x.1 x.2))) rfl
          (by funext ω; exact Prod.ext rfl (funext fun x => False.elim (Finset.notMem_empty x.1 x.2)))
      have hWd : H2 sch.dist (sch.W d) = (sch.L : ℝ) * log2 sch.q := by
        have h1 := sch.HqCond_WSet_D_of_disjoint ∅ {d} (Finset.disjoint_empty_right _)
        unfold HqCond at h1
        have h2 : H2Cond sch.dist (sch.WSet {d}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
          have := (div_eq_iff (ne_of_gt hqpos)).mp h1; simp at this; linarith
        have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {d}) (sch.W d) (sch.D ∅)
          (fun f => f ⟨d, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
          (by funext ω k; rcases k with ⟨k, hk⟩; have hkd := Finset.mem_singleton.mp hk; subst hkd; rfl)
        have heD : H2Cond sch.dist (sch.W d) (sch.D ∅) = H2 sch.dist (sch.W d) := by
          have h := H2Cond_eq_of_bij sch.dist (sch.W d) (sch.D ∅) (fun _ => ())
            (fun _ => ()) (fun _ => (fun k => False.elim (Finset.notMem_empty k.1 k.2),
              fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _)))) rfl
            (by funext ω; refine Prod.ext (funext fun k => False.elim (Finset.notMem_empty k.1 k.2))
                  (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))))
          rw [h]; unfold H2Cond
          have h0 : H2 sch.dist (fun _ => ()) = 0 := by
            have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
            simp [log2] at hb; linarith
          have hp : H2 sch.dist (fun ω => (sch.W d ω, ())) = H2 sch.dist (sch.W d) :=
            le_antisymm (H2_comp_le sch.dist (sch.W d) (fun x => (x, ())))
              (H2_comp_le sch.dist (fun ω => (sch.W d ω, ())) Prod.fst)
          linarith
        linarith
      linarith
    linarith
  have hVfull_eq : H2 sch.dist Vfull = H2 sch.dist V + H2Cond sch.dist (sch.X d) V := by
    unfold H2Cond
    have hbij : H2 sch.dist Vfull = H2 sch.dist (fun ω => (sch.X d ω, V ω)) := by
      let fromP : (sch.XType d × ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥A, sch.YType A hA k.1))) →
          ((∀ k : Fin K, sch.XType k) × (∀ k : ↥A, sch.YType A hA k.1)) :=
        fun p => (fun k => if h : k = d then cast (congrArg sch.XType h.symm) p.1
          else p.2.1 ⟨k, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩, p.2.2)
      have hc : fromP ∘ (fun ω => (sch.X d ω, V ω)) = Vfull := by
        funext ω; refine Prod.ext (funext fun k => ?_) rfl
        dsimp only [Function.comp_apply, fromP, V, Vfull, SecAggScheme.XSet, SecAggScheme.XAll]
        split_ifs with h
        · subst h; rfl
        · rfl
      let toP : ((∀ k : Fin K, sch.XType k) × (∀ k : ↥A, sch.YType A hA k.1)) →
          (sch.XType d × ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥A, sch.YType A hA k.1))) :=
        fun p => (p.1 d, (fun k => p.1 k.1, p.2))
      have hc2 : toP ∘ Vfull = fun ω => (sch.X d ω, V ω) := rfl
      apply le_antisymm
      · rw [← hc]; exact H2_comp_le sch.dist (fun ω => (sch.X d ω, V ω)) fromP
      · rw [← hc2]; exact H2_comp_le sch.dist Vfull toP
    linarith
  linarith

/-- For any vertex `k` and incident edge `e` in `C_K`, `H_q(W_k | X_k, Z_e) ≤ H_q(X_k | W_k, Z_e)`. -/
lemma cycle_HW_le_HX (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    (k : Fin K) (e : ↥(Hypergraph.cycleGraph K hK).edges) :
    HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z e ω)) ≤
      HqCond sch.q sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e ω)) := by
  classical
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  unfold HqCond; apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
  -- `H2Cond (W k) (X k, Z e) + H2Cond (X k) (Z e) = H2Cond (W k) (Z e) + H2Cond (X k) (W k, Z e)`!
  have hc1 := H2Cond_pair_left sch.dist (sch.W k) (sch.X k) (sch.Z e)
  have hc2 := H2Cond_pair_left sch.dist (sch.X k) (sch.W k) (sch.Z e)
  have hsw := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.W k ω, sch.X k ω)) (fun ω => (sch.X k ω, sch.W k ω))
    (sch.Z e) Prod.swap Prod.swap rfl rfl
  -- `H2Cond (W k) (Z e) = L * log2 q` (since `W k ⊥ Z e`)!
  have hWZ : H2Cond sch.dist (sch.W k) (sch.Z e) = (sch.L : ℝ) * log2 sch.q := by
    let pIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := {Sum.inl k}
    let qIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := {Sum.inr e}
    have hsep : pIdx ∩ qIdx ⊆ ∅ := by
      intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      rw [Finset.mem_singleton] at h1 h2; rw [h1] at h2; exact nomatch h2
    have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx ∅ hsep
      (fun p => p ⟨Sum.inl k, Finset.mem_singleton_self _⟩)
      (fun q => q ⟨Sum.inr e, Finset.mem_singleton_self _⟩)
    change I2Cond sch.dist (sch.W k) (sch.Z e) (restrictTuple (fun idx ω => ω idx) ∅) = 0 at hi
    rw [I2Cond_eq_sub] at hi
    have he1 : H2Cond sch.dist (sch.W k) (restrictTuple (fun idx ω => ω idx) ∅) = H2 sch.dist (sch.W k) := by
      have h := H2Cond_eq_of_bij sch.dist (sch.W k) (restrictTuple (fun idx ω => ω idx) ∅) (fun _ => ())
        (fun _ => ()) (fun _ x => False.elim (Finset.notMem_empty x.1 x.2)) rfl
        (by funext ω x; exact False.elim (Finset.notMem_empty x.1 x.2))
      rw [h]; unfold H2Cond
      have h0 : H2 sch.dist (fun _ => ()) = 0 := by
        have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
        simp [log2] at hb; linarith
      have hp : H2 sch.dist (fun ω => (sch.W k ω, ())) = H2 sch.dist (sch.W k) :=
        le_antisymm (H2_comp_le sch.dist (sch.W k) (fun x => (x, ())))
          (H2_comp_le sch.dist (fun ω => (sch.W k ω, ())) Prod.fst)
      linarith
    have he2 : H2Cond sch.dist (sch.W k) (fun ω => (sch.Z e ω, restrictTuple (fun idx ω => ω idx) ∅ ω)) =
        H2Cond sch.dist (sch.W k) (sch.Z e) :=
      H2Cond_eq_of_bij sch.dist (sch.W k) _ _ Prod.fst
        (fun z => (z, fun x => False.elim (Finset.notMem_empty x.1 x.2))) rfl
        (by funext ω; exact Prod.ext rfl (funext fun x => False.elim (Finset.notMem_empty x.1 x.2)))
    have hWk : H2 sch.dist (sch.W k) = (sch.L : ℝ) * log2 sch.q := by
      have h1 := sch.HqCond_WSet_D_of_disjoint ∅ {k} (Finset.disjoint_empty_right _)
      unfold HqCond at h1
      have h2 : H2Cond sch.dist (sch.WSet {k}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
        have := (div_eq_iff (ne_of_gt hqpos)).mp h1; simp at this; linarith
      have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {k}) (sch.W k) (sch.D ∅)
        (fun f => f ⟨k, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
        (by funext ω u; rcases u with ⟨u, hu⟩; have huk := Finset.mem_singleton.mp hu; subst huk; rfl)
      have heD : H2Cond sch.dist (sch.W k) (sch.D ∅) = H2 sch.dist (sch.W k) := by
        have h := H2Cond_eq_of_bij sch.dist (sch.W k) (sch.D ∅) (fun _ => ())
          (fun _ => ()) (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
            fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _)))) rfl
          (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                (funext fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _))))
        rw [h]; unfold H2Cond
        have h0 : H2 sch.dist (fun _ => ()) = 0 := by
          have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
          simp [log2] at hb; linarith
        have hp : H2 sch.dist (fun ω => (sch.W k ω, ())) = H2 sch.dist (sch.W k) :=
          le_antisymm (H2_comp_le sch.dist (sch.W k) (fun x => (x, ())))
            (H2_comp_le sch.dist (fun ω => (sch.W k ω, ())) Prod.fst)
        linarith
      linarith
    linarith
  -- `H2Cond (X k) (Z e) ≥ H2Cond (X k) (ZAll) = L * log2 q` (by `lem_prelim_individual_det`)!
  have hXZ : H2Cond sch.dist (sch.X k) (sch.Z e) ≥ (sch.L : ℝ) * log2 sch.q := by
    let ZAll (ω : sch.Omega) : ∀ e' : ↥(Hypergraph.cycleGraph K hK).edges, sch.KeyType e' := fun e' => sch.Z e' ω
    have h1 : H2Cond sch.dist (sch.X k) ZAll ≤ H2Cond sch.dist (sch.X k) (sch.Z e) :=
      H2Cond_comp_right_le sch.dist (sch.X k) ZAll (fun f => f e)
    have hdet := sch.lem_prelim_individual_det hvalid.1 (by omega) k
    unfold HqCond at hdet
    have hdet2 : H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.ZUser k ω)) = 0 :=
      (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
    have hdetAll : H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω)) = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω))
      have hle := H2Cond_comp_right_le sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω))
        (fun p => (p.1, fun e' : {e' : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e'.1} => p.2 e'.1))
      change H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω)) ≤
        H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.ZUser k ω)) at hle
      linarith
    have hc := H2Cond_pair_left sch.dist (sch.W k) (sch.X k) ZAll
    have hleW : H2Cond sch.dist (sch.W k) ZAll ≤ H2Cond sch.dist (fun ω => (sch.W k ω, sch.X k ω)) ZAll :=
      H2Cond_comp_left_le sch.dist (fun ω => (sch.W k ω, sch.X k ω)) Prod.fst ZAll
    have hWZAll : H2Cond sch.dist (sch.W k) ZAll = (sch.L : ℝ) * log2 sch.q := by
      let pIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := {Sum.inl k}
      let qIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := Finset.univ.image Sum.inr
      have hsep : pIdx ∩ qIdx ⊆ ∅ := by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
        rw [Finset.mem_singleton] at h1; subst h1
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
      have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx ∅ hsep
        (fun p => p ⟨Sum.inl k, Finset.mem_singleton_self _⟩)
        (fun q e' => q ⟨Sum.inr e', Finset.mem_image.mpr ⟨e', Finset.mem_univ _, rfl⟩⟩)
      change I2Cond sch.dist (sch.W k) ZAll (restrictTuple (fun idx ω => ω idx) ∅) = 0 at hi
      rw [I2Cond_eq_sub] at hi
      have he1 : H2Cond sch.dist (sch.W k) (restrictTuple (fun idx ω => ω idx) ∅) = H2 sch.dist (sch.W k) := by
        have h := H2Cond_eq_of_bij sch.dist (sch.W k) (restrictTuple (fun idx ω => ω idx) ∅) (fun _ => ())
          (fun _ => ()) (fun _ x => False.elim (Finset.notMem_empty x.1 x.2)) rfl
          (by funext ω x; exact False.elim (Finset.notMem_empty x.1 x.2))
        rw [h]; unfold H2Cond
        have h0 : H2 sch.dist (fun _ => ()) = 0 := by
          have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
          simp [log2] at hb; linarith
        have hp : H2 sch.dist (fun ω => (sch.W k ω, ())) = H2 sch.dist (sch.W k) :=
          le_antisymm (H2_comp_le sch.dist (sch.W k) (fun x => (x, ())))
            (H2_comp_le sch.dist (fun ω => (sch.W k ω, ())) Prod.fst)
        linarith
      have he2 : H2Cond sch.dist (sch.W k) (fun ω => (ZAll ω, restrictTuple (fun idx ω => ω idx) ∅ ω)) =
          H2Cond sch.dist (sch.W k) ZAll :=
        H2Cond_eq_of_bij sch.dist (sch.W k) _ _ Prod.fst
          (fun z => (z, fun x => False.elim (Finset.notMem_empty x.1 x.2))) rfl
          (by funext ω; exact Prod.ext rfl (funext fun x => False.elim (Finset.notMem_empty x.1 x.2)))
      have hWk : H2 sch.dist (sch.W k) = (sch.L : ℝ) * log2 sch.q := by
        have h1 := sch.HqCond_WSet_D_of_disjoint ∅ {k} (Finset.disjoint_empty_right _)
        unfold HqCond at h1
        have h2 : H2Cond sch.dist (sch.WSet {k}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
          have := (div_eq_iff (ne_of_gt hqpos)).mp h1; simp at this; linarith
        have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {k}) (sch.W k) (sch.D ∅)
          (fun f => f ⟨k, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
          (by funext ω u; rcases u with ⟨u, hu⟩; have huk := Finset.mem_singleton.mp hu; subst huk; rfl)
        have heD : H2Cond sch.dist (sch.W k) (sch.D ∅) = H2 sch.dist (sch.W k) := by
          have h := H2Cond_eq_of_bij sch.dist (sch.W k) (sch.D ∅) (fun _ => ())
            (fun _ => ()) (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
              fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _)))) rfl
            (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                  (funext fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _))))
          rw [h]; unfold H2Cond
          have h0 : H2 sch.dist (fun _ => ()) = 0 := by
            have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
            simp [log2] at hb; linarith
          have hp : H2 sch.dist (fun ω => (sch.W k ω, ())) = H2 sch.dist (sch.W k) :=
            le_antisymm (H2_comp_le sch.dist (sch.W k) (fun x => (x, ())))
              (H2_comp_le sch.dist (fun ω => (sch.W k ω, ())) Prod.fst)
          linarith
        linarith
      linarith
    linarith
  linarith

/-- For any vertex `k` in `C_K`, `H_q(X_k | W_k, Z_{e_{k-1}}) + H_q(X_k | W_k, Z_{e_k}) ≥ L`. -/
lemma cycle_sum_a_ge_L (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    (k : Fin K) :
    letI : NeZero K := ⟨by omega⟩
    HqCond sch.q sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z (cycleEdgeSub K hK (finSub k 1)) ω)) +
      HqCond sch.q sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z (cycleEdgeSub K hK k) ω)) ≥
      (sch.L : ℝ) := by
  classical
  haveI : NeZero K := ⟨by omega⟩
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let e1 := cycleEdgeSub K hK (finSub k 1)
  let e2 := cycleEdgeSub K hK k
  have he12 : e1 ≠ e2 := by
    intro h
    have h1 := cycleEdge_inj K hK (congrArg Subtype.val h)
    have hA : finAdd (finSub k 1) 0 = finAdd (finSub k 1) 1 := by
      calc finAdd (finSub k 1) 0 = finSub k 1 := finAdd_zero _
        _ = k := h1
        _ = finAdd (finSub k 1) 1 := by
          ext; dsimp [finAdd, finSub]
          rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
          have : k.1 + (K - 1) + 1 = k.1 + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    exact finAdd_ne_of_lt (finSub k 1) (b := 0) (c := 1) (by omega) (by omega) hA
  -- `X k` is a function of `(W k, Z e1, Z e2)` (only two incident edges!), and `Z e1 ⊥ Z e2 | W k`,
  -- so `H2Cond (X k) (W k) ≤ H2Cond (X k) (W k, Z e1) + H2Cond (X k) (W k, Z e2)`!
  -- And `H2Cond (X k) (W k) = H2(X k) ≥ L * log2 q` (by Round-1 privacy + universal bound `R_1 ≥ 1`)!
  have hX_ge : H2Cond sch.dist (sch.X k) (sch.W k) ≥ (sch.L : ℝ) * log2 sch.q := by
    have hpriv := (sch.lem_prelim_round1_privacy hvalid (by omega) (by omega) ∅ (by simp)).1
    unfold IqCond at hpriv
    have hI0 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) = 0 :=
      (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
    have hIk : I2Cond sch.dist (sch.W k) (sch.X k) (fun _ => ()) = 0 := by
      have hge := I2Cond_nonneg sch.dist (sch.W k) (sch.X k) (fun _ => ())
      have hD0 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (fun _ => ()) = 0 := by
        rw [I2Cond_eq_sub] at hI0 ⊢
        have he1 := H2Cond_eq_of_bij sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (sch.D ∅) (fun _ => ())
          (fun _ => ()) (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
            fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _)))) rfl
          (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                (funext fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _))))
        have he2 := H2Cond_eq_of_bij sch.dist (sch.WSet (Hypergraph.honestUsers ∅))
          (fun ω => (sch.XAll ω, sch.D ∅ ω)) (fun ω => (sch.XAll ω, ()))
          (fun p => (p.1, ())) (fun p => (p.1, (fun u => False.elim (Finset.notMem_empty u.1 u.2),
            fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _))))) rfl
          (by funext ω; exact Prod.ext rfl (Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                (funext fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _)))))
        linarith
      have ha : I2Cond sch.dist (sch.W k) (sch.X k) (fun _ => ()) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (sch.X k) (fun _ => ()) := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet _), I2Cond_eq_sub, I2Cond_eq_sub]
        have h := H2Cond_comp_right_le sch.dist (sch.X k)
          (fun ω => (sch.WSet (Hypergraph.honestUsers ∅) ω, ()))
          (fun p => (p.1 ⟨k, by simp [Hypergraph.honestUsers]⟩, p.2))
        dsimp only [Function.comp_def, SecAggScheme.WSet] at h
        linarith
      have hb : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) (sch.X k) (fun _ => ()) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (fun _ => ()) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have h := H2Cond_comp_right_le sch.dist (sch.WSet (Hypergraph.honestUsers ∅))
          (fun ω => (sch.XAll ω, ())) (fun p => (p.1 k, p.2))
        dsimp only [Function.comp_def, SecAggScheme.XAll] at h
        linarith
      linarith
    rw [I2Cond_comm, I2Cond_eq_sub] at hIk
    have hH_const : H2Cond sch.dist (sch.X k) (fun _ => ()) = H2 sch.dist (sch.X k) := by
      unfold H2Cond
      have h0 : H2 sch.dist (fun _ => ()) = 0 := by
        have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
        simp [log2] at hb; linarith
      have hp : H2 sch.dist (fun ω => (sch.X k ω, ())) = H2 sch.dist (sch.X k) :=
        le_antisymm (H2_comp_le sch.dist (sch.X k) (fun x => (x, ())))
          (H2_comp_le sch.dist (fun ω => (sch.X k ω, ())) Prod.fst)
      linarith
    have hdrop : H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, ())) = H2Cond sch.dist (sch.X k) (sch.W k) :=
      H2Cond_eq_of_bij sch.dist (sch.X k) (fun ω => (sch.W k ω, ())) (sch.W k) Prod.fst (fun w => (w, ())) rfl rfl
    have hXk : H2 sch.dist (sch.X k) ≥ (sch.L : ℝ) * log2 sch.q := by
      have hle := H2Cond_le sch.dist (sch.X k) (sch.Z e1)
      -- From `cycle_HW_le_HX`, we can directly use `H2Cond (X k) (ZAll) ≥ L * log2 q`!
      let ZAll (ω : sch.Omega) : ∀ e' : ↥(Hypergraph.cycleGraph K hK).edges, sch.KeyType e' := fun e' => sch.Z e' ω
      have hle2 := H2Cond_le sch.dist (sch.X k) ZAll
      have hdet := sch.lem_prelim_individual_det hvalid.1 (by omega) k
      unfold HqCond at hdet
      have hdet2 : H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.ZUser k ω)) = 0 :=
        (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
      have hdetAll : H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω)) = 0 := by
        have hge := H2Cond_nonneg sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω))
        have hle' := H2Cond_comp_right_le sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω))
          (fun p => (p.1, fun e' : {e' : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e'.1} => p.2 e'.1))
        change H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, ZAll ω)) ≤
          H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.ZUser k ω)) at hle'
        linarith
      have hc := H2Cond_pair_left sch.dist (sch.W k) (sch.X k) ZAll
      have hleW : H2Cond sch.dist (sch.W k) ZAll ≤ H2Cond sch.dist (fun ω => (sch.W k ω, sch.X k ω)) ZAll :=
        H2Cond_comp_left_le sch.dist (fun ω => (sch.W k ω, sch.X k ω)) Prod.fst ZAll
      have hWZAll : H2Cond sch.dist (sch.W k) ZAll = (sch.L : ℝ) * log2 sch.q := by
        let pIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := {Sum.inl k}
        let qIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := Finset.univ.image Sum.inr
        have hsep : pIdx ∩ qIdx ⊆ ∅ := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          rw [Finset.mem_singleton] at h1; subst h1
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
        have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx ∅ hsep
          (fun p => p ⟨Sum.inl k, Finset.mem_singleton_self _⟩)
          (fun q e' => q ⟨Sum.inr e', Finset.mem_image.mpr ⟨e', Finset.mem_univ _, rfl⟩⟩)
        change I2Cond sch.dist (sch.W k) ZAll (restrictTuple (fun idx ω => ω idx) ∅) = 0 at hi
        rw [I2Cond_eq_sub] at hi
        have he1 : H2Cond sch.dist (sch.W k) (restrictTuple (fun idx ω => ω idx) ∅) = H2 sch.dist (sch.W k) := by
          have h := H2Cond_eq_of_bij sch.dist (sch.W k) (restrictTuple (fun idx ω => ω idx) ∅) (fun _ => ())
            (fun _ => ()) (fun _ x => False.elim (Finset.notMem_empty x.1 x.2)) rfl
            (by funext ω x; exact False.elim (Finset.notMem_empty x.1 x.2))
          rw [h]; unfold H2Cond
          have h0 : H2 sch.dist (fun _ => ()) = 0 := by
            have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
            simp [log2] at hb; linarith
          have hp : H2 sch.dist (fun ω => (sch.W k ω, ())) = H2 sch.dist (sch.W k) :=
            le_antisymm (H2_comp_le sch.dist (sch.W k) (fun x => (x, ())))
              (H2_comp_le sch.dist (fun ω => (sch.W k ω, ())) Prod.fst)
          linarith
        have he2 : H2Cond sch.dist (sch.W k) (fun ω => (ZAll ω, restrictTuple (fun idx ω => ω idx) ∅ ω)) =
            H2Cond sch.dist (sch.W k) ZAll :=
          H2Cond_eq_of_bij sch.dist (sch.W k) _ _ Prod.fst
            (fun z => (z, fun x => False.elim (Finset.notMem_empty x.1 x.2))) rfl
            (by funext ω; exact Prod.ext rfl (funext fun x => False.elim (Finset.notMem_empty x.1 x.2)))
        have hWk : H2 sch.dist (sch.W k) = (sch.L : ℝ) * log2 sch.q := by
          have h1 := sch.HqCond_WSet_D_of_disjoint ∅ {k} (Finset.disjoint_empty_right _)
          unfold HqCond at h1
          have h2 : H2Cond sch.dist (sch.WSet {k}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
            have := (div_eq_iff (ne_of_gt hqpos)).mp h1; simp at this; linarith
          have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {k}) (sch.W k) (sch.D ∅)
            (fun f => f ⟨k, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
            (by funext ω u; rcases u with ⟨u, hu⟩; have huk := Finset.mem_singleton.mp hu; subst huk; rfl)
          have heD : H2Cond sch.dist (sch.W k) (sch.D ∅) = H2 sch.dist (sch.W k) := by
            have h := H2Cond_eq_of_bij sch.dist (sch.W k) (sch.D ∅) (fun _ => ())
              (fun _ => ()) (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
                fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _)))) rfl
              (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                    (funext fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _))))
            rw [h]; unfold H2Cond
            have h0 : H2 sch.dist (fun _ => ()) = 0 := by
              have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
              simp [log2] at hb; linarith
            have hp : H2 sch.dist (fun ω => (sch.W k ω, ())) = H2 sch.dist (sch.W k) :=
              le_antisymm (H2_comp_le sch.dist (sch.W k) (fun x => (x, ())))
                (H2_comp_le sch.dist (fun ω => (sch.W k ω, ())) Prod.fst)
            linarith
          linarith
        linarith
      linarith
    linarith
  -- Subadditivity from `H2Cond (X k) (W k, Z e1, Z e2) = 0` and `Z e1 ⊥ Z e2 | W k`:
  have hsub : H2Cond sch.dist (sch.X k) (sch.W k) ≤
      H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e1 ω)) +
      H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e2 ω)) := by
    have hdet : H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e1 ω, sch.Z e2 ω)) = 0 := by
      have he_eq2 : ∀ (e : ↥(Hypergraph.cycleGraph K hK).edges), k ∈ e.1 → e ≠ e1 → e = e2 := by
        intro e he hne1
        rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, hi⟩
        have hki : k ∈ cycleEdge K hK i := by subst e; exact he
        rcases (cycleEdge_mem_iff K hK k i).mp hki with rfl | rfl
        · exact hi.symm
        · exact False.elim (hne1 hi.symm)
      let encK : ((Fin sch.L → sch.F) × sch.KeyType e1 × sch.KeyType e2) → sch.XType k := fun p =>
        sch.enc1 k p.1 fun e =>
          if h : e.1 = e1 then cast (congrArg sch.KeyType h.symm) p.2.1
          else cast (congrArg sch.KeyType (he_eq2 e.1 e.2 h).symm) p.2.2
      have henc : encK ∘ (fun ω => (sch.W k ω, sch.Z e1 ω, sch.Z e2 ω)) = sch.X k := by
        funext ω; dsimp only [Function.comp_apply, encK, SecAggScheme.X]
        congr 1; funext e; rcases e with ⟨e, he⟩; dsimp only [SecAggScheme.ZUser]
        split_ifs with h
        · subst h; rfl
        · have h2 : e = e2 := he_eq2 e he h
          subst h2; rfl
      have hge := H2Cond_nonneg sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e1 ω, sch.Z e2 ω))
      have hle := H2Cond_comp_right_le sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e1 ω, sch.Z e2 ω)) encK
      rw [henc] at hle
      have hself : H2Cond sch.dist (sch.X k) (sch.X k) = 0 := by
        unfold H2Cond
        have h1 : H2 sch.dist (fun ω => (sch.X k ω, sch.X k ω)) = H2 sch.dist (sch.X k) :=
          le_antisymm (H2_comp_le sch.dist (sch.X k) (fun x => (x, x)))
            (H2_comp_le sch.dist (fun ω => (sch.X k ω, sch.X k ω)) Prod.fst)
        linarith
      linarith
    have hind : I2Cond sch.dist (sch.Z e1) (sch.Z e2) (sch.W k) = 0 := by
      let pIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := {Sum.inr e1}
      let qIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := {Sum.inr e2}
      let rIdx : Finset (PrimIdx (Hypergraph.cycleGraph K hK)) := {Sum.inl k}
      have hsep : pIdx ∩ qIdx ⊆ rIdx := by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
        rw [Finset.mem_singleton] at h1 h2; rw [h1] at h2; injection h2 with heq; exact False.elim (he12 heq)
      have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx rIdx hsep
        (fun p => p ⟨Sum.inr e1, Finset.mem_singleton_self _⟩)
        (fun q => q ⟨Sum.inr e2, Finset.mem_singleton_self _⟩)
      change I2Cond sch.dist (sch.Z e1) (sch.Z e2) (restrictTuple (fun idx ω => ω idx) rIdx) = 0 at hi
      rw [I2Cond_eq_sub] at hi ⊢
      have he1 := H2Cond_eq_of_bij sch.dist (sch.Z e1) (restrictTuple (fun idx ω => ω idx) rIdx) (sch.W k)
        (fun f => f ⟨Sum.inl k, Finset.mem_singleton_self _⟩)
        (fun w x => by
          rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; exact w)
        rfl (by funext ω x; rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; rfl)
      have he2 := H2Cond_eq_of_bij sch.dist (sch.Z e1)
        (fun ω => (sch.Z e2 ω, restrictTuple (fun idx ω => ω idx) rIdx ω)) (fun ω => (sch.Z e2 ω, sch.W k ω))
        (fun p => (p.1, p.2 ⟨Sum.inl k, Finset.mem_singleton_self _⟩))
        (fun p => (p.1, fun x => by rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; exact p.2))
        rfl (by funext ω; refine Prod.ext rfl (funext fun x => ?_); rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; rfl)
      linarith
    -- `H(X k | W k) - H(X k | W k, Z e1) = I(X k; Z e1 | W k) = H(Z e1 | W k) - H(Z e1 | X k, W k)`
    -- `= H(Z e1 | W k, Z e2) - H(Z e1 | X k, W k) ≤ H(Z e1 | W k, Z e2) - H(Z e1 | X k, W k, Z e2)`
    -- `= I(X k; Z e1 | W k, Z e2) = H(X k | W k, Z e2) - H(X k | W k, Z e1, Z e2) = H(X k | W k, Z e2)`!
    have hcomm1 := I2Cond_comm sch.dist (sch.X k) (sch.Z e1) (sch.W k)
    have hcomm2 := I2Cond_comm sch.dist (sch.X k) (sch.Z e1) (fun ω => (sch.W k ω, sch.Z e2 ω))
    rw [I2Cond_eq_sub, I2Cond_eq_sub] at hcomm1 hcomm2
    rw [I2Cond_eq_sub] at hind
    have hle1 : H2Cond sch.dist (sch.Z e1) (fun ω => (sch.X k ω, (sch.W k ω, sch.Z e2 ω))) ≤
        H2Cond sch.dist (sch.Z e1) (fun ω => (sch.X k ω, sch.W k ω)) :=
      H2Cond_comp_right_le sch.dist (sch.Z e1) (fun ω => (sch.X k ω, (sch.W k ω, sch.Z e2 ω))) (fun p => (p.1, p.2.1))
    have hre1 : H2Cond sch.dist (sch.Z e1) (fun ω => (sch.Z e2 ω, sch.W k ω)) =
        H2Cond sch.dist (sch.Z e1) (fun ω => (sch.W k ω, sch.Z e2 ω)) :=
      H2Cond_eq_of_bij sch.dist (sch.Z e1) (fun ω => (sch.Z e2 ω, sch.W k ω)) (fun ω => (sch.W k ω, sch.Z e2 ω)) Prod.swap Prod.swap rfl rfl
    have hre2 : H2Cond sch.dist (sch.X k) (fun ω => (sch.Z e1 ω, sch.W k ω)) =
        H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e1 ω)) :=
      H2Cond_eq_of_bij sch.dist (sch.X k) (fun ω => (sch.Z e1 ω, sch.W k ω)) (fun ω => (sch.W k ω, sch.Z e1 ω)) Prod.swap Prod.swap rfl rfl
    have hre3 : H2Cond sch.dist (sch.X k) (fun ω => (sch.Z e1 ω, (sch.W k ω, sch.Z e2 ω))) =
        H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z e1 ω, sch.Z e2 ω)) :=
      H2Cond_eq_of_bij sch.dist (sch.X k) (fun ω => (sch.Z e1 ω, (sch.W k ω, sch.Z e2 ω)))
        (fun ω => (sch.W k ω, sch.Z e1 ω, sch.Z e2 ω)) (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, (p.1, p.2.2))) rfl rfl
    linarith
  unfold HqCond; rw [← add_div]
  exact (le_div_iff₀ hqpos).mpr (by linarith)

private lemma H2Cond_unit_right {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : ProbDist Ω) (X : Ω → α) : H2Cond P X (fun _ => ()) = H2 P X := by
  unfold H2Cond
  have h0 : H2 P (fun _ => ()) = 0 := by
    have ha := H2_nonneg P (fun _ => ()); have hb := H2_le_log2_card P (fun _ => ())
    simp [log2] at hb; linarith
  have hp : H2 P (fun ω => (X ω, ())) = H2 P X :=
    le_antisymm (H2_comp_le P X (fun x => (x, ())))
      (H2_comp_le P (fun ω => (X ω, ())) Prod.fst)
  linarith

private lemma cycle_Sigma_Z_eq {K U T : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U T)
    (Q : Finset (Fin K)) (hQne : Q.Nonempty)
    (ebnd : ↥H.edges) :
    H2Cond sch.dist (sch.Sigma Q) (sch.Z ebnd) = (sch.L : ℝ) * log2 sch.q := by
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hSQ : H2 sch.dist (sch.Sigma Q) = (sch.L : ℝ) * log2 sch.q := by
    have h1 := sch.HqCond_Sigma_D ∅ Q hQne (Finset.disjoint_empty_right _)
    unfold HqCond at h1
    have h2 : H2Cond sch.dist (sch.Sigma Q) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := (div_eq_iff (ne_of_gt hqpos)).mp h1
    have heD : H2Cond sch.dist (sch.Sigma Q) (sch.D ∅) = H2 sch.dist (sch.Sigma Q) := by
      rw [H2Cond_eq_of_bij sch.dist (sch.Sigma Q) (sch.D ∅) (fun _ => ())
        (fun _ => ()) (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
          fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _)))) rfl
        (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
              (funext fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _))))]
      exact H2Cond_unit_right sch.dist (sch.Sigma Q)
    linarith
  let pIdx : Finset (PrimIdx H) := Q.image Sum.inl
  let qIdx : Finset (PrimIdx H) := {Sum.inr ebnd}
  have hdisj : Disjoint pIdx qIdx := by
    rw [Finset.disjoint_right]
    intro x hx hp
    rw [Finset.mem_singleton] at hx; subst hx
    rcases Finset.mem_image.mp hp with ⟨_, _, heq⟩; exact nomatch heq
  have hind := congrArg shannonEntropy (piDist_restrict_indep sch.primDist hdisj)
  rw [InfoTheory.Bridge.shannonEntropy_prod, ← piDist_map_restrict sch.primDist pIdx, ← piDist_map_restrict sch.primDist qIdx] at hind
  change H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
      restrictTuple (fun idx ω => ω idx) qIdx ω)) =
    H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) +
    H2 sch.dist (restrictTuple (fun idx ω => ω idx) qIdx) at hind
  let eP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) ≃ (↥Q → Fin sch.L → sch.F) :=
    { toFun := fun f k => f ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩
      invFun := fun g idx => match idx with
        | ⟨Sum.inl k, hk⟩ => g ⟨k, by rcases Finset.mem_image.mp hk with ⟨k', hk', heq⟩; injection heq with hkk; exact hkk ▸ hk'⟩
        | ⟨Sum.inr _, h⟩ => False.elim (by rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; exact nomatch heq)
      left_inv := fun f => by
        funext idx; rcases idx with ⟨k | e, h⟩
        · rfl
        · exact False.elim (by rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; exact nomatch heq)
      right_inv := fun _ => rfl }
  let eQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) ≃ sch.KeyType ebnd :=
    { toFun := fun f => f ⟨Sum.inr ebnd, Finset.mem_singleton_self _⟩
      invFun := fun z idx => match idx with
        | ⟨Sum.inl _, h⟩ => False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
        | ⟨Sum.inr e, h⟩ => cast (congrArg sch.KeyType (by rw [Finset.mem_singleton] at h; injection h with he; exact he.symm)) z
      left_inv := fun f => by
        funext idx; rcases idx with ⟨k | e, h⟩
        · exact False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
        · have he : e = ebnd := by rw [Finset.mem_singleton] at h; injection h
          subst he; rfl
      right_inv := fun _ => rfl }
  have hp1 : H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) = H2 sch.dist (sch.WSet Q) :=
    H2_eq_of_bij sch.dist _ _ eP (fun _ => rfl)
  have hq1 : H2 sch.dist (restrictTuple (fun idx ω => ω idx) qIdx) = H2 sch.dist (sch.Z ebnd) :=
    H2_eq_of_bij sch.dist _ _ eQ (fun _ => rfl)
  have hpq : H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
      restrictTuple (fun idx ω => ω idx) qIdx ω)) =
      H2 sch.dist (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) :=
    H2_eq_of_bij sch.dist _ _ (eP.prodCongr eQ) (fun _ => rfl)
  have hWZ : H2Cond sch.dist (sch.Z ebnd) (sch.WSet Q) = H2 sch.dist (sch.Z ebnd) := by
    unfold H2Cond
    have hsw : H2 sch.dist (fun ω => (sch.Z ebnd ω, sch.WSet Q ω)) =
        H2 sch.dist (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) :=
      H2_eq_of_bij sch.dist _ _ (Equiv.prodComm _ _) (fun _ => rfl)
    linarith
  have hle1 : H2Cond sch.dist (sch.Z ebnd) (sch.WSet Q) ≤ H2Cond sch.dist (sch.Z ebnd) (sch.Sigma Q) := by
    let sumQ : (↥Q → Fin sch.L → sch.F) → (Fin sch.L → sch.F) := fun f l => ∑ k : ↥Q, f k l
    have hsum : sumQ ∘ sch.WSet Q = sch.Sigma Q := by
      funext ω l; exact Finset.sum_coe_sort Q (fun k => sch.W k ω l)
    have h := H2Cond_comp_right_le sch.dist (sch.Z ebnd) (sch.WSet Q) sumQ
    rw [hsum] at h; exact h
  have hle2 := H2Cond_le sch.dist (sch.Z ebnd) (sch.Sigma Q)
  have hSZ : H2Cond sch.dist (sch.Z ebnd) (sch.Sigma Q) = H2 sch.dist (sch.Z ebnd) := by linarith
  unfold H2Cond at hSZ ⊢
  have hsw2 : H2 sch.dist (fun ω => (sch.Sigma Q ω, sch.Z ebnd ω)) =
      H2 sch.dist (fun ω => (sch.Z ebnd ω, sch.Sigma Q ω)) :=
    H2_eq_of_bij sch.dist _ _ (Equiv.prodComm _ _) (fun _ => rfl)
  linarith

set_option maxHeartbeats 600000 in
/-- Helper: component determinacy for a component `Q ⊆ A` on `C_K` (`T = 0`) connected to `A \ Q`
    by a single boundary edge `ebnd`: `H_2(Sigma Q | X_Q, Y_Q^A, Z_{ebnd}) = 0`, and hence
    `H_2(X_Q, Y_Q^A) ≥ L * log2 q + H_2(X_Q | W_Q, Z_{ebnd})`. -/
lemma cycle_component_B_bound (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    (A Q : Finset (Fin K)) (hA : K - 1 ≤ A.card) (hQA : Q ⊆ A) (hQne : Q.Nonempty)
    (ebnd : ↥(Hypergraph.cycleGraph K hK).edges)
    (hbnd : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, ¬Disjoint e.1 Q → ¬Disjoint e.1 (A \ Q) → e = ebnd) :
    H2 sch.dist (fun ω => (sch.XSet Q ω, sch.YSet A Q hA hQA ω)) ≥
      (sch.L : ℝ) * log2 sch.q + H2Cond sch.dist (sch.XSet Q) (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) := by
  classical
  let H := Hypergraph.cycleGraph K hK
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let BQ (ω : sch.Omega) := (sch.XSet Q ω, sch.YSet A Q hA hQA ω)
  -- Step 1: Component determinacy `H2Cond (Sigma Q) (BQ, Z ebnd) = 0`!
  have hdetQ : H2Cond sch.dist (sch.Sigma Q) (fun ω => (BQ ω, sch.Z ebnd ω)) = 0 := by
    let eQ : Finset ↥H.edges := Finset.univ.filter fun e => ¬Disjoint e.1 Q
    let outV : Finset (Fin K) := A \ Q
    let outE : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 Q
    let pIdx : Finset (PrimIdx H) := Q.image Sum.inl ∪ eQ.image Sum.inr
    let qIdx : Finset (PrimIdx H) := outV.image Sum.inl ∪ outE.image Sum.inr
    have hsep : pIdx ∩ qIdx ⊆ ∅ := by
      intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨u, huQ, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨v, hvO, heq⟩; injection heq with huv; subst huv
        exact False.elim ((Finset.mem_sdiff.mp hvO).2 huQ)
      · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
      · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
      · rcases Finset.mem_image.mp h1 with ⟨e1, he1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨e2, he2, heq⟩; injection heq with hee; subst e2
        exact False.elim ((Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2)
    let Other (ω : sch.Omega) := (sch.WSet outV ω, restrictTuple (fun e ω => sch.Z e ω) outE ω)
    -- `(Sigma Q, BQ, Z ebnd) ⊥ Other` (unless `ebnd ∈ outE`, in which case `ebnd` is disjoint from `Q` so we condition on `Z ebnd`!)
    -- Actually `ebnd` might be in `eQ` OR `outE`, so put `rIdx := {Sum.inr ebnd}`!
    let pIdx' : Finset (PrimIdx H) := pIdx ∪ {Sum.inr ebnd}
    let rIdx : Finset (PrimIdx H) := {Sum.inr ebnd}
    have hsep' : pIdx' ∩ qIdx ⊆ rIdx := by
      intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact False.elim (Finset.notMem_empty x (hsep (Finset.mem_inter.mpr ⟨h1, h2⟩)))
      · exact h1
    let getP : ((idx : ↥pIdx') → sch.PrimCoord idx.1) →
        ((Fin sch.L → sch.F) × ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1))) := fun p =>
      let getZ (k : ↥Q) (e : {e : ↥H.edges // k.1 ∈ e.1}) : sch.KeyType e.1 :=
        p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩⟩, rfl⟩))⟩
      (fun l => ∑ k ∈ Q.attach, p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩ l,
       (fun k => sch.enc1 k.1 (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩) (getZ k),
        fun k => sch.enc2 A hA k.1 (hQA k.2) (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩) (getZ k)))
    let getQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
        ((∀ _ : ↥outV, Fin sch.L → sch.F) × (∀ e : ↥outE, sch.KeyType e.1)) := fun q =>
      (fun k => q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩)⟩,
       fun e => q ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩)
    have hi := I2Cond_piDist_eq_zero sch.primDist pIdx' qIdx rIdx hsep' getP getQ
    have hPeq : (fun ω => getP (restrictTuple (fun idx ω => ω idx) pIdx' ω)) = fun ω => (sch.Sigma Q ω, BQ ω) := by
      funext ω; exact Prod.ext (funext fun l => Finset.sum_attach Q (fun k => sch.W k ω l)) rfl
    have hQeq : (fun ω => getQ (restrictTuple (fun idx ω => ω idx) qIdx ω)) = Other := rfl
    change I2Cond sch.dist (fun ω => getP (restrictTuple (fun idx ω => ω idx) pIdx' ω))
      (fun ω => getQ (restrictTuple (fun idx ω => ω idx) qIdx ω))
      (restrictTuple (fun idx ω => ω idx) rIdx) = 0 at hi
    rw [hPeq, hQeq, I2Cond_eq_sub] at hi
    have hind : I2Cond sch.dist (fun ω => (sch.Sigma Q ω, BQ ω)) Other (sch.Z ebnd) = 0 := by
      rw [I2Cond_eq_sub]
      have he1 := H2Cond_eq_of_bij sch.dist (fun ω => (sch.Sigma Q ω, BQ ω)) (restrictTuple (fun idx ω => ω idx) rIdx) (sch.Z ebnd)
        (fun f => f ⟨Sum.inr ebnd, Finset.mem_singleton_self _⟩)
        (fun z x => by rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; exact z)
        rfl (by funext ω x; rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; rfl)
      have he2 := H2Cond_eq_of_bij sch.dist (fun ω => (sch.Sigma Q ω, BQ ω))
        (fun ω => (Other ω, restrictTuple (fun idx ω => ω idx) rIdx ω)) (fun ω => (Other ω, sch.Z ebnd ω))
        (fun p => (p.1, p.2 ⟨Sum.inr ebnd, Finset.mem_singleton_self _⟩))
        (fun p => (p.1, fun x => by rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; exact p.2))
        rfl (by funext ω; refine Prod.ext rfl (funext fun x => ?_); rcases x with ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; rfl)
      linarith
    have hdropO : H2Cond sch.dist (sch.Sigma Q) (fun ω => (BQ ω, sch.Z ebnd ω)) =
        H2Cond sch.dist (sch.Sigma Q) (fun ω => (Other ω, (BQ ω, sch.Z ebnd ω))) := by
      have hnn1 := I2Cond_nonneg sch.dist (sch.Sigma Q) Other (fun ω => (BQ ω, sch.Z ebnd ω))
      have hnn2 := I2Cond_nonneg sch.dist BQ Other (sch.Z ebnd)
      rw [I2Cond_eq_sub] at hind hnn1 hnn2
      have hc1 := H2Cond_pair_left sch.dist (sch.Sigma Q) BQ (sch.Z ebnd)
      have hc2 := H2Cond_pair_left sch.dist (sch.Sigma Q) BQ (fun ω => (Other ω, sch.Z ebnd ω))
      have hrb := H2Cond_reord_3b sch.dist (sch.Sigma Q) BQ Other (sch.Z ebnd)
      linarith
    rw [hdropO]
    -- `(Other, (BQ, Z ebnd))` determines `(XSet A, YSet A A)` and `Sigma outV`, hence `Sigma Q`!
    let obs (ω : sch.Omega) := (Other ω, (BQ ω, sch.Z ebnd ω))
    let toV : (((∀ _ : ↥outV, Fin sch.L → sch.F) × (∀ e : ↥outE, sch.KeyType e.1)) ×
        (((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) × sch.KeyType ebnd)) →
        ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥A, sch.YType A hA k.1)) := fun p =>
      let getZ_O (k : Fin K) (hkO : k ∈ outV) (e : {e : ↥H.edges // k ∈ e.1}) : sch.KeyType e.1 :=
        if hdQ : Disjoint e.1.1 Q then p.1.2 ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdQ⟩⟩
        else cast (congrArg sch.KeyType (hbnd e.1 hdQ (Finset.not_disjoint_iff.mpr ⟨k, e.2, hkO⟩)).symm) p.2.2
      (fun k => if hkQ : k.1 ∈ Q then p.2.1.1 ⟨k.1, hkQ⟩
        else sch.enc1 k.1 (p.1.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hkQ⟩⟩) (getZ_O k.1 (Finset.mem_sdiff.mpr ⟨k.2, hkQ⟩)),
       fun k => if hkQ : k.1 ∈ Q then p.2.1.2 ⟨k.1, hkQ⟩
        else sch.enc2 A hA k.1 k.2 (p.1.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hkQ⟩⟩) (getZ_O k.1 (Finset.mem_sdiff.mpr ⟨k.2, hkQ⟩)))
    have htoV : toV ∘ obs = fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω) := by
      funext ω; refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · dsimp only [Function.comp_apply, toV, obs, BQ, Other, SecAggScheme.XSet, SecAggScheme.X]
        by_cases hkQ : k.1 ∈ Q
        · rw [dif_pos hkQ]
        · rw [dif_neg hkQ]; congr 1; funext e; rcases e with ⟨e, he⟩; dsimp only [SecAggScheme.ZUser]
          split_ifs with hdQ
          · rfl
          · have h1 := hbnd e hdQ (Finset.not_disjoint_iff.mpr ⟨k.1, he, Finset.mem_sdiff.mpr ⟨k.2, hkQ⟩⟩)
            subst h1; rfl
      · dsimp only [Function.comp_apply, toV, obs, BQ, Other, SecAggScheme.YSet, SecAggScheme.Y]
        by_cases hkQ : k.1 ∈ Q
        · rw [dif_pos hkQ]
        · rw [dif_neg hkQ]; congr 1; funext e; rcases e with ⟨e, he⟩; dsimp only [SecAggScheme.ZUser]
          split_ifs with hdQ
          · rfl
          · have h1 := hbnd e hdQ (Finset.not_disjoint_iff.mpr ⟨k.1, he, Finset.mem_sdiff.mpr ⟨k.2, hkQ⟩⟩)
            subst h1; rfl
    have hdec0 := hvalid.1 A A hA Finset.Subset.rfl hA
    unfold HqCond at hdec0
    have hdec2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) = 0 :=
      (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
    have hSigA0 : H2Cond sch.dist (sch.Sigma A) obs = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.Sigma A) obs
      have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A) obs toV
      rw [htoV] at hle; linarith
    let subO : (Fin sch.L → sch.F) ×
        (((∀ _ : ↥outV, Fin sch.L → sch.F) × (∀ e : ↥outE, sch.KeyType e.1)) ×
         (((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) × sch.KeyType ebnd)) → (Fin sch.L → sch.F) :=
      fun p l => p.1 l - ∑ k ∈ outV.attach, p.2.1.1 k l
    have hsubO : (fun ω => subO (sch.Sigma A ω, obs ω)) = sch.Sigma Q := by
      funext ω l; dsimp only [subO, obs, Other, SecAggScheme.Sigma, SecAggScheme.WSet]
      rw [Finset.sum_attach outV (fun k => sch.W k ω l)]
      have hu : Q ∪ outV = A := Finset.union_sdiff_of_subset hQA
      rw [← hu, Finset.sum_union Finset.disjoint_sdiff]; ring
    have hle := H2Cond_comp_pair_le sch.dist (sch.Sigma A) obs subO
    rw [hsubO] at hle
    have hge := H2Cond_nonneg sch.dist (sch.Sigma Q) obs
    linarith
  -- Step 2: `H2(BQ) ≥ H2Cond BQ (Z ebnd) = H2Cond (BQ, Sigma Q) (Z ebnd) = H2Cond (Sigma Q) (Z ebnd) + H2Cond BQ (Sigma Q, Z ebnd)`
  -- `≥ L * log2 q + H2Cond BQ (WSet Q, Z ebnd) ≥ L * log2 q + H2Cond (XSet Q) (WSet Q, Z ebnd)`!
  have h1 := H2Cond_le sch.dist BQ (sch.Z ebnd)
  have hc1 := H2Cond_pair_left sch.dist (sch.Sigma Q) BQ (sch.Z ebnd)
  have hc2 := H2Cond_pair_left sch.dist BQ (sch.Sigma Q) (sch.Z ebnd)
  have hsw := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.Sigma Q ω, BQ ω)) (fun ω => (BQ ω, sch.Sigma Q ω))
    (sch.Z ebnd) Prod.swap Prod.swap rfl rfl
  -- `H2Cond (Sigma Q) (Z ebnd) = L * log2 q` (since `Sigma Q ⊥ Z ebnd`)!
  have hSigQ_Z : H2Cond sch.dist (sch.Sigma Q) (sch.Z ebnd) = (sch.L : ℝ) * log2 sch.q :=
    cycle_Sigma_Z_eq sch Q hQne ebnd
  have hB_ge : H2Cond sch.dist (sch.XSet Q) (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) ≤
      H2Cond sch.dist BQ (fun ω => (sch.Sigma Q ω, sch.Z ebnd ω)) := by
    have ha : H2Cond sch.dist (sch.XSet Q) (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) ≤
        H2Cond sch.dist BQ (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) :=
      H2Cond_comp_left_le sch.dist BQ Prod.fst (fun ω => (sch.WSet Q ω, sch.Z ebnd ω))
    have hb : H2Cond sch.dist BQ (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) ≤
        H2Cond sch.dist BQ (fun ω => (sch.Sigma Q ω, sch.Z ebnd ω)) := by
      let toSig : ((∀ _ : ↥Q, Fin sch.L → sch.F) × sch.KeyType ebnd) → ((Fin sch.L → sch.F) × sch.KeyType ebnd) :=
        fun p => (fun l => ∑ k ∈ Q.attach, p.1 k l, p.2)
      have hc : toSig ∘ (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) = fun ω => (sch.Sigma Q ω, sch.Z ebnd ω) := by
        funext ω; exact Prod.ext (funext fun l => Finset.sum_attach Q (fun k => sch.W k ω l)) rfl
      rw [← hc]
      exact H2Cond_comp_right_le sch.dist BQ (fun ω => (sch.WSet Q ω, sch.Z ebnd ω)) toSig
    linarith
  linarith

/-- Sequential conditioning along an acyclic path of vertices `p 0, ..., p (m - 1)` in `C_K`:
    if `e_t` is the edge entering `p t` (with `e_0` not incident to `p 1, ..., p (m - 1)`,
    and for `t ≥ 1`, `e_t` is the unique edge connecting `{p 0, ..., p (t-1)}` to `{p t, ..., p (m-1)}`),
    then `H_2(XSet Q | WSet Q, Z_{e_0}) ≥ ∑ t, H_2(X (p t) | W (p t), Z_{e_t})`. -/
lemma cycle_path_XSet_bound (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0)
    (m : ℕ) (p : Fin m → Fin K) (e : Fin m → ↥(Hypergraph.cycleGraph K hK).edges)
    (hp_inj : Function.Injective p)
    (hstep_edge : ∀ (t : Fin m) (he : ↥(Hypergraph.cycleGraph K hK).edges),
      p t ∈ he.1 → ∀ (s : Fin m), t.1 < s.1 → p s ∈ he.1 →
      ∃ hnext : t.1 + 1 < m, he = e ⟨t.1 + 1, hnext⟩)
    (he_disj : ∀ (t s : Fin m), t.1 < s.1 → p s ∉ (e t).1)
    (hm_pos : 0 < m) :
    H2Cond sch.dist (sch.XSet (Finset.univ.image p))
      (fun ω => (sch.WSet (Finset.univ.image p) ω, sch.Z (e ⟨0, hm_pos⟩) ω)) ≥
      ∑ t : Fin m, H2Cond sch.dist (sch.X (p t)) (fun ω => (sch.W (p t) ω, sch.Z (e t) ω)) := by
  classical
  let H := Hypergraph.cycleGraph K hK
  -- Induct on `m` (generalizing `p, e, hp_inj, hstep_edge, he0_disj, hm_pos`)!
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      -- `m = 1`: `Finset.univ.image p = {p 0}`!
      rw [Fin.sum_univ_one]
      have himg : Finset.univ.image p = {p 0} := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨t, rfl⟩; fin_cases t; rfl
        · rintro rfl; exact ⟨0, rfl⟩
      have h1 : H2Cond sch.dist (sch.XSet (Finset.univ.image p))
          (fun ω => (sch.WSet (Finset.univ.image p) ω, sch.Z (e ⟨0, hm_pos⟩) ω)) =
          H2Cond sch.dist (sch.X (p 0)) (fun ω => (sch.W (p 0) ω, sch.Z (e 0) ω)) := by
        have hL := H2Cond_left_eq_of_bij sch.dist (sch.XSet (Finset.univ.image p)) (sch.X (p 0))
          (fun ω => (sch.WSet (Finset.univ.image p) ω, sch.Z (e ⟨0, hm_pos⟩) ω))
          (fun f => f ⟨p 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩)
          (fun x u => cast (congrArg sch.XType (Finset.mem_singleton.mp (himg ▸ u.2)).symm) x) rfl
          (by funext ω u; rcases u with ⟨u, hu⟩; have hu0 := Finset.mem_singleton.mp (himg ▸ hu); subst hu0; rfl)
        rw [hL]
        exact H2Cond_eq_of_bij sch.dist (sch.X (p 0))
          (fun ω => (sch.WSet (Finset.univ.image p) ω, sch.Z (e ⟨0, hm_pos⟩) ω))
          (fun ω => (sch.W (p 0) ω, sch.Z (e 0) ω))
          (fun q => (q.1 ⟨p 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩, q.2))
          (fun q => (fun _ => q.1, q.2)) rfl
          (by funext ω; refine Prod.ext (funext fun u => ?_) rfl; rcases u with ⟨u, hu⟩; have hu0 := Finset.mem_singleton.mp (himg ▸ hu); subst hu0; rfl)
      linarith
    | succ r =>
      -- `m = r + 2 ≥ 2`: split off `p 0` and tail `p' := fun t => p t.succ`!
      let p' : Fin (r + 1) → Fin K := fun t => p t.succ
      let e' : Fin (r + 1) → ↥H.edges := fun t => e t.succ
      let Qall := Finset.univ.image p
      let Qtail := Finset.univ.image p'
      have hp0_not : p 0 ∉ Qtail := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
        have := hp_inj ht; exact Fin.succ_ne_zero t this
      have hQall_eq : Qall = insert (p 0) Qtail := by
        ext x; simp only [Qall, Qtail, p', Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun s => Or.inr ⟨s, rfl⟩) t
        · rintro (rfl | ⟨s, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨s.succ, rfl⟩
      -- Step A: `H2Cond (XSet Qall) (WSet Qall, Z (e 0)) = H2Cond (X (p 0)) (WSet Qall, Z (e 0)) + H2Cond (XSet Qtail) (X (p 0), WSet Qall, Z (e 0))`!
      have hsplit : H2Cond sch.dist (sch.XSet Qall) (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω)) =
          H2Cond sch.dist (sch.X (p 0)) (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω)) +
          H2Cond sch.dist (sch.XSet Qtail) (fun ω => (sch.X (p 0) ω, (sch.WSet Qall ω, sch.Z (e 0) ω))) := by
        have hbij : H2Cond sch.dist (sch.XSet Qall) (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω)) =
            H2Cond sch.dist (fun ω => (sch.XSet Qtail ω, sch.X (p 0) ω)) (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω)) :=
          H2Cond_left_eq_of_bij sch.dist (sch.XSet Qall) (fun ω => (sch.XSet Qtail ω, sch.X (p 0) ω))
            (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω))
            (fun f => (fun u => f ⟨u.1, by rw [hQall_eq]; exact Finset.mem_insert_of_mem u.2⟩,
                       f ⟨p 0, by rw [hQall_eq]; exact Finset.mem_insert_self _ _⟩))
            (fun q u => if h : u.1 = p 0 then cast (congrArg sch.XType h.symm) q.2
              else q.1 ⟨u.1, (Finset.mem_insert.mp (hQall_eq ▸ u.2)).resolve_left h⟩) rfl
            (by
              funext ω u; rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, SecAggScheme.XSet]
              split_ifs with h
              · subst h; rfl
              · rfl)
        rw [hbij]; exact H2Cond_pair_left sch.dist (sch.XSet Qtail) (sch.X (p 0)) (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω))
      -- Step B: First term `H2Cond (X (p 0)) (WSet Qall, Z (e 0)) = H2Cond (X (p 0)) (W (p 0), Z (e 0))`
      -- because `X (p 0)` depends only on `(W (p 0), ZUser (p 0))`, which is independent of `WSet Qtail`!
      have hterm0 : H2Cond sch.dist (sch.X (p 0)) (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω)) =
          H2Cond sch.dist (sch.X (p 0)) (fun ω => (sch.W (p 0) ω, sch.Z (e 0) ω)) := by
        let pIdx : Finset (PrimIdx H) := {Sum.inl (p 0)} ∪ Finset.univ.image Sum.inr
        let qIdx : Finset (PrimIdx H) := Qtail.image Sum.inl
        let rIdx : Finset (PrimIdx H) := {Sum.inl (p 0), Sum.inr (e 0)}
        have hsep : pIdx ∩ qIdx ⊆ rIdx := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          rcases Finset.mem_image.mp h2 with ⟨u, huT, rfl⟩
          rcases Finset.mem_union.mp h1 with h1 | h1
          · rw [Finset.mem_singleton] at h1; injection h1 with hu0; exact False.elim (hp0_not (hu0 ▸ huT))
          · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact nomatch heq
        let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) → sch.XType (p 0) := fun f =>
          sch.enc1 (p 0) (f ⟨Sum.inl (p 0), Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩)
            (fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, Finset.mem_univ _, rfl⟩)⟩)
        let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) → (∀ _ : ↥Qtail, Fin sch.L → sch.F) :=
          fun f u => f ⟨Sum.inl u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
        have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx rIdx hsep fP fQ
        change I2Cond sch.dist (sch.X (p 0)) (sch.WSet Qtail) (restrictTuple (fun idx ω => ω idx) rIdx) = 0 at hi
        rw [I2Cond_eq_sub] at hi
        let fromR0 : ((Fin sch.L → sch.F) × sch.KeyType (e 0)) → ((idx : ↥rIdx) → sch.PrimCoord idx.1) :=
          fun q x => match x with
            | ⟨Sum.inl _, _⟩ => q.1
            | ⟨Sum.inr ed, hed⟩ => cast (congrArg sch.KeyType (by
                rcases Finset.mem_insert.mp hed with h1 | h2
                · exact nomatch h1
                · rw [Finset.mem_singleton] at h2; injection h2 with heq; exact heq.symm)) q.2
        have he1 := H2Cond_eq_of_bij sch.dist (sch.X (p 0)) (restrictTuple (fun idx ω => ω idx) rIdx)
          (fun ω => (sch.W (p 0) ω, sch.Z (e 0) ω))
          (fun f => (f ⟨Sum.inl (p 0), Finset.mem_insert_self _ _⟩,
                     f ⟨Sum.inr (e 0), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
          fromR0 rfl
          (by
            funext ω x; rcases x with ⟨u | ed, hx⟩
            · have hu : u = p 0 := by
                rcases Finset.mem_insert.mp hx with h1 | h2
                · injection h1
                · rw [Finset.mem_singleton] at h2; exact nomatch h2
              subst hu; rfl
            · have hed : ed = e 0 := by
                rcases Finset.mem_insert.mp hx with h1 | h2
                · exact nomatch h1
                · rw [Finset.mem_singleton] at h2; injection h2
              subst hed; rfl)
        have he2 := H2Cond_eq_of_bij sch.dist (sch.X (p 0))
          (fun ω => (sch.WSet Qtail ω, restrictTuple (fun idx ω => ω idx) rIdx ω))
          (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω))
          (fun q => (fun u => if h : u.1 = p 0 then q.2 ⟨Sum.inl (p 0), Finset.mem_insert_self _ _⟩
              else q.1 ⟨u.1, (Finset.mem_insert.mp (hQall_eq ▸ u.2)).resolve_left h⟩,
            q.2 ⟨Sum.inr (e 0), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
          (fun q => (fun u => q.1 ⟨u.1, by rw [hQall_eq]; exact Finset.mem_insert_of_mem u.2⟩,
            fromR0 (q.1 ⟨p 0, by rw [hQall_eq]; exact Finset.mem_insert_self _ _⟩, q.2)))
          (by
            funext ω; refine Prod.ext (funext fun u => ?_) rfl
            rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, SecAggScheme.WSet, restrictTuple]
            change (if h : u = p 0 then sch.W (p 0) ω else sch.W u ω) = sch.W u ω
            split_ifs with h
            · subst h; rfl
            · rfl)
          (by
            funext ω; refine Prod.ext rfl (funext fun x => ?_)
            rcases x with ⟨u | ed, hx⟩
            · have hu : u = p 0 := by
                rcases Finset.mem_insert.mp hx with h1 | h2
                · injection h1
                · rw [Finset.mem_singleton] at h2; exact nomatch h2
              subst hu; rfl
            · have hed : ed = e 0 := by
                rcases Finset.mem_insert.mp hx with h1 | h2
                · exact nomatch h1
                · rw [Finset.mem_singleton] at h2; injection h2
              subst hed; rfl)
        linarith
      -- Step C: Second term: condition on `Z (e 1)` (reduces entropy!), and `(X (p 0), W (p 0), Z (e 0))` is
      -- independent of `(XSet Qtail, WSet Qtail)` given `Z (e 1)`!
      have hterm_tail : H2Cond sch.dist (sch.XSet Qtail) (fun ω => (sch.X (p 0) ω, (sch.WSet Qall ω, sch.Z (e 0) ω))) ≥
          H2Cond sch.dist (sch.XSet Qtail) (fun ω => (sch.WSet Qtail ω, sch.Z (e 1) ω)) := by
        have hcond : H2Cond sch.dist (sch.XSet Qtail) (fun ω => ((sch.X (p 0) ω, (sch.W (p 0) ω, sch.Z (e 0) ω)), (sch.WSet Qtail ω, sch.Z (e 1) ω))) ≤
            H2Cond sch.dist (sch.XSet Qtail) (fun ω => (sch.X (p 0) ω, (sch.WSet Qall ω, sch.Z (e 0) ω))) := by
          let proj : ((sch.XType (p 0) × ((Fin sch.L → sch.F) × sch.KeyType (e 0))) ×
              ((∀ _ : ↥Qtail, Fin sch.L → sch.F) × sch.KeyType (e 1))) →
              (sch.XType (p 0) × ((∀ _ : ↥Qall, Fin sch.L → sch.F) × sch.KeyType (e 0))) :=
            fun q => (q.1.1, (fun u => if h : u.1 = p 0 then q.1.2.1
              else q.2.1 ⟨u.1, (Finset.mem_insert.mp (hQall_eq ▸ u.2)).resolve_left h⟩, q.1.2.2))
          have hc : proj ∘ (fun ω => ((sch.X (p 0) ω, (sch.W (p 0) ω, sch.Z (e 0) ω)), (sch.WSet Qtail ω, sch.Z (e 1) ω))) =
              fun ω => (sch.X (p 0) ω, (sch.WSet Qall ω, sch.Z (e 0) ω)) := by
            funext ω; refine Prod.ext rfl (Prod.ext (funext fun u => ?_) rfl)
            rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, proj, SecAggScheme.WSet]
            split_ifs with h
            · subst h; rfl
            · rfl
          rw [← hc]
          exact H2Cond_comp_right_le sch.dist (sch.XSet Qtail)
            (fun ω => ((sch.X (p 0) ω, (sch.W (p 0) ω, sch.Z (e 0) ω)), (sch.WSet Qtail ω, sch.Z (e 1) ω))) proj
        -- Independence: `I(XSet Qtail; (X (p 0), W (p 0), Z (e 0)) | (WSet Qtail, Z (e 1))) = 0`!
        let eTail : Finset ↥H.edges := Finset.univ.filter fun ed => ¬Disjoint ed.1 Qtail
        let eHead : Finset ↥H.edges := (Finset.univ.filter fun ed => p 0 ∈ ed.1) ∪ {e 0}
        let pIdx : Finset (PrimIdx H) := Qtail.image Sum.inl ∪ eTail.image Sum.inr ∪ {Sum.inr (e 1)}
        let qIdx : Finset (PrimIdx H) := {Sum.inl (p 0)} ∪ eHead.image Sum.inr
        let rIdx : Finset (PrimIdx H) := Qtail.image Sum.inl ∪ {Sum.inr (e 1)}
        have hsep : pIdx ∩ qIdx ⊆ rIdx := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          rcases Finset.mem_union.mp h1 with h1 | h1
          · rcases Finset.mem_union.mp h1 with h1V | h1E
            · exact Finset.mem_union_left _ h1V
            · rcases Finset.mem_image.mp h1E with ⟨ed, hedT, rfl⟩
              rcases Finset.mem_union.mp h2 with h2V | h2E
              · rw [Finset.mem_singleton] at h2V; exact nomatch h2V
              · rcases Finset.mem_image.mp h2E with ⟨ed', hedH, heq⟩; injection heq with heq'; subst ed'
                have hndT := (Finset.mem_filter.mp hedT).2
                rw [Finset.not_disjoint_iff] at hndT
                rcases hndT with ⟨u, hued, huT⟩
                rcases Finset.mem_image.mp huT with ⟨s, _, rfl⟩
                rcases Finset.mem_union.mp hedH with hed0 | hede0
                · have hp0ed := (Finset.mem_filter.mp hed0).2
                  rcases hstep_edge 0 ed hp0ed s.succ (Nat.succ_pos _) hued with ⟨_, hEq⟩
                  exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (congrArg Sum.inr hEq))
                · rw [Finset.mem_singleton] at hede0; subst hede0
                  exact False.elim (he_disj 0 s.succ (Nat.succ_pos _) hued)
          · exact Finset.mem_union_right _ h1
        let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) → (∀ u : ↥Qtail, sch.XType u.1) := fun f u =>
          sch.enc1 u.1 (f ⟨Sum.inl u.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩))⟩)
            (fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨ed.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨u.1, ed.2, u.2⟩⟩, rfl⟩))⟩)
        let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) → (sch.XType (p 0) × ((Fin sch.L → sch.F) × sch.KeyType (e 0))) := fun f =>
          (sch.enc1 (p 0) (f ⟨Sum.inl (p 0), Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩)
             (fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr
               ⟨ed.1, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ed.2⟩), rfl⟩)⟩),
           (f ⟨Sum.inl (p 0), Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩,
            f ⟨Sum.inr (e 0), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e 0, Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩)⟩))
        have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx rIdx hsep fP fQ
        change I2Cond sch.dist (sch.XSet Qtail) (fun ω => (sch.X (p 0) ω, (sch.W (p 0) ω, sch.Z (e 0) ω)))
          (restrictTuple (fun idx ω => ω idx) rIdx) = 0 at hi
        rw [I2Cond_eq_sub] at hi
        let toR : ((idx : ↥rIdx) → sch.PrimCoord idx.1) → ((∀ _ : ↥Qtail, Fin sch.L → sch.F) × sch.KeyType (e 1)) :=
          fun f => (fun u => f ⟨Sum.inl u.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)⟩,
                    f ⟨Sum.inr (e 1), Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)
        let fromR : ((∀ _ : ↥Qtail, Fin sch.L → sch.F) × sch.KeyType (e 1)) → ((idx : ↥rIdx) → sch.PrimCoord idx.1) :=
          fun q idx => match idx with
            | ⟨Sum.inl u, hu⟩ => q.1 ⟨u, by
                rcases Finset.mem_union.mp hu with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨u', hu', heq⟩; injection heq with huu; exact huu ▸ hu'
                · rw [Finset.mem_singleton] at h2; exact nomatch h2⟩
            | ⟨Sum.inr ed, hed⟩ => cast (congrArg sch.KeyType (by
                rcases Finset.mem_union.mp hed with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact nomatch heq
                · rw [Finset.mem_singleton] at h2; injection h2 with hee; exact hee.symm)) q.2
        have hR1 : toR ∘ restrictTuple (fun idx ω => ω idx) rIdx = fun ω => (sch.WSet Qtail ω, sch.Z (e 1) ω) := rfl
        have hR2 : fromR ∘ (fun ω => (sch.WSet Qtail ω, sch.Z (e 1) ω)) = restrictTuple (fun idx ω => ω idx) rIdx := by
          funext ω idx; rcases idx with ⟨u | ed, h⟩
          · rfl
          · have hed : ed = e 1 := by
              rcases Finset.mem_union.mp h with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact nomatch heq
              · rw [Finset.mem_singleton] at h2; injection h2
            subst hed; rfl
        have he1 := H2Cond_eq_of_bij sch.dist (sch.XSet Qtail) (restrictTuple (fun idx ω => ω idx) rIdx)
          (fun ω => (sch.WSet Qtail ω, sch.Z (e 1) ω)) toR fromR hR1 hR2
        have he2 := H2Cond_eq_of_bij sch.dist (sch.XSet Qtail)
          (fun ω => ((sch.X (p 0) ω, (sch.W (p 0) ω, sch.Z (e 0) ω)), restrictTuple (fun idx ω => ω idx) rIdx ω))
          (fun ω => ((sch.X (p 0) ω, (sch.W (p 0) ω, sch.Z (e 0) ω)), (sch.WSet Qtail ω, sch.Z (e 1) ω)))
          (fun q => (q.1, toR q.2)) (fun q => (q.1, fromR q.2))
          (by funext ω; exact Prod.ext rfl (congrFun hR1 ω))
          (by funext ω; exact Prod.ext rfl (congrFun hR2 ω))
        linarith
      -- Step D: Apply IH to `(p', e')`!
      have hih := ih p' e' (fun a b h => Fin.succ_injective _ (hp_inj h))
        (fun t he ht s hts hs => by
          rcases hstep_edge t.succ he ht s.succ (Nat.succ_lt_succ hts) hs with ⟨hnext, hEq⟩
          exact ⟨Nat.lt_of_succ_lt_succ hnext, hEq⟩)
        (fun t s hts => he_disj t.succ s.succ (Nat.succ_lt_succ hts))
        (Nat.succ_pos r)
      have hih' : H2Cond sch.dist (sch.XSet Qtail) (fun ω => (sch.WSet Qtail ω, sch.Z (e 1) ω)) ≥
          ∑ t : Fin (r + 1), H2Cond sch.dist (sch.X (p t.succ)) (fun ω => (sch.W (p t.succ) ω, sch.Z (e t.succ) ω)) := hih
      change H2Cond sch.dist (sch.XSet Qall) (fun ω => (sch.WSet Qall ω, sch.Z (e 0) ω)) ≥
        ∑ t : Fin (r + 1 + 1), H2Cond sch.dist (sch.X (p t)) (fun ω => (sch.W (p t) ω, sch.Z (e t) ω))
      rw [Fin.sum_univ_succ]
      linarith

/-- Unified separator decomposition on `C_K` (`T = 0`, `U = K - 1`): for any dropout `d`,
    cut-vertex `v ∈ A = univ.erase d`, and two components `P0, P1` partitioning `A \ {v}`
    with boundary edges `e0, e1` incident to `v`,
    `∑ e, H_2(Z_e) ≥ 5 L log_2 q + H_2(X_{P0} | W_{P0}, Z_{e0}) + H_2(X_{P1} | W_{P1}, Z_{e1})
      - H_2(X_v | W_v, Z_{e0}) - H_2(X_v | W_v, Z_{e1})`. -/
private lemma cycle_sep_decomp (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    (d v : Fin K) (P0 P1 : Finset (Fin K))
    (hvA : v ∈ Finset.univ.erase d)
    (hP0A : P0 ⊆ Finset.univ.erase d) (hP1A : P1 ⊆ Finset.univ.erase d)
    (hP0ne : P0.Nonempty) (hP1ne : P1.Nonempty)
    (hv0 : v ∉ P0) (hv1 : v ∉ P1) (h01 : Disjoint P0 P1)
    (hcov : ∀ u ∈ Finset.univ.erase d, u = v ∨ u ∈ P0 ∨ u ∈ P1)
    (e0 e1 : ↥(Hypergraph.cycleGraph K hK).edges)
    (he01 : e0 ≠ e1) (hve0 : v ∈ e0.1) (hve1 : v ∈ e1.1)
    (he0P0 : ¬Disjoint e0.1 P0) (he1P1 : ¬Disjoint e1.1 P1)
    (hbnd0 : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, ¬Disjoint e.1 P0 → ¬Disjoint e.1 ((Finset.univ.erase d) \ P0) → e = e0)
    (hbnd1 : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, ¬Disjoint e.1 P1 → ¬Disjoint e.1 ((Finset.univ.erase d) \ P1) → e = e1)
    (hno01 : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, ¬(¬Disjoint e.1 P0 ∧ ¬Disjoint e.1 P1)) :
    ∑ e : ↥(Hypergraph.cycleGraph K hK).edges, H2 sch.dist (sch.Z e) ≥
      5 * (sch.L : ℝ) * log2 sch.q +
      H2Cond sch.dist (sch.XSet P0) (fun ω => (sch.WSet P0 ω, sch.Z e0 ω)) +
      H2Cond sch.dist (sch.XSet P1) (fun ω => (sch.WSet P1 ω, sch.Z e1 ω)) -
      H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e0 ω)) -
      H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e1 ω)) := by
  classical
  let H := Hypergraph.cycleGraph K hK
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let A : Finset (Fin K) := Finset.univ.erase d
  have hA : K - 1 ≤ A.card := by
    dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hZ := cycle_H2_XY_le_sum_Z K hK sch hvalid d
  dsimp only at hZ
  let B0 (ω : sch.Omega) := (sch.XSet P0 ω, sch.YSet A P0 hA hP0A ω)
  let B1 (ω : sch.Omega) := (sch.XSet P1 ω, sch.YSet A P1 hA hP1A ω)
  let Uv (ω : sch.Omega) := (sch.X v ω, sch.Y A hA v hvA ω)
  -- Step 1: `H2(X_A, Y_A^A) = H2(B0, B1) + H2Cond Uv (B0, B1)`!
  have hV_eq : H2 sch.dist (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) =
      H2 sch.dist (fun ω => (B0 ω, B1 ω)) + H2Cond sch.dist Uv (fun ω => (B0 ω, B1 ω)) := by
    have hbij : H2 sch.dist (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) =
        H2 sch.dist (fun ω => (Uv ω, (B0 ω, B1 ω))) := by
      let toU : ((∀ u : ↥A, sch.XType u.1) × (∀ u : ↥A, sch.YType A hA u.1)) →
          ((sch.XType v × sch.YType A hA v) ×
           (((∀ u : ↥P0, sch.XType u.1) × (∀ u : ↥P0, sch.YType A hA u.1)) ×
            ((∀ u : ↥P1, sch.XType u.1) × (∀ u : ↥P1, sch.YType A hA u.1)))) :=
        fun p => ((p.1 ⟨v, hvA⟩, p.2 ⟨v, hvA⟩),
          ((fun u => p.1 ⟨u.1, hP0A u.2⟩, fun u => p.2 ⟨u.1, hP0A u.2⟩),
           (fun u => p.1 ⟨u.1, hP1A u.2⟩, fun u => p.2 ⟨u.1, hP1A u.2⟩)))
      let fromU : ((sch.XType v × sch.YType A hA v) ×
           (((∀ u : ↥P0, sch.XType u.1) × (∀ u : ↥P0, sch.YType A hA u.1)) ×
            ((∀ u : ↥P1, sch.XType u.1) × (∀ u : ↥P1, sch.YType A hA u.1)))) →
          ((∀ u : ↥A, sch.XType u.1) × (∀ u : ↥A, sch.YType A hA u.1)) :=
        fun q =>
          (fun u =>
            if h0 : u.1 = v then cast (congrArg sch.XType h0.symm) q.1.1
            else if h1 : u.1 ∈ P0 then q.2.1.1 ⟨u.1, h1⟩
            else q.2.2.1 ⟨u.1, ((hcov u.1 u.2).resolve_left h0).resolve_left h1⟩,
           fun u =>
            if h0 : u.1 = v then cast (congrArg (sch.YType A hA) h0.symm) q.1.2
            else if h1 : u.1 ∈ P0 then q.2.1.2 ⟨u.1, h1⟩
            else q.2.2.2 ⟨u.1, ((hcov u.1 u.2).resolve_left h0).resolve_left h1⟩)
      have h1 : toU ∘ (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) =
          fun ω => (Uv ω, (B0 ω, B1 ω)) := rfl
      have h2 : fromU ∘ (fun ω => (Uv ω, (B0 ω, B1 ω))) =
          fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω) := by
        funext ω; refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
        · rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, fromU, Uv, B0, B1, SecAggScheme.XSet]
          split_ifs with h0 h1
          · subst h0; rfl
          · rfl
          · rfl
        · rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, fromU, Uv, B0, B1, SecAggScheme.YSet]
          split_ifs with h0 h1
          · subst h0; rfl
          · rfl
          · rfl
      exact le_antisymm
        (by rw [← h2]; exact H2_comp_le sch.dist (fun ω => (Uv ω, (B0 ω, B1 ω))) fromU)
        (by rw [← h1]; exact H2_comp_le sch.dist (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) toU)
    rw [hbij]; unfold H2Cond; ring
  -- Step 2: `B0 ⊥ B1`, so `H2(B0, B1) = H2(B0) + H2(B1)`!
  have hB01 : H2 sch.dist (fun ω => (B0 ω, B1 ω)) = H2 sch.dist B0 + H2 sch.dist B1 := by
    let eP0 : Finset ↥H.edges := Finset.univ.filter fun ed => ¬Disjoint ed.1 P0
    let eP1 : Finset ↥H.edges := Finset.univ.filter fun ed => ¬Disjoint ed.1 P1
    let pIdx : Finset (PrimIdx H) := P0.image Sum.inl ∪ eP0.image Sum.inr
    let qIdx : Finset (PrimIdx H) := P1.image Sum.inl ∪ eP1.image Sum.inr
    have hdisj : Disjoint pIdx qIdx := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with h1V | h1E
      · rcases Finset.mem_image.mp h1V with ⟨u, hu0, rfl⟩
        rcases Finset.mem_union.mp hx2 with h2V | h2E
        · rcases Finset.mem_image.mp h2V with ⟨u', hu1, heq⟩; injection heq with huu
          exact Finset.disjoint_left.mp h01 hu0 (huu ▸ hu1)
        · rcases Finset.mem_image.mp h2E with ⟨_, _, heq⟩; exact nomatch heq
      · rcases Finset.mem_image.mp h1E with ⟨ed, hed0, rfl⟩
        rcases Finset.mem_union.mp hx2 with h2V | h2E
        · rcases Finset.mem_image.mp h2V with ⟨_, _, heq⟩; exact nomatch heq
        · rcases Finset.mem_image.mp h2E with ⟨ed', hed1, heq⟩; injection heq with hee; subst ed'
          exact hno01 ed ⟨(Finset.mem_filter.mp hed0).2, (Finset.mem_filter.mp hed1).2⟩
    have hind := congrArg shannonEntropy (piDist_restrict_indep sch.primDist hdisj)
    rw [InfoTheory.Bridge.shannonEntropy_prod, ← piDist_map_restrict sch.primDist pIdx,
        ← piDist_map_restrict sch.primDist qIdx] at hind
    change H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
        restrictTuple (fun idx ω => ω idx) qIdx ω)) =
      H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) +
      H2 sch.dist (restrictTuple (fun idx ω => ω idx) qIdx) at hind
    let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) →
        ((∀ u : ↥P0, sch.XType u.1) × (∀ u : ↥P0, sch.YType A hA u.1)) := fun f =>
      (fun u => sch.enc1 u.1 (f ⟨Sum.inl u.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)⟩)
         (fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr
           ⟨ed.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨u.1, ed.2, u.2⟩⟩, rfl⟩)⟩),
       fun u => sch.enc2 A hA u.1 (hP0A u.2)
         (f ⟨Sum.inl u.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)⟩)
         (fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr
           ⟨ed.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨u.1, ed.2, u.2⟩⟩, rfl⟩)⟩))
    let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) →
        ((∀ u : ↥P1, sch.XType u.1) × (∀ u : ↥P1, sch.YType A hA u.1)) := fun f =>
      (fun u => sch.enc1 u.1 (f ⟨Sum.inl u.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)⟩)
         (fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr
           ⟨ed.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨u.1, ed.2, u.2⟩⟩, rfl⟩)⟩),
       fun u => sch.enc2 A hA u.1 (hP1A u.2)
         (f ⟨Sum.inl u.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)⟩)
         (fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr
           ⟨ed.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨u.1, ed.2, u.2⟩⟩, rfl⟩)⟩))
    have hI0 : I2 sch.dist B0 B1 = 0 := by
      have hge : 0 ≤ I2 sch.dist B0 B1 := by
        unfold I2; have h := H2Cond_le sch.dist B0 B1; unfold H2Cond at h; linarith
      have hle1 : I2 sch.dist B0 B1 ≤ I2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) B1 := by
        unfold I2; have h1 := H2Cond_comp_right_le sch.dist B1 (restrictTuple (fun idx ω => ω idx) pIdx) fP
        change H2Cond sch.dist B1 (restrictTuple (fun idx ω => ω idx) pIdx) ≤ H2Cond sch.dist B1 B0 at h1
        unfold H2Cond at h1
        have hsw1 : H2 sch.dist (fun ω => (B1 ω, restrictTuple (fun idx ω => ω idx) pIdx ω)) =
            H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω, B1 ω)) :=
          H2_eq_of_bij sch.dist _ _ (Equiv.prodComm _ _) (fun _ => rfl)
        have hsw2 : H2 sch.dist (fun ω => (B1 ω, B0 ω)) = H2 sch.dist (fun ω => (B0 ω, B1 ω)) :=
          H2_eq_of_bij sch.dist _ _ (Equiv.prodComm _ _) (fun _ => rfl)
        linarith
      have hle2 : I2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) B1 ≤
          I2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) (restrictTuple (fun idx ω => ω idx) qIdx) := by
        unfold I2; have h1 := H2Cond_comp_right_le sch.dist (restrictTuple (fun idx ω => ω idx) pIdx)
          (restrictTuple (fun idx ω => ω idx) qIdx) fQ
        change H2Cond sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) (restrictTuple (fun idx ω => ω idx) qIdx) ≤
          H2Cond sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) B1 at h1
        unfold H2Cond at h1; linarith
      have hI_pq : I2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) (restrictTuple (fun idx ω => ω idx) qIdx) = 0 := by
        unfold I2; linarith
      linarith
    unfold I2 at hI0; linarith
  -- Step 3: Component bounds on `B0` and `B1`!
  have hB0_ge := cycle_component_B_bound K hK sch hvalid A P0 hA hP0A hP0ne e0 hbnd0
  have hB1_ge := cycle_component_B_bound K hK sch hvalid A P1 hA hP1A hP1ne e1 hbnd1
  -- Step 4: Separator bound `thm_separator_sm_comm` on `S = {v}`, `m = 2`, `P = ![P0, P1]`!
  let Pparts : Fin 2 → Finset (Fin K) := ![P0, P1]
  have hPne : ∀ r : Fin 2, (Pparts r).Nonempty := fun r => by fin_cases r <;> [exact hP0ne; exact hP1ne]
  have hPdisj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (Pparts r₁) (Pparts r₂) := fun r1 r2 hne => by
    fin_cases r1 <;> fin_cases r2
    · exact absurd rfl hne
    · exact h01
    · exact h01.symm
    · exact absurd rfl hne
  have hPunion : Finset.univ.biUnion Pparts = (A \ ∅) \ {v} := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.sdiff_empty,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr⟩
      fin_cases r
      · exact ⟨hP0A hr, fun h => hv0 (h ▸ hr)⟩
      · exact ⟨hP1A hr, fun h => hv1 (h ▸ hr)⟩
    · rintro ⟨hxA, hxv⟩
      rcases hcov x hxA with rfl | h0 | h1
      · exact absurd rfl hxv
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  have hnoCross : ∀ e ∈ H.edges, Disjoint e ∅ →
      ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → ¬Disjoint e (Pparts r₁) → Disjoint e (Pparts r₂) := by
    intro e he _ r1 r2 hne h1
    by_contra h2
    fin_cases r1 <;> fin_cases r2
    · exact hne rfl
    · exact hno01 ⟨e, he⟩ ⟨h1, h2⟩
    · exact hno01 ⟨e, he⟩ ⟨h2, h1⟩
    · exact hne rfl
  have hE0_empty : (Finset.univ.filter fun e : ↥H.edges =>
      Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v} ∧ ∀ r : Fin 2, Disjoint e.1 (Pparts r)) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro _ hnd hall
    have hv_in : v ∈ e.1 := by
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨u, hu, hus⟩; rw [Finset.mem_singleton] at hus; exact hus ▸ hu
    -- `v` has degree 2 in `C_K`, and `e0 ≠ e1` both contain `v`, so `e = e0` or `e = e1`!
    have he_eq : e = e0 ∨ e = e1 := by
      rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, hi⟩
      rcases (cycleEdgeSub_bijective K hK).2 e0 with ⟨i0, hi0⟩
      rcases (cycleEdgeSub_bijective K hK).2 e1 with ⟨i1, hi1⟩
      have hvi : v ∈ cycleEdge K hK i := by rw [← hi] at hv_in; exact hv_in
      have hvi0 : v ∈ cycleEdge K hK i0 := by rw [← hi0] at hve0; exact hve0
      have hvi1 : v ∈ cycleEdge K hK i1 := by rw [← hi1] at hve1; exact hve1
      have h01' : i0 ≠ i1 := fun h => he01 (by rw [← hi0, ← hi1, h])
      rcases (cycleEdge_mem_iff K hK v i).mp hvi with hi_eq | hi_eq <;>
      rcases (cycleEdge_mem_iff K hK v i0).mp hvi0 with hA0 | hA0 <;>
      rcases (cycleEdge_mem_iff K hK v i1).mp hvi1 with hA1 | hA1
      · exact False.elim (h01' (by rw [hA0, hA1]))
      · exact Or.inl (by rw [← hi, ← hi0, hi_eq, hA0])
      · exact Or.inr (by rw [← hi, ← hi1, hi_eq, hA1])
      · exact False.elim (h01' (by rw [hA0, hA1]))
      · exact False.elim (h01' (by rw [hA0, hA1]))
      · exact Or.inr (by rw [← hi, ← hi1, hi_eq, hA1])
      · exact Or.inl (by rw [← hi, ← hi0, hi_eq, hA0])
      · exact False.elim (h01' (by rw [hA0, hA1]))
    rcases he_eq with rfl | rfl
    · exact he0P0 (hall 0)
    · exact he1P1 (hall 1)
  have hsm := thm_separator_sm_comm (K := K) (U := K - 1) (T := 0) (H := H)
    (by omega) (by omega) sch hvalid A ∅ {v} {v} hA (by simp)
    (by rw [Finset.sdiff_empty, Finset.singleton_subset_iff]; exact hvA) (Finset.singleton_nonempty v)
    Finset.Subset.rfl (by simpa using hA) (by omega) Pparts hPne hPdisj hPunion hnoCross
    (fun _ => ∅) (fun _ _ _ => Finset.disjoint_empty_left _)
    (by rw [hE0_empty]; ext e; simp)
  dsimp only at hsm
  rw [Finset.card_singleton] at hsm
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.cast_one, one_mul, Nat.cast_ofNat,
    Fin.sum_univ_two] at hsm
  -- Term 1 equals `H2Cond Uv (B0, B1)`:
  have hT1 : H2Cond sch.dist
      (fun ω => (sch.XSet {v} ω, sch.YSet A {v} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvA) ω))
      (fun ω => (sch.D ∅ ω, fun r : Fin 2 => (sch.XSet (Pparts r) ω,
        sch.YSet A (Pparts r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))) =
      H2Cond sch.dist Uv (fun ω => (B0 ω, B1 ω)) := by
    have hL := H2Cond_left_eq_of_bij sch.dist
      (fun ω => (sch.XSet {v} ω, sch.YSet A {v} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvA) ω)) Uv
      (fun ω => (sch.D ∅ ω, fun r : Fin 2 => (sch.XSet (Pparts r) ω,
        sch.YSet A (Pparts r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)))
      (fun p => (p.1 ⟨v, Finset.mem_singleton_self _⟩, p.2 ⟨v, Finset.mem_singleton_self _⟩))
      (fun q => (fun u => cast (congrArg sch.XType (Finset.mem_singleton.mp u.2).symm) q.1,
                 fun u => cast (congrArg (sch.YType A hA) (Finset.mem_singleton.mp u.2).symm) q.2))
      rfl
      (by
        funext ω; refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
        · rcases u with ⟨u, hu⟩; have huv := Finset.mem_singleton.mp hu; subst huv; rfl
        · rcases u with ⟨u, hu⟩; have huv := Finset.mem_singleton.mp hu; subst huv; rfl)
    rw [hL]
    exact H2Cond_eq_of_bij sch.dist Uv _ (fun ω => (B0 ω, B1 ω))
      (fun p => (p.2 0, p.2 1))
      (fun q => ((fun u => False.elim (Finset.notMem_empty u.1 u.2),
         fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))),
        fun r => match r with | ⟨0, _⟩ => q.1 | ⟨1, _⟩ => q.2))
      rfl
      (by
        funext ω; refine Prod.ext
          (Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
            (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))))
          (funext fun r => ?_)
        fin_cases r <;> rfl)
  -- Membership of `e1` in the `r = 0` difference set and `e0` in the `r = 1` difference set:
  have he1_in : e1 ∈ ({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) \
      (({e ∈ ({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) | ¬Disjoint e.1 (Pparts 0)}) ∪ ∅) := by
    simp only [Finset.union_empty, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.disjoint_empty_right, not_and, not_not]
    exact ⟨Finset.not_disjoint_iff.mpr ⟨v, hve1, Finset.mem_singleton_self _⟩,
      fun _ => by by_contra hnd0; exact hno01 e1 ⟨hnd0, he1P1⟩⟩
  have he0_in : e0 ∈ ({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) \
      (({e ∈ ({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) | ¬Disjoint e.1 (Pparts 1)}) ∪ ∅) := by
    simp only [Finset.union_empty, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.disjoint_empty_right, not_and, not_not]
    exact ⟨Finset.not_disjoint_iff.mpr ⟨v, hve0, Finset.mem_singleton_self _⟩,
      fun _ => by by_contra hnd1; exact hno01 e0 ⟨he0P0, hnd1⟩⟩
  let rhs0 := fun ω =>
      ((sch.D ∅ ω, fun r : Fin 2 => (sch.XSet (Pparts r) ω,
          sch.YSet A (Pparts r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {v} ω, sch.YSet A {v} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          (({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) \
            (({e ∈ ({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) | ¬Disjoint e.1 (Pparts 0)}) ∪ ∅)) ω)
  let rhs1 := fun ω =>
      ((sch.D ∅ ω, fun r : Fin 2 => (sch.XSet (Pparts r) ω,
          sch.YSet A (Pparts r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {v} ω, sch.YSet A {v} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          (({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) \
            (({e ∈ ({e : ↥H.edges | Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}} : Finset ↥H.edges) | ¬Disjoint e.1 (Pparts 1)}) ∪ ∅)) ω)
  have hT2 : H2Cond sch.dist (sch.WSet {v}) rhs0 ≤
      H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.Z e1 ω)) := by
    have hL := H2Cond_left_eq_of_bij sch.dist (sch.WSet {v}) (sch.W v) rhs0
      (fun f => f ⟨v, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
      (by funext ω u; rcases u with ⟨u, hu⟩; have huv := Finset.mem_singleton.mp hu; subst huv; rfl)
    rw [hL]
    exact H2Cond_comp_right_le sch.dist (sch.W v) rhs0
      (fun p => (p.2.1.1 ⟨v, Finset.mem_singleton_self _⟩, p.2.2 ⟨e1, he1_in⟩))
  have hT3 : H2Cond sch.dist (sch.WSet {v}) rhs1 ≤
      H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.Z e0 ω)) := by
    have hL := H2Cond_left_eq_of_bij sch.dist (sch.WSet {v}) (sch.W v) rhs1
      (fun f => f ⟨v, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
      (by funext ω u; rcases u with ⟨u, hu⟩; have huv := Finset.mem_singleton.mp hu; subst huv; rfl)
    rw [hL]
    exact H2Cond_comp_right_le sch.dist (sch.W v) rhs1
      (fun p => (p.2.1.1 ⟨v, Finset.mem_singleton_self _⟩, p.2.2 ⟨e0, he0_in⟩))
  have hsm_mul : H2Cond sch.dist Uv (fun ω => (B0 ω, B1 ω)) +
      H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.Z e1 ω)) +
      H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.Z e0 ω)) ≥ 3 * (sch.L : ℝ) * log2 sch.q := by
    unfold HqCond at hsm
    have h1 := mul_le_mul_of_nonneg_right hsm (le_of_lt hqpos)
    field_simp [ne_of_gt hqpos] at h1
    linarith
  have hw0 : H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.Z e0 ω)) ≤
      H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e0 ω)) :=
    (div_le_div_iff_of_pos_right hqpos).mp (cycle_HW_le_HX K hK sch hvalid v e0)
  have hw1 : H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.Z e1 ω)) ≤
      H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e1 ω)) :=
    (div_le_div_iff_of_pos_right hqpos).mp (cycle_HW_le_HX K hK sch hvalid v e1)
  linarith

/-- **Theorem 6, Part 3 (Cycles `C_K`, Eq. (19)):** Unconditional key-sum floor
    `∑ e, Re e ≥ (K + 6) / 2` on `C_K` (`K ≥ 4`, `U = K - 1`, `T = 0`). -/
theorem thm_separator_cycle_eq19 (K : ℕ) (hK : 4 ≤ K)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.cycleGraph K hK).edges → ℝ}
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0)
    (hach : sch.AchievesRates R1 R2 Re) :
    ∑ e : ↥(Hypergraph.cycleGraph K hK).edges, Re e ≥ ((K + 6 : ℕ) : ℝ) / 2 := by
  classical
  haveI : NeZero K := ⟨by omega⟩
  let H := Hypergraph.cycleGraph K hK
  have hvalid := hach.1
  have hLpos : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hadd_ne : ∀ (x : Fin K) {a b : ℕ}, a < K → b < K → a ≠ b → finAdd x a ≠ finAdd x b := by
    intro x a b ha hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact finAdd_ne_of_lt x h (by omega)
    · exact (finAdd_ne_of_lt x h (by omega)).symm
  let aPlus (k : Fin K) : ℝ := H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z (cycleEdgeSub K hK k) ω))
  let aMinus (k : Fin K) : ℝ := H2Cond sch.dist (sch.X k) (fun ω => (sch.W k ω, sch.Z (cycleEdgeSub K hK (finSub k 1)) ω))
  -- Helper: `finAdd (finAdd d a) b = finAdd d (a + b)` and `finSub (finSub d a) b = finSub d (a + b)`!
  have hfinAdd_add : ∀ (x : Fin K) (a b : ℕ), finAdd (finAdd x a) b = finAdd x (a + b) := by
    intro x a b; ext; dsimp [finAdd]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hfinAdd_sub1 : ∀ (x : Fin K) (a : ℕ), 1 ≤ a → finSub (finAdd x a) 1 = finAdd x (a - 1) := by
    intro x a ha; ext; dsimp [finAdd, finSub]
    rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
    have : x.1 + a + (K - 1) = x.1 + (a - 1) + K := by omega
    rw [this, Nat.add_mod_right]
  have hfinSub_add : ∀ (x : Fin K) (a b : ℕ), a < K → b < K → a + b < K →
      finSub (finSub x a) b = finSub x (a + b) := by
    intro x a b ha hb hab; ext; dsimp [finSub]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, Nat.mod_add_mod]
    have : x.1 + (K - a) + (K - b) = x.1 + (K - (a + b)) + K := by omega
    rw [this, Nat.add_mod_right]
  have hfinSub_eq_add : ∀ (x : Fin K) (a : ℕ), a < K → finSub x a = finAdd x (K - a) := by
    intro x a ha; ext; dsimp [finSub, finAdd]; rw [Nat.mod_eq_of_lt ha]
  -- Forward orientation for each `d : Fin K`:
  have hfwd : ∀ d : Fin K,
      ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≥
        5 * (sch.L : ℝ) * log2 sch.q + aPlus (finAdd d 1) +
        (∑ t : Fin (K - 3), aMinus (finAdd d (t.1 + 3))) -
        aMinus (finAdd d 2) - aPlus (finAdd d 2) := by
    intro d
    let v := finAdd d 2
    let p : Fin (K - 3) → Fin K := fun t => finAdd d (t.1 + 3)
    let ep : Fin (K - 3) → ↥H.edges := fun t => cycleEdgeSub K hK (finAdd d (t.1 + 2))
    let P0 : Finset (Fin K) := {finAdd d 1}
    let P1 : Finset (Fin K) := Finset.univ.image p
    let e0 := cycleEdgeSub K hK (finAdd d 1)
    let e1 := cycleEdgeSub K hK (finAdd d 2)
    have hvA : v ∈ Finset.univ.erase d := Finset.mem_erase.mpr ⟨by
      intro h; exact hadd_ne d (a := 2) (b := 0) (by omega) (by omega) (by omega) (h.trans (finAdd_zero d).symm), Finset.mem_univ _⟩
    have hP0A : P0 ⊆ Finset.univ.erase d := Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨by
      intro h; exact hadd_ne d (a := 1) (b := 0) (by omega) (by omega) (by omega) (h.trans (finAdd_zero d).symm), Finset.mem_univ _⟩)
    have hP1A : P1 ⊆ Finset.univ.erase d := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨by
        intro h; exact hadd_ne d (a := t.1 + 3) (b := 0) (by omega) (by omega) (by omega) (h.trans (finAdd_zero d).symm), Finset.mem_univ _⟩
    have hP1ne : P1.Nonempty := ⟨p ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have hv0 : v ∉ P0 := by
      rw [Finset.mem_singleton]; exact hadd_ne d (a := 2) (b := 1) (by omega) (by omega) (by omega)
    have hv1 : v ∉ P1 := by
      intro h; rcases Finset.mem_image.mp h with ⟨t, _, ht⟩
      exact hadd_ne d (a := t.1 + 3) (b := 2) (by omega) (by omega) (by omega) ht
    have h01 : Disjoint P0 P1 := by
      rw [Finset.disjoint_singleton_left]; intro h; rcases Finset.mem_image.mp h with ⟨t, _, ht⟩
      exact hadd_ne d (a := t.1 + 3) (b := 1) (by omega) (by omega) (by omega) ht
    have hcov : ∀ u ∈ Finset.univ.erase d, u = v ∨ u ∈ P0 ∨ u ∈ P1 := by
      intro u hu
      have hud : u ≠ d := (Finset.mem_erase.mp hu).1
      let r := (u.1 + K - d.1) % K
      have hr_lt : r < K := Nat.mod_lt _ (by omega)
      have hu_eq : u = finAdd d r := by
        ext; dsimp [finAdd, r]
        rw [Nat.add_mod_mod]
        have : d.1 + (u.1 + K - d.1) = u.1 + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
      have hr_pos : 0 < r := by
        by_contra h0; push_neg at h0
        have hr0 : r = 0 := by omega
        exact hud (hu_eq.trans (by rw [hr0, finAdd_zero]))
      by_cases h1 : r = 1
      · exact Or.inr (Or.inl (Finset.mem_singleton.mpr (hu_eq.trans (by rw [h1]))))
      · by_cases h2 : r = 2
        · exact Or.inl (hu_eq.trans (by rw [h2]))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨⟨r - 3, by omega⟩, Finset.mem_univ _,
            by dsimp [p]; rw [show r - 3 + 3 = r by omega]; exact hu_eq.symm⟩))
    have he01 : e0 ≠ e1 := fun h =>
      finAdd_ne_of_lt d (b := 1) (c := 2) (by omega) (by omega) (cycleEdge_inj K hK (congrArg Subtype.val h))
    have hve0 : v ∈ e0.1 := by
      change finAdd d 2 ∈ cycleEdge K hK (finAdd d 1)
      rw [cycleEdge, Finset.mem_insert, Finset.mem_singleton]; right; exact (hfinAdd_add d 1 1).symm
    have hve1 : v ∈ e1.1 := Finset.mem_insert_self _ _
    have he0P0 : ¬Disjoint e0.1 P0 :=
      Finset.not_disjoint_iff.mpr ⟨finAdd d 1, Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩
    have he1P1 : ¬Disjoint e1.1 P1 :=
      Finset.not_disjoint_iff.mpr ⟨finAdd d 3, by
        change finAdd d 3 ∈ cycleEdge K hK (finAdd d 2)
        rw [cycleEdge, Finset.mem_insert, Finset.mem_singleton]; right; exact (hfinAdd_add d 2 1).symm,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have hbnd0 : ∀ e : ↥H.edges, ¬Disjoint e.1 P0 → ¬Disjoint e.1 ((Finset.univ.erase d) \ P0) → e = e0 := by
      intro e h1 h2
      rcases Finset.not_disjoint_iff.mp h1 with ⟨x, hxe, hx0⟩
      rw [Finset.mem_singleton] at hx0; subst hx0
      rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, hi⟩
      have hxi : finAdd d 1 ∈ cycleEdge K hK i := by rw [← hi] at hxe; exact hxe
      rcases (cycleEdge_mem_iff K hK (finAdd d 1) i).mp hxi with rfl | hsub
      · exact hi.symm
      · exfalso
        have hi_d : i = d := by rw [hsub, hfinAdd_sub1 d 1 (by omega), finAdd_zero]
        rw [← hi, hi_d] at h2
        rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hyA⟩
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton] at hyA
        rcases Finset.mem_insert.mp hye with rfl | hy1
        · exact hyA.1.1 rfl
        · rw [Finset.mem_singleton] at hy1; exact hyA.2 hy1
    have hno01 : ∀ e : ↥H.edges, ¬(¬Disjoint e.1 P0 ∧ ¬Disjoint e.1 P1) := by
      intro e ⟨h1, h2⟩
      have he_eq : e = e0 := hbnd0 e h1 (by
        rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hy1⟩
        exact Finset.not_disjoint_iff.mpr ⟨y, hye, Finset.mem_sdiff.mpr ⟨hP1A hy1, Finset.disjoint_right.mp h01 hy1⟩⟩)
      subst he_eq
      rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hy1⟩
      rcases Finset.mem_image.mp hy1 with ⟨t, _, rfl⟩
      rcases Finset.mem_insert.mp hye with heq | heq
      · exact hadd_ne d (a := t.1 + 3) (b := 1) (by omega) (by omega) (by omega) heq
      · rw [Finset.mem_singleton] at heq
        change p t = finAdd (finAdd d 1) 1 at heq
        rw [hfinAdd_add] at heq
        exact hadd_ne d (a := t.1 + 3) (b := 2) (by omega) (by omega) (by omega) heq
    have hbnd1 : ∀ e : ↥H.edges, ¬Disjoint e.1 P1 → ¬Disjoint e.1 ((Finset.univ.erase d) \ P1) → e = e1 := by
      intro e h1 h2
      rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hyA⟩
      rw [Finset.mem_sdiff] at hyA
      rcases hcov y hyA.1 with rfl | hy0 | hy1
      · rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, hi⟩
        have hvi : finAdd d 2 ∈ cycleEdge K hK i := by rw [← hi] at hye; exact hye
        rcases (cycleEdge_mem_iff K hK (finAdd d 2) i).mp hvi with rfl | hsub
        · exact hi.symm
        · exfalso
          have hi_1 : i = finAdd d 1 := by rw [hsub, hfinAdd_sub1 d 2 (by omega)]
          have : e = e0 := by rw [← hi, hi_1]
          exact hno01 e ⟨this ▸ he0P0, h1⟩
      · exact False.elim (hno01 e ⟨Finset.not_disjoint_iff.mpr ⟨y, hye, hy0⟩, h1⟩)
      · exact False.elim (hyA.2 hy1)
    have hsep := cycle_sep_decomp K hK sch hvalid d v P0 P1 hvA hP0A hP1A (Finset.singleton_nonempty _) hP1ne
      hv0 hv1 h01 hcov e0 e1 he01 hve0 hve1 he0P0 he1P1 hbnd0 hbnd1 hno01
    have hP0_eq : H2Cond sch.dist (sch.XSet P0) (fun ω => (sch.WSet P0 ω, sch.Z e0 ω)) = aPlus (finAdd d 1) := by
      have hL := H2Cond_left_eq_of_bij sch.dist (sch.XSet P0) (sch.X (finAdd d 1)) (fun ω => (sch.WSet P0 ω, sch.Z e0 ω))
        (fun f => f ⟨finAdd d 1, Finset.mem_singleton_self _⟩)
        (fun x u => cast (congrArg sch.XType (Finset.mem_singleton.mp u.2).symm) x) rfl
        (by funext ω u; rcases u with ⟨u, hu⟩; have := Finset.mem_singleton.mp hu; subst this; rfl)
      rw [hL]
      exact H2Cond_eq_of_bij sch.dist (sch.X (finAdd d 1)) _ (fun ω => (sch.W (finAdd d 1) ω, sch.Z e0 ω))
        (fun q => (q.1 ⟨finAdd d 1, Finset.mem_singleton_self _⟩, q.2))
        (fun q => (fun _ => q.1, q.2)) rfl
        (by funext ω; refine Prod.ext (funext fun u => ?_) rfl; rcases u with ⟨u, hu⟩; have := Finset.mem_singleton.mp hu; subst this; rfl)
    have hP1_ge := cycle_path_XSet_bound K hK sch (K - 3) p ep
      (fun a b hab => by
        by_contra hne; have : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
        exact hadd_ne d (a := a.1 + 3) (b := b.1 + 3) (by omega) (by omega) (by omega) hab)
      (fun t he ht s hts hs => by
        rcases (cycleEdgeSub_bijective K hK).2 he with ⟨i, hi⟩
        have hti : p t ∈ cycleEdge K hK i := by rw [← hi] at ht; exact ht
        have hsi : p s ∈ cycleEdge K hK i := by rw [← hi] at hs; exact hs
        rcases (cycleEdge_mem_iff K hK (p t) i).mp hti with rfl | hsub
        · rcases (cycleEdge_mem_iff K hK (p s) (p t)).mp hsi with h1 | h1
          · exact False.elim (hadd_ne d (a := t.1 + 3) (b := s.1 + 3) (by omega) (by omega) (by omega) h1)
          · have h2 : finAdd d (t.1 + 4) = p s := by
              calc finAdd d (t.1 + 4) = finAdd (p t) 1 := (hfinAdd_add d (t.1 + 3) 1).symm
                _ = finAdd (finSub (p s) 1) 1 := by rw [h1]
                _ = p s := by rw [hfinAdd_sub1 d (s.1 + 3) (by omega), hfinAdd_add]; exact congrArg (finAdd d) (by omega)
            have hst1 : s.1 = t.1 + 1 := by
              by_contra hne; exact hadd_ne d (a := t.1 + 4) (b := s.1 + 3) (by omega) (by omega) (by omega) h2
            refine ⟨by omega, ?_⟩
            rw [← hi]
        · rcases (cycleEdge_mem_iff K hK (p s) i).mp hsi with h1 | h1
          · rw [hsub, hfinAdd_sub1 d (t.1 + 3) (by omega)] at h1
            exact False.elim (hadd_ne d (a := t.1 + 2) (b := s.1 + 3) (by omega) (by omega) (by omega) h1)
          · have : finAdd d (s.1 + 3 - 1) = finAdd d (t.1 + 3 - 1) := by
              rw [← hfinAdd_sub1 d (s.1 + 3) (by omega), ← hfinAdd_sub1 d (t.1 + 3) (by omega), ← h1, ← hsub]
            exact False.elim (hadd_ne d (a := s.1 + 3 - 1) (b := t.1 + 3 - 1) (by omega) (by omega) (by omega) this))
      (fun t s hts hmem => by
        rcases Finset.mem_insert.mp hmem with h1 | h1
        · exact hadd_ne d (a := s.1 + 3) (b := t.1 + 2) (by omega) (by omega) (by omega) h1
        · rw [Finset.mem_singleton] at h1
          change p s = finAdd (finAdd d (t.1 + 2)) 1 at h1
          rw [hfinAdd_add] at h1
          exact hadd_ne d (a := s.1 + 3) (b := t.1 + 3) (by omega) (by omega) (by omega) h1)
      (by omega)
    have hep0 : ep ⟨0, by omega⟩ = e1 := rfl
    have hsum_eq : (∑ t : Fin (K - 3), H2Cond sch.dist (sch.X (p t)) (fun ω => (sch.W (p t) ω, sch.Z (ep t) ω))) =
        ∑ t : Fin (K - 3), aMinus (finAdd d (t.1 + 3)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have he_eq : ep t = cycleEdgeSub K hK (finSub (finAdd d (t.1 + 3)) 1) := by
        dsimp [ep]; rw [hfinAdd_sub1 d (t.1 + 3) (by omega)]; rfl
      rw [he_eq]
    have hv_e0 : H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e0 ω)) = aMinus (finAdd d 2) := by
      have : e0 = cycleEdgeSub K hK (finSub (finAdd d 2) 1) := by
        dsimp [e0]; rw [hfinAdd_sub1 d 2 (by omega)]
      rw [this]
    have hv_e1 : H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e1 ω)) = aPlus (finAdd d 2) := rfl
    rw [hP0_eq, hv_e0, hv_e1] at hsep
    rw [hep0, hsum_eq] at hP1_ge
    linarith
  -- Backward orientation for each `d : Fin K`:
  have hbwd : ∀ d : Fin K,
      ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≥
        5 * (sch.L : ℝ) * log2 sch.q + aMinus (finSub d 1) +
        (∑ t : Fin (K - 3), aPlus (finSub d (t.1 + 3))) -
        aPlus (finSub d 2) - aMinus (finSub d 2) := by
    intro d
    let v := finSub d 2
    let p : Fin (K - 3) → Fin K := fun t => finSub d (t.1 + 3)
    let ep : Fin (K - 3) → ↥H.edges := fun t => cycleEdgeSub K hK (finSub d (t.1 + 3))
    let P0 : Finset (Fin K) := {finSub d 1}
    let P1 : Finset (Fin K) := Finset.univ.image p
    let e0 := cycleEdgeSub K hK (finSub d 2)
    let e1 := cycleEdgeSub K hK (finSub d 3)
    have hsub_ne : ∀ {a b : ℕ}, a < K → b < K → a ≠ b → finSub d a ≠ finSub d b := by
      intro a b ha hb hab heq
      rw [hfinSub_eq_add d a ha, hfinSub_eq_add d b hb] at heq
      by_cases ha0 : a = 0
      · subst ha0; rw [Nat.sub_zero] at heq
        have : finAdd d K = finAdd d 0 := by ext; dsimp [finAdd]; rw [Nat.add_mod_right]
        rw [this] at heq; exact hadd_ne d (a := 0) (b := K - b) (by omega) (by omega) (by omega) heq
      · by_cases hb0 : b = 0
        · subst hb0; rw [Nat.sub_zero] at heq
          have : finAdd d K = finAdd d 0 := by ext; dsimp [finAdd]; rw [Nat.add_mod_right]
          rw [this] at heq; exact hadd_ne d (a := K - a) (b := 0) (by omega) (by omega) (by omega) heq
        · exact hadd_ne d (a := K - a) (b := K - b) (by omega) (by omega) (by omega) heq
    have hsub_add1 : ∀ (a : ℕ), 1 ≤ a → a < K → finAdd (finSub d a) 1 = finSub d (a - 1) := by
      intro a ha1 haK; ext; dsimp [finAdd, finSub]
      rw [Nat.mod_eq_of_lt haK, Nat.mod_eq_of_lt (by omega : a - 1 < K), Nat.mod_add_mod]
      by_cases ha : a = 1
      · subst ha; simp; have : d.1 + (K - 1) + 1 = d.1 + K := by omega
        rw [this, Nat.add_mod_right]
      · congr 1; omega
    have hvA : v ∈ Finset.univ.erase d := Finset.mem_erase.mpr ⟨by
      have h := hsub_ne (a := 2) (b := 0) (by omega) (by omega) (by omega)
      have h0 : finSub d 0 = d := by ext; dsimp [finSub]; simp [Nat.mod_eq_of_lt d.2]
      rwa [h0] at h, Finset.mem_univ _⟩
    have hP0A : P0 ⊆ Finset.univ.erase d := Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨by
      have h := hsub_ne (a := 1) (b := 0) (by omega) (by omega) (by omega)
      have h0 : finSub d 0 = d := by ext; dsimp [finSub]; simp [Nat.mod_eq_of_lt d.2]
      rwa [h0] at h, Finset.mem_univ _⟩)
    have hP1A : P1 ⊆ Finset.univ.erase d := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨by
        have h := hsub_ne (a := t.1 + 3) (b := 0) (by omega) (by omega) (by omega)
        have h0 : finSub d 0 = d := by ext; dsimp [finSub]; simp [Nat.mod_eq_of_lt d.2]
        rwa [h0] at h, Finset.mem_univ _⟩
    have hP1ne : P1.Nonempty := ⟨p ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have hv0 : v ∉ P0 := by rw [Finset.mem_singleton]; exact hsub_ne (by omega) (by omega) (by omega)
    have hv1 : v ∉ P1 := by
      intro h; rcases Finset.mem_image.mp h with ⟨t, _, ht⟩
      exact hsub_ne (a := t.1 + 3) (b := 2) (by omega) (by omega) (by omega) ht
    have h01 : Disjoint P0 P1 := by
      rw [Finset.disjoint_singleton_left]; intro h; rcases Finset.mem_image.mp h with ⟨t, _, ht⟩
      exact hsub_ne (a := t.1 + 3) (b := 1) (by omega) (by omega) (by omega) ht
    have hcov : ∀ u ∈ Finset.univ.erase d, u = v ∨ u ∈ P0 ∨ u ∈ P1 := by
      intro u hu
      have hud : u ≠ d := (Finset.mem_erase.mp hu).1
      let r := (d.1 + K - u.1) % K
      have hr_lt : r < K := Nat.mod_lt _ (by omega)
      have hu_eq : u = finSub d r := by
        ext; dsimp [finSub, r]
        rw [Nat.mod_eq_of_lt hr_lt]
        by_cases hdu : u.1 ≤ d.1
        · have hr : r = d.1 - u.1 := by
            dsimp [r]; have : d.1 + K - u.1 = (d.1 - u.1) + K := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hr]; have : d.1 + (K - (d.1 - u.1)) = u.1 + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
        · have hr : r = d.1 + K - u.1 := Nat.mod_eq_of_lt (by omega)
          rw [hr]; have : d.1 + (K - (d.1 + K - u.1)) = u.1 := by omega
          rw [this, Nat.mod_eq_of_lt u.2]
      have hr_pos : 0 < r := by
        by_contra h0; push_neg at h0
        have hr0 : r = 0 := by omega
        have h0' : finSub d 0 = d := by ext; dsimp [finSub]; simp [Nat.mod_eq_of_lt d.2]
        exact hud (hu_eq.trans (by rw [hr0, h0']))
      by_cases h1 : r = 1
      · exact Or.inr (Or.inl (Finset.mem_singleton.mpr (hu_eq.trans (by rw [h1]))))
      · by_cases h2 : r = 2
        · exact Or.inl (hu_eq.trans (by rw [h2]))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨⟨r - 3, by omega⟩, Finset.mem_univ _,
            by dsimp [p]; rw [show r - 3 + 3 = r by omega]; exact hu_eq.symm⟩))
    have he01 : e0 ≠ e1 := fun h =>
      hsub_ne (a := 2) (b := 3) (by omega) (by omega) (by omega) (cycleEdge_inj K hK (congrArg Subtype.val h))
    have hve0 : v ∈ e0.1 := Finset.mem_insert_self _ _
    have hve1 : v ∈ e1.1 := by
      change finSub d 2 ∈ cycleEdge K hK (finSub d 3)
      rw [cycleEdge, Finset.mem_insert, Finset.mem_singleton]; right; exact (hsub_add1 3 (by omega) (by omega)).symm
    have he0P0 : ¬Disjoint e0.1 P0 :=
      Finset.not_disjoint_iff.mpr ⟨finSub d 1, by
        change finSub d 1 ∈ cycleEdge K hK (finSub d 2)
        rw [cycleEdge, Finset.mem_insert, Finset.mem_singleton]; right; exact (hsub_add1 2 (by omega) (by omega)).symm,
        Finset.mem_singleton_self _⟩
    have he1P1 : ¬Disjoint e1.1 P1 :=
      Finset.not_disjoint_iff.mpr ⟨finSub d 3, Finset.mem_insert_self _ _,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have hbnd0 : ∀ e : ↥H.edges, ¬Disjoint e.1 P0 → ¬Disjoint e.1 ((Finset.univ.erase d) \ P0) → e = e0 := by
      intro e h1 h2
      rcases Finset.not_disjoint_iff.mp h1 with ⟨x, hxe, hx0⟩
      rw [Finset.mem_singleton] at hx0; subst hx0
      rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, hi⟩
      have hxi : finSub d 1 ∈ cycleEdge K hK i := by rw [← hi] at hxe; exact hxe
      rcases (cycleEdge_mem_iff K hK (finSub d 1) i).mp hxi with rfl | hsub
      · exfalso
        rw [← hi] at h2
        rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hyA⟩
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton] at hyA
        rcases Finset.mem_insert.mp hye with rfl | hy1
        · exact hyA.2 rfl
        · rw [Finset.mem_singleton] at hy1
          change y = finAdd (finSub d 1) 1 at hy1
          rw [hsub_add1 1 (by omega) (by omega)] at hy1
          have h0' : finSub d 0 = d := by ext; dsimp [finSub]; simp [Nat.mod_eq_of_lt d.2]
          rw [h0'] at hy1; exact hyA.1.1 hy1
      · have hi2 : i = finSub d 2 := by rw [hsub, hfinSub_add d 1 1 (by omega) (by omega) (by omega)]
        rw [← hi, hi2]
    have hno01 : ∀ e : ↥H.edges, ¬(¬Disjoint e.1 P0 ∧ ¬Disjoint e.1 P1) := by
      intro e ⟨h1, h2⟩
      have he_eq : e = e0 := hbnd0 e h1 (by
        rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hy1⟩
        exact Finset.not_disjoint_iff.mpr ⟨y, hye, Finset.mem_sdiff.mpr ⟨hP1A hy1, Finset.disjoint_right.mp h01 hy1⟩⟩)
      subst he_eq
      rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hy1⟩
      rcases Finset.mem_image.mp hy1 with ⟨t, _, rfl⟩
      rcases Finset.mem_insert.mp hye with heq | heq
      · exact hsub_ne (a := t.1 + 3) (b := 2) (by omega) (by omega) (by omega) heq
      · rw [Finset.mem_singleton] at heq
        change p t = finAdd (finSub d 2) 1 at heq
        rw [hsub_add1 2 (by omega) (by omega)] at heq
        exact hsub_ne (a := t.1 + 3) (b := 1) (by omega) (by omega) (by omega) heq
    have hbnd1 : ∀ e : ↥H.edges, ¬Disjoint e.1 P1 → ¬Disjoint e.1 ((Finset.univ.erase d) \ P1) → e = e1 := by
      intro e h1 h2
      rcases Finset.not_disjoint_iff.mp h2 with ⟨y, hye, hyA⟩
      rw [Finset.mem_sdiff] at hyA
      rcases hcov y hyA.1 with rfl | hy0 | hy1
      · rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, hi⟩
        have hvi : finSub d 2 ∈ cycleEdge K hK i := by rw [← hi] at hye; exact hye
        rcases (cycleEdge_mem_iff K hK (finSub d 2) i).mp hvi with rfl | hsub
        · exfalso; exact hno01 e ⟨hi ▸ he0P0, h1⟩
        · have hi3 : i = finSub d 3 := by rw [hsub, hfinSub_add d 2 1 (by omega) (by omega) (by omega)]
          rw [← hi, hi3]
      · exact False.elim (hno01 e ⟨Finset.not_disjoint_iff.mpr ⟨y, hye, hy0⟩, h1⟩)
      · exact False.elim (hyA.2 hy1)
    have hsep := cycle_sep_decomp K hK sch hvalid d v P0 P1 hvA hP0A hP1A (Finset.singleton_nonempty _) hP1ne
      hv0 hv1 h01 hcov e0 e1 he01 hve0 hve1 he0P0 he1P1 hbnd0 hbnd1 hno01
    have hP0_eq : H2Cond sch.dist (sch.XSet P0) (fun ω => (sch.WSet P0 ω, sch.Z e0 ω)) = aMinus (finSub d 1) := by
      have hL := H2Cond_left_eq_of_bij sch.dist (sch.XSet P0) (sch.X (finSub d 1)) (fun ω => (sch.WSet P0 ω, sch.Z e0 ω))
        (fun f => f ⟨finSub d 1, Finset.mem_singleton_self _⟩)
        (fun x u => cast (congrArg sch.XType (Finset.mem_singleton.mp u.2).symm) x) rfl
        (by funext ω u; rcases u with ⟨u, hu⟩; have := Finset.mem_singleton.mp hu; subst this; rfl)
      rw [hL]
      have he0_eq : e0 = cycleEdgeSub K hK (finSub (finSub d 1) 1) := by
        dsimp [e0]; rw [hfinSub_add d 1 1 (by omega) (by omega) (by omega)]
      rw [he0_eq]
      exact H2Cond_eq_of_bij sch.dist (sch.X (finSub d 1)) _ (fun ω => (sch.W (finSub d 1) ω, sch.Z (cycleEdgeSub K hK (finSub (finSub d 1) 1)) ω))
        (fun q => (q.1 ⟨finSub d 1, Finset.mem_singleton_self _⟩, q.2))
        (fun q => (fun _ => q.1, q.2)) rfl
        (by funext ω; refine Prod.ext (funext fun u => ?_) rfl; rcases u with ⟨u, hu⟩; have := Finset.mem_singleton.mp hu; subst this; rfl)
    have hP1_ge := cycle_path_XSet_bound K hK sch (K - 3) p ep
      (fun a b hab => by
        by_contra hne; have : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
        exact hsub_ne (a := a.1 + 3) (b := b.1 + 3) (by omega) (by omega) (by omega) hab)
      (fun t he ht s hts hs => by
        have hadd_sub1 : ∀ x : Fin K, finAdd (finSub x 1) 1 = x := by
          intro x; ext; dsimp [finAdd, finSub]
          rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
          have : x.1 + (K - 1) + 1 = x.1 + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
        rcases (cycleEdgeSub_bijective K hK).2 he with ⟨i, hi⟩
        have hti : p t ∈ cycleEdge K hK i := by rw [← hi] at ht; exact ht
        have hsi : p s ∈ cycleEdge K hK i := by rw [← hi] at hs; exact hs
        rcases (cycleEdge_mem_iff K hK (p t) i).mp hti with rfl | hsub
        · rcases (cycleEdge_mem_iff K hK (p s) (p t)).mp hsi with h1 | h1
          · exact False.elim (hsub_ne (a := t.1 + 3) (b := s.1 + 3) (by omega) (by omega) (by omega) h1)
          · have h2 : finSub d (t.1 + 2) = finSub d (s.1 + 3) := by
              calc finSub d (t.1 + 2) = finAdd (p t) 1 := (hsub_add1 (t.1 + 3) (by omega) (by omega)).symm
                _ = finAdd (finSub (p s) 1) 1 := by rw [h1]
                _ = finSub d (s.1 + 3) := hadd_sub1 (p s)
            exact False.elim (hsub_ne (a := t.1 + 2) (b := s.1 + 3) (by omega) (by omega) (by omega) h2)
        · rcases (cycleEdge_mem_iff K hK (p s) i).mp hsi with h1 | h1
          · have hst1 : s.1 = t.1 + 1 := by
              rw [hsub, hfinSub_add d (t.1 + 3) 1 (by omega) (by omega) (by omega)] at h1
              by_contra hne; exact hsub_ne (a := t.1 + 4) (b := s.1 + 3) (by omega) (by omega) (by omega) h1
            refine ⟨by omega, ?_⟩
            rw [← hi, hsub, hfinSub_add d (t.1 + 3) 1 (by omega) (by omega) (by omega)]
          · have h2 : p t = p s := by
              calc p t = finAdd (finSub (p t) 1) 1 := (hadd_sub1 (p t)).symm
                _ = finAdd (finSub (p s) 1) 1 := by rw [← hsub, h1]
                _ = p s := hadd_sub1 (p s)
            exact False.elim (hsub_ne (a := t.1 + 3) (b := s.1 + 3) (by omega) (by omega) (by omega) h2))
      (fun t s hts hmem => by
        rcases Finset.mem_insert.mp hmem with h1 | h1
        · exact hsub_ne (a := s.1 + 3) (b := t.1 + 3) (by omega) (by omega) (by omega) h1
        · rw [Finset.mem_singleton] at h1
          change p s = finAdd (finSub d (t.1 + 3)) 1 at h1
          rw [hsub_add1 (t.1 + 3) (by omega) (by omega)] at h1
          exact hsub_ne (a := s.1 + 3) (b := t.1 + 2) (by omega) (by omega) (by omega) h1)
      (by omega)
    have hep0 : ep ⟨0, by omega⟩ = e1 := rfl
    have hv_e0 : H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e0 ω)) = aPlus (finSub d 2) := rfl
    have hv_e1 : H2Cond sch.dist (sch.X v) (fun ω => (sch.W v ω, sch.Z e1 ω)) = aMinus (finSub d 2) := by
      have : e1 = cycleEdgeSub K hK (finSub (finSub d 2) 1) := by
        dsimp [e1]; rw [hfinSub_add d 2 1 (by omega) (by omega) (by omega)]
      rw [this]
    rw [hP0_eq, hv_e0, hv_e1] at hsep
    rw [hep0] at hP1_ge
    linarith
  -- Sum `hfwd` and `hbwd` over all `d : Fin K`!
  have hshift_add : ∀ (f : Fin K → ℝ) (c : ℕ), ∑ d : Fin K, f (finAdd d c) = ∑ k : Fin K, f k := by
    intro f c
    refine Fintype.sum_equiv
      { toFun := fun d => finAdd d c
        invFun := fun k => finSub k (c % K)
        left_inv := fun d => by
          ext; dsimp [finAdd, finSub]
          rw [Nat.mod_mod, Nat.mod_add_mod]
          have : d.1 + c + (K - c % K) = d.1 + (c / K + 1) * K := by
            have h1 := Nat.div_add_mod c K; have h2 : c % K < K := Nat.mod_lt _ (by omega)
            rw [Nat.add_mul, one_mul, mul_comm (c / K) K]; omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.2]
        right_inv := fun k => by
          ext; dsimp [finAdd, finSub]
          rw [Nat.mod_mod, Nat.mod_add_mod]
          have : k.1 + (K - c % K) + c = k.1 + (c / K + 1) * K := by
            have h1 := Nat.div_add_mod c K; have h2 : c % K < K := Nat.mod_lt _ (by omega)
            rw [Nat.add_mul, one_mul, mul_comm (c / K) K]; omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2] } _ _ (fun _ => rfl)
  have hshift_sub : ∀ (f : Fin K → ℝ) (c : ℕ), c < K → ∑ d : Fin K, f (finSub d c) = ∑ k : Fin K, f k := by
    intro f c hc
    have h := hshift_add f (K - c)
    convert h using 1
    refine Finset.sum_congr rfl fun d _ => ?_; rw [hfinSub_eq_add d c hc]
  have hsum_fwd : (K : ℝ) * ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≥
      5 * (K : ℝ) * (sch.L : ℝ) * log2 sch.q + ((K - 4 : ℕ) : ℝ) * ∑ k : Fin K, aMinus k := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) (fun d _ => hfwd d)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    rw [Finset.sum_comm] at hs
    simp only [hshift_add] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hK4 : ((K - 3 : ℕ) : ℝ) - 1 = ((K - 4 : ℕ) : ℝ) := by
      have : (K - 4 : ℕ) + 1 = K - 3 := by omega
      exact_mod_cast (by omega : ((K - 3 : ℕ) : ℤ) - 1 = ((K - 4 : ℕ) : ℤ))
    rw [← hK4]; linarith
  have hsum_bwd : (K : ℝ) * ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≥
      5 * (K : ℝ) * (sch.L : ℝ) * log2 sch.q + ((K - 4 : ℕ) : ℝ) * ∑ k : Fin K, aPlus k := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) (fun d _ => hbwd d)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    rw [Finset.sum_comm] at hs
    have hs1 : ∑ d : Fin K, aMinus (finSub d 1) = ∑ k : Fin K, aMinus k := hshift_sub aMinus 1 (by omega)
    have hs2 : ∑ d : Fin K, aPlus (finSub d 2) = ∑ k : Fin K, aPlus k := hshift_sub aPlus 2 (by omega)
    have hs3 : ∑ d : Fin K, aMinus (finSub d 2) = ∑ k : Fin K, aMinus k := hshift_sub aMinus 2 (by omega)
    have hs4 : ∑ t : Fin (K - 3), ∑ d : Fin K, aPlus (finSub d (t.1 + 3)) =
        ((K - 3 : ℕ) : ℝ) * ∑ k : Fin K, aPlus k := by
      calc ∑ t : Fin (K - 3), ∑ d : Fin K, aPlus (finSub d (t.1 + 3))
          = ∑ _t : Fin (K - 3), ∑ k : Fin K, aPlus k := Finset.sum_congr rfl fun t _ => hshift_sub aPlus (t.1 + 3) (by omega)
        _ = ((K - 3 : ℕ) : ℝ) * ∑ k : Fin K, aPlus k := by simp
    rw [hs1, hs2, hs3, hs4] at hs
    have hK4 : ((K - 3 : ℕ) : ℝ) - 1 = ((K - 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ((K - 3 : ℕ) : ℤ) - 1 = ((K - 4 : ℕ) : ℤ))
    rw [← hK4]; linarith
  -- Combine with `cycle_sum_a_ge_L` (`aMinus k + aPlus k ≥ L * log2 q` for every `k`):
  have ha_sum : ∑ k : Fin K, (aMinus k + aPlus k) ≥ (K : ℝ) * (sch.L : ℝ) * log2 sch.q := by
    have h1 : ∀ k : Fin K, aMinus k + aPlus k ≥ (sch.L : ℝ) * log2 sch.q := by
      intro k
      have hk := cycle_sum_a_ge_L K hK sch hvalid k
      unfold HqCond at hk
      rw [← add_div] at hk
      exact (le_div_iff₀ hqpos).mp hk
    calc ∑ k : Fin K, (aMinus k + aPlus k)
        ≥ ∑ _k : Fin K, (sch.L : ℝ) * log2 sch.q := Finset.sum_le_sum fun k _ => h1 k
      _ = (K : ℝ) * (sch.L : ℝ) * log2 sch.q := by simp [mul_assoc]
  rw [Finset.sum_add_distrib] at ha_sum
  have hZ_sum_H2 : ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≥
      (((K + 6 : ℕ) : ℝ) / 2) * (sch.L : ℝ) * log2 sch.q := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK4_cast : (10 : ℝ) + ((K - 4 : ℕ) : ℝ) = ((K + 6 : ℕ) : ℝ) := by
      have : 10 + (K - 4) = K + 6 := by omega
      exact_mod_cast this
    have hcomb : 2 * (K : ℝ) * ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≥
        ((K + 6 : ℕ) : ℝ) * (K : ℝ) * (sch.L : ℝ) * log2 sch.q := by
      have hK4_nn : (0 : ℝ) ≤ ((K - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left ha_sum hK4_nn
      rw [← hK4_cast]; linarith
    nlinarith
  -- Convert from `∑ H2(Z_e)` to `∑ Re e`:
  have hRe_sum : ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≤
      (∑ e : ↥H.edges, Re e) * ((sch.L : ℝ) * log2 sch.q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have hre := hach.2.2.2 e
    unfold Hq at hre
    have h1 := (div_le_iff₀ hLpos).mp hre
    have h2 := (div_le_iff₀ hqpos).mp h1
    linarith
  have hLq_pos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  nlinarith

/-- **Theorem 6, Part 3 (Cycles `C_K`, Eqs. (17)–(19) combined):**
    Every valid scheme on `C_K` (`K ≥ 4`, `U = K - 1`, `T = 0`) achieving `(R1, R2, Re)` satisfies
    (a) `R1 + 3 R2 ≥ 3` and `∀ e, Re e + R2 ≥ 2` (Eq. (17)),
    (b) `∑ e, Re e ≥ (3 K - 1) (1 - R2)` (Eq. (18)), and
    (c) `∑ e, Re e ≥ (K + 6) / 2` (Eq. (19)). -/
theorem thm_separator_cycle_corollaries (K : ℕ) (hK : 4 ≤ K)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.cycleGraph K hK).edges → ℝ}
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0)
    (hach : sch.AchievesRates R1 R2 Re) :
    (R1 + 3 * R2 ≥ 3 ∧ ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Re e + R2 ≥ 2) ∧
    (∑ e : ↥(Hypergraph.cycleGraph K hK).edges, Re e ≥ ((3 * K - 1 : ℕ) : ℝ) * (1 - R2)) ∧
    (∑ e : ↥(Hypergraph.cycleGraph K hK).edges, Re e ≥ ((K + 6 : ℕ) : ℝ) / 2) :=
  ⟨thm_separator_cycle_eq17 K hK sch hach.1 hach,
   thm_separator_cycle_eq18 K hK sch hach.1 hach,
   thm_separator_cycle_eq19 K hK sch hach⟩

end CycleFloor

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
