import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CycleConverses

/-!
# Theorem 6 Part 3 (Cycles, Eqs. (18)–(19)): Total Key-Rate Bounds on `C_K` (`K ≥ 4`)

This module completes Theorem 6 Part 3 on `Hypergraph.cycleGraph K hK` (`K ≥ 4`, `U = K - 1`, `T = 0`):
- `thm_separator_cycle_eq18`: `∑ e, Re e ≥ (3 K - 1) (1 - R_2)` (Eq. (18))
- `thm_separator_cycle_eq19`: `∑ e, Re e ≥ (K + 6) / 2` (Eq. (19))
- `thm_separator_cycle_corollaries`: combined statement of Eqs. (17)–(19).
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

section CycleConversesPart2

/-- For any valid scheme at `T = 0`, `∑ e, H_2(Z_e) ≥ H_2(X_{[K]})`. -/
lemma sum_H2_Z_ge_H2_XAll {K U : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U 0) (hvalid : sch.IsValid) (hU : 1 ≤ U) (hUK : U < K) :
    H2 sch.dist sch.XAll ≤ ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) := by
  classical
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  -- `H2(XAll) = H2Cond XAll WAll` by Round-1 privacy (Lemma 1 Part 1 at `C = ∅`)!
  have hpriv := (sch.lem_prelim_round1_privacy hvalid (by omega) hUK ∅ (by simp)).1
  unfold IqCond at hpriv
  have hI0 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) = 0 :=
    (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
  rw [I2Cond_comm, I2Cond_eq_sub] at hI0
  have hD0 : H2Cond sch.dist sch.XAll (sch.D ∅) = H2 sch.dist sch.XAll := by
    have h := H2Cond_eq_of_bij sch.dist sch.XAll (sch.D ∅) (fun _ => ())
      (fun _ => ()) (fun _ => (fun k => False.elim (Finset.notMem_empty k.1 k.2),
        fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _)))) rfl
      (by funext ω; refine Prod.ext (funext fun k => False.elim (Finset.notMem_empty k.1 k.2))
            (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))))
    rw [h]; unfold H2Cond
    have h0 : H2 sch.dist (fun _ => ()) = 0 := by
      have ha := H2_nonneg sch.dist (fun _ => ())
      have hb := H2_le_log2_card sch.dist (fun _ => ())
      simp [log2] at hb; linarith
    have hp : H2 sch.dist (fun ω => (sch.XAll ω, ())) = H2 sch.dist sch.XAll :=
      le_antisymm (H2_comp_le sch.dist sch.XAll (fun x => (x, ())))
        (H2_comp_le sch.dist (fun ω => (sch.XAll ω, ())) Prod.fst)
    linarith
  have hXW : H2Cond sch.dist sch.XAll (fun ω => (sch.WSet (Hypergraph.honestUsers ∅) ω, sch.D ∅ ω)) ≤
      H2Cond sch.dist sch.XAll (sch.WSet Finset.univ) := by
    have h := H2Cond_comp_right_le sch.dist sch.XAll
      (fun ω => (sch.WSet (Hypergraph.honestUsers ∅) ω, sch.D ∅ ω))
      (fun p (k : ↥(Finset.univ : Finset (Fin K))) => p.1 ⟨k.1, by simp [Hypergraph.honestUsers]⟩)
    exact h
  -- `XAll` is deterministic given `(WSet univ, ZAll)`, so `H2Cond XAll (WSet univ) ≤ H2(ZAll) ≤ ∑ e, H2(Z e)`!
  let ZAll (ω : sch.Omega) : ∀ e : ↥H.edges, sch.KeyType e := fun e => sch.Z e ω
  have hXW_le_Z : H2Cond sch.dist sch.XAll (sch.WSet Finset.univ) ≤ H2 sch.dist ZAll := by
    have hc := H2Cond_pair_left sch.dist sch.XAll ZAll (sch.WSet Finset.univ)
    have hdet : H2Cond sch.dist sch.XAll (fun ω => (ZAll ω, sch.WSet Finset.univ ω)) = 0 := by
      let encAll : ((∀ e : ↥H.edges, sch.KeyType e) × (∀ _ : ↥(Finset.univ : Finset (Fin K)), Fin sch.L → sch.F)) →
          (∀ k : Fin K, sch.XType k) :=
        fun p k => sch.enc1 k (p.2 ⟨k, Finset.mem_univ _⟩) (fun e => p.1 e.1)
      have henc : encAll ∘ (fun ω => (ZAll ω, sch.WSet Finset.univ ω)) = sch.XAll := rfl
      have hge := H2Cond_nonneg sch.dist sch.XAll (fun ω => (ZAll ω, sch.WSet Finset.univ ω))
      have hle := H2Cond_comp_right_le sch.dist sch.XAll (fun ω => (ZAll ω, sch.WSet Finset.univ ω)) encAll
      rw [henc] at hle
      have hself : H2Cond sch.dist sch.XAll sch.XAll = 0 := by
        unfold H2Cond
        have h1 : H2 sch.dist (fun ω => (sch.XAll ω, sch.XAll ω)) = H2 sch.dist sch.XAll :=
          le_antisymm (H2_comp_le sch.dist sch.XAll (fun x => (x, x)))
            (H2_comp_le sch.dist (fun ω => (sch.XAll ω, sch.XAll ω)) Prod.fst)
        linarith
      linarith
    have hle1 : H2Cond sch.dist sch.XAll (sch.WSet Finset.univ) ≤
        H2Cond sch.dist (fun ω => (sch.XAll ω, ZAll ω)) (sch.WSet Finset.univ) :=
      H2Cond_comp_left_le sch.dist (fun ω => (sch.XAll ω, ZAll ω)) Prod.fst (sch.WSet Finset.univ)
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
  linarith

set_option maxHeartbeats 1200000 in
/-- **Theorem 6, Part 3 (Eq. (18)): `∑ e, Re e ≥ (3 K - 1) (1 - R_2)` on `C_K` (`K ≥ 4`).** -/
theorem thm_separator_cycle_eq18 (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.cycleGraph K hK).edges → ℝ}
    (hach : sch.AchievesRates R1 R2 Re) :
    ∑ e : ↥(Hypergraph.cycleGraph K hK).edges, Re e ≥ ((3 * K - 1 : ℕ) : ℝ) * (1 - R2) := by
  classical
  haveI : NeZero K := ⟨by omega⟩
  let H := Hypergraph.cycleGraph K hK
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let v0 : Fin K := ⟨0, by omega⟩
  let v1 : Fin K := ⟨1, by omega⟩
  let v2 : Fin K := ⟨2, by omega⟩
  let S : Finset (Fin K) := {v0, v2}
  let Rest : Finset (Fin K) := Finset.univ \ S
  -- Step 1: 2-separator `S = {0, 2}`, `S' = {0}` on `A = univ` gives `H_q(X_{0,2} | X_{Rest}) ≥ (5 - 5 R_2) L`!
  have h2sep : HqCond sch.q sch.dist (sch.XSet S) (sch.XSet Rest) ≥ (5 - 5 * R2) * (sch.L : ℝ) := by
    let P : Fin 2 → Finset (Fin K) := fun r => if r.1 = 0 then {v1} else Rest.erase v1
    have hPne : ∀ r : Fin 2, (P r).Nonempty := by
      intro r; fin_cases r
      · exact Finset.singleton_nonempty _
      · dsimp only [P]; simp only [one_ne_zero, ↓reduceIte]
        refine ⟨⟨3, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v1] at this; omega,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega,
                   by intro h; have := congrArg Fin.val h; dsimp [v2] at this; omega⟩⟩⟩⟩
    have hPdisj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂) := by
      intro r₁ r₂ hne; fin_cases r₁ <;> fin_cases r₂
      · exact False.elim (hne rfl)
      · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
      · exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)
      · exact False.elim (hne rfl)
    have hv1_Rest : v1 ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega,
             by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega⟩⟩
    have hPunion : Finset.univ.biUnion P = (Finset.univ \ ∅) \ S := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.sdiff_empty]
      constructor
      · rintro ⟨r, hr⟩; fin_cases r
        · dsimp only [P] at hr; simp only [↓reduceIte, Finset.mem_singleton] at hr; subst hr; exact hv1_Rest
        · dsimp only [P] at hr; simp only [one_ne_zero, ↓reduceIte] at hr; exact (Finset.mem_erase.mp hr).2
      · intro hxR
        by_cases hx1 : x = v1
        · exact ⟨0, Finset.mem_singleton.mpr hx1⟩
        · exact ⟨1, Finset.mem_erase.mpr ⟨hx1, hxR⟩⟩
    have hnoCross : ∀ e ∈ H.edges, Disjoint e ∅ →
        ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → ¬Disjoint e (P r₁) → Disjoint e (P r₂) := by
      intro e he _ r₁ r₂ hne hnd
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have hnot : ∀ x ∈ cycleEdge K hK i, ∀ y ∈ cycleEdge K hK i, ¬(x ∈ P 0 ∧ y ∈ P 1) := by
        intro x hx y hy ⟨hx0, hy1⟩
        dsimp only [P] at hx0 hy1; simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hx0 hy1
        subst hx0
        rcases (cycleEdge_mem_iff K hK v1 i).mp hx with rfl | hi
        · rcases Finset.mem_insert.mp hy with rfl | h2
          · exact (Finset.mem_erase.mp hy1).1 rfl
          · rw [Finset.mem_singleton] at h2
            have hyv2 : y = v2 := by rw [h2]; ext; dsimp [v1, v2]; rw [Nat.mod_eq_of_lt (by omega)]
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy1).2).2 (by rw [hyv2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · have hi0 : i = v0 := by
            rw [hi]; ext; dsimp [finSub, v0, v1]
            rw [Nat.mod_eq_of_lt (by omega : 1 < K)]
            have : 1 + (K - 1) = K := by omega
            rw [this, Nat.mod_self]
          subst hi0
          rcases Finset.mem_insert.mp hy with rfl | h2
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy1).2).2 (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton] at h2
            have hyv1 : y = v1 := by rw [h2]; ext; dsimp [v0, v1]; rw [Nat.mod_eq_of_lt (by omega)]
            exact (Finset.mem_erase.mp hy1).1 hyv1
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, hxe, hxr1⟩
      rw [Finset.disjoint_left]; intro y hye hyr2
      fin_cases r₁ <;> fin_cases r₂
      · exact hne rfl
      · exact hnot x hxe y hye ⟨hxr1, hyr2⟩
      · exact hnot y hye x hxe ⟨hyr2, hxr1⟩
      · exact hne rfl
    have hE0_empty : (Finset.univ.filter fun e : ↥H.edges =>
        Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S ∧ ∀ r : Fin 2, Disjoint e.1 (P r)) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro _ hnd hall
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, hxe, hxS⟩
      rcases Finset.mem_image.mp e.2 with ⟨i, _, heq⟩
      have hxi : x ∈ cycleEdge K hK i := heq ▸ hxe
      rcases Finset.mem_insert.mp hxS with rfl | hx2
      · rcases (cycleEdge_mem_iff K hK v0 i).mp hxi with rfl | rfl
        · have h0 := hall 0; rw [← heq] at h0
          exact Finset.disjoint_left.mp h0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (by dsimp only [P]; simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton]; ext; dsimp [v0, v1]; rw [Nat.mod_eq_of_lt (by omega)])
        · have h1 := hall 1; rw [← heq] at h1
          exact Finset.disjoint_left.mp h1 (Finset.mem_insert_self _ _)
            (by
              dsimp only [P]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
              have hvK : finSub v0 1 = ⟨K - 1, by omega⟩ := by
                ext; dsimp [finSub, v0]; rw [Nat.mod_eq_of_lt (by omega : 1 < K), zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hvK]
              exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v1] at this; omega,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega,
                         by intro h; have := congrArg Fin.val h; dsimp [v2] at this; omega⟩⟩⟩)
      · rw [Finset.mem_singleton] at hx2; subst hx2
        rcases (cycleEdge_mem_iff K hK v2 i).mp hxi with rfl | rfl
        · have h1 := hall 1; rw [← heq] at h1
          exact Finset.disjoint_left.mp h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (by
              dsimp only [P]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
              have hv3 : (⟨(v2.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = ⟨3, by omega⟩ := by
                ext; dsimp [v2]; rw [Nat.mod_eq_of_lt (by omega)]
              rw [hv3]
              exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [v1] at this; omega,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega,
                         by intro h; have := congrArg Fin.val h; dsimp [v2] at this; omega⟩⟩⟩)
        · have h0 := hall 0; rw [← heq] at h0
          exact Finset.disjoint_left.mp h0 (Finset.mem_insert_self _ _)
            (by
              dsimp only [P]; simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton]
              ext; dsimp [finSub, v1, v2]; rw [Nat.mod_eq_of_lt (by omega : 1 < K)]
              have : 2 + (K - 1) = 1 + K := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hU2 : K - 1 ≤ (Finset.univ \ (S \ {v0})).card := by
      have heq : S \ {v0} = {v2} := by
        ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact False.elim (h rfl)
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega⟩
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    have hUniv : K - 1 ≤ (Finset.univ : Finset (Fin K)).card := by rw [Finset.card_univ, Fintype.card_fin]; omega
    have hsm := thm_separator_sm_comm (K := K) (U := K - 1) (T := 0) (H := H)
      (by omega) (by omega) sch hvalid Finset.univ ∅ S {v0} hUniv (by simp)
      (by rw [Finset.sdiff_empty]; exact Finset.subset_univ _) ⟨v0, Finset.mem_insert_self _ _⟩
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hU2 (by omega) P hPne hPdisj hPunion hnoCross
      (fun _ => ∅) (fun _ _ _ => Finset.disjoint_empty_left _)
      (by rw [hE0_empty]; ext e; simp)
    dsimp only at hsm
    have hScard : S.card = 2 := Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega)
    rw [hScard] at hsm
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.cast_one, one_mul, Nat.cast_ofNat] at hsm
    -- Bound `HqCond (XSet S, YSet univ {v0}) B ≤ HqCond (XSet S) (XSet Rest) + R2 * L`!
    have hU'_le : HqCond sch.q sch.dist
        (fun ω => (sch.XSet S ω, sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) ω))
        (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω))) ≤
        HqCond sch.q sch.dist (sch.XSet S) (sch.XSet Rest) + R2 * (sch.L : ℝ) := by
      have hYrate : Hq sch.q sch.dist (sch.Y Finset.univ hUniv v0 (Finset.mem_univ _)) ≤ R2 * (sch.L : ℝ) :=
        (div_le_iff₀ hLpos).mp (hach.2.2.1 _ _ _ _)
      unfold HqCond; unfold Hq at hYrate
      have h1 : H2Cond sch.dist
          (fun ω => (sch.XSet S ω, sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) ω))
          (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω))) ≤
          H2Cond sch.dist (sch.XSet S) (sch.XSet Rest) + H2 sch.dist (sch.Y Finset.univ hUniv v0 (Finset.mem_univ _)) := by
        have hc := H2Cond_pair_left sch.dist (sch.XSet S)
          (sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _))
          (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω)))
        have hY1 := H2Cond_le sch.dist (sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _))
          (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω)))
        have hY2 : H2 sch.dist (sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _)) ≤
            H2 sch.dist (sch.Y Finset.univ hUniv v0 (Finset.mem_univ _)) := by
          have h := H2_comp_le sch.dist (sch.Y Finset.univ hUniv v0 (Finset.mem_univ _))
            (fun y (x : ↥({v0} : Finset (Fin K))) => (Finset.mem_singleton.mp x.2).symm ▸ y)
          have hcomp : ((fun y (x : ↥({v0} : Finset (Fin K))) => (Finset.mem_singleton.mp x.2).symm ▸ y) ∘
              sch.Y Finset.univ hUniv v0 (Finset.mem_univ _)) =
              sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) := by
            funext ω x; rcases x with ⟨x, hx⟩; have hxv := Finset.mem_singleton.mp hx; subst hxv; rfl
          rw [hcomp] at h; exact h
        have hmemP : ∀ u : ↥Rest, ∃ r : Fin 2, u.1 ∈ P r := fun u => by
          have hu1 : u.1 ∈ (Finset.univ \ ∅) \ S := by rw [Finset.sdiff_empty]; exact u.2
          rw [← hPunion] at hu1; rcases Finset.mem_biUnion.mp hu1 with ⟨r, _, hr⟩; exact ⟨r, hr⟩
        have hX1 : H2Cond sch.dist (sch.XSet S)
            (fun ω => (sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) ω,
              (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω)))) ≤
            H2Cond sch.dist (sch.XSet S) (sch.XSet Rest) := by
          let projX : ((∀ u : ↥({v0} : Finset (Fin K)), sch.YType Finset.univ hUniv u.1) ×
              (((∀ _ : ↥(∅ : Finset (Fin K)), Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges ∅}, sch.KeyType e.1)) ×
               (∀ r : Fin 2, (∀ u : ↥(P r), sch.XType u.1) × (∀ u : ↥(P r), sch.YType Finset.univ hUniv u.1)))) →
              (∀ u : ↥Rest, sch.XType u.1) :=
            fun p u => (p.2.2 (Classical.choose (hmemP u))).1 ⟨u.1, Classical.choose_spec (hmemP u)⟩
          have hcX : projX ∘ (fun ω => (sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) ω,
              (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω)))) =
              sch.XSet Rest := by funext ω u; rfl
          rw [← hcX]
          exact H2Cond_comp_right_le sch.dist (sch.XSet S)
            (fun ω => (sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) ω,
              (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω)))) projX
        linarith
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
      rw [add_div] at hdiv; linarith
    -- Bound each of the two `r ∈ Fin 2` terms by `2 * R2 * L` via `cycle_keep_edge` on `v0` and `v2`!
    have hkeep_v0 := cycle_keep_edge K hK sch hvalid hach v0
    have hkeep_v2 := cycle_keep_edge K hK sch hvalid hach v2
    have hW_pair : ∀ (e0 e2 : ↥H.edges) (F : Finset ↥H.edges), e0 ∈ F → e2 ∈ F →
        HqCond sch.q sch.dist (sch.WSet S)
          (fun ω => ((sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω)),
            (sch.XSet S ω, sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) ω),
            restrictTuple (fun e ω => sch.Z e ω) F ω)) ≤
        HqCond sch.q sch.dist (sch.W v0) (fun ω => (sch.X v0 ω, sch.Z e0 ω)) +
          HqCond sch.q sch.dist (sch.W v2) (fun ω => (sch.X v2 ω, sch.Z e2 ω)) := by
      intro e0 e2 F he0 he2
      unfold HqCond; rw [← add_div]; apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
      let cond (ω : sch.Omega) := ((sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet Finset.univ (P r) hUniv (Finset.subset_univ _) ω)),
        (sch.XSet S ω, sch.YSet Finset.univ {v0} hUniv (Finset.subset_univ _) ω),
        restrictTuple (fun e ω => sch.Z e ω) F ω)
      have hbij : H2Cond sch.dist (sch.WSet S) cond = H2Cond sch.dist (fun ω => (sch.W v0 ω, sch.W v2 ω)) cond :=
        H2Cond_left_eq_of_bij sch.dist (sch.WSet S) (fun ω => (sch.W v0 ω, sch.W v2 ω)) cond
          (fun f => (f ⟨v0, Finset.mem_insert_self _ _⟩, f ⟨v2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
          (fun p u => if h : u.1 = v0 then p.1 else p.2) rfl
          (by
            funext ω u; rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, SecAggScheme.WSet]
            rcases Finset.mem_insert.mp hu with rfl | h2
            · simp
            · rw [Finset.mem_singleton] at h2; subst h2
              have hne : v2 ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
              simp [hne])
      rw [hbij]
      have hc := H2Cond_pair_left sch.dist (sch.W v0) (sch.W v2) cond
      have h1 : H2Cond sch.dist (sch.W v0) (fun ω => (sch.W v2 ω, cond ω)) ≤ H2Cond sch.dist (sch.W v0) cond :=
        H2Cond_comp_right_le sch.dist (sch.W v0) (fun ω => (sch.W v2 ω, cond ω)) Prod.snd
      have h2 : H2Cond sch.dist (sch.W v0) cond ≤ H2Cond sch.dist (sch.W v0) (fun ω => (sch.X v0 ω, sch.Z e0 ω)) :=
        H2Cond_comp_right_le sch.dist (sch.W v0) cond (fun p => (p.2.1.1 ⟨v0, Finset.mem_insert_self _ _⟩, p.2.2 ⟨e0, he0⟩))
      have h3 : H2Cond sch.dist (sch.W v2) cond ≤ H2Cond sch.dist (sch.W v2) (fun ω => (sch.X v2 ω, sch.Z e2 ω)) :=
        H2Cond_comp_right_le sch.dist (sch.W v2) cond (fun p => (p.2.1.1 ⟨v2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, p.2.2 ⟨e2, he2⟩))
      linarith
    -- Check edge memberships for `r = 0` (`e_{K-1}` and `e_2`) and `r = 1` (`e_0` and `e_1`)!
    have hmem_0a : cycleEdgeSub K hK (finSub v0 1) ∈
        (Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P 0)) ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _,
        Finset.not_disjoint_iff.mpr ⟨v0, (cycleEdge_mem_iff K hK v0 (finSub v0 1)).mpr (Or.inr rfl), Finset.mem_insert_self _ _⟩⟩, ?_⟩
      rw [Finset.union_empty, Finset.mem_filter]; intro ⟨_, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, hxe, hx0⟩
      dsimp only [P] at hx0; simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton] at hx0; subst hx0
      rcases (cycleEdge_mem_iff K hK v1 (finSub v0 1)).mp hxe with h1 | h2
      · have := congrArg Fin.val h1; dsimp [finSub, v0, v1] at this
        rw [Nat.mod_eq_of_lt (by omega : 1 < K), zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
      · have := congrArg Fin.val h2; dsimp [finSub, v0, v1] at this
        rw [Nat.mod_eq_of_lt (by omega : 1 < K), zero_add, Nat.mod_eq_of_lt (by omega)] at this
        have hK1 : 1 + (K - 1) = K := by omega
        rw [hK1, Nat.mod_self] at this; omega
    have hmem_0b : cycleEdgeSub K hK v2 ∈
        (Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P 0)) ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _,
        Finset.not_disjoint_iff.mpr ⟨v2, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩, ?_⟩
      rw [Finset.union_empty, Finset.mem_filter]; intro ⟨_, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, hxe, hx0⟩
      dsimp only [P] at hx0; simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton] at hx0; subst hx0
      rcases Finset.mem_insert.mp hxe with h1 | h2
      · have := congrArg Fin.val h1; dsimp [v1, v2] at this; omega
      · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val h2; dsimp [v1, v2] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hmem_1a : cycleEdgeSub K hK v0 ∈
        (Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P 1)) ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _,
        Finset.not_disjoint_iff.mpr ⟨v0, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩, ?_⟩
      rw [Finset.union_empty, Finset.mem_filter]; intro ⟨_, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, hxe, hx1⟩
      dsimp only [P] at hx1; simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hx1
      rcases Finset.mem_insert.mp hxe with rfl | h2
      · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx1).2).2 (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton] at h2
        have hxv1 : x = v1 := by rw [h2]; ext; dsimp [v0, v1]; rw [Nat.mod_eq_of_lt (by omega)]
        exact (Finset.mem_erase.mp hx1).1 hxv1
    have hmem_1b : cycleEdgeSub K hK (finSub v2 1) ∈
        (Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S) \
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 S).filter (fun e => ¬Disjoint e.1 (P 1)) ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _,
        Finset.not_disjoint_iff.mpr ⟨v2, (cycleEdge_mem_iff K hK v2 (finSub v2 1)).mpr (Or.inr rfl), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩, ?_⟩
      rw [Finset.union_empty, Finset.mem_filter]; intro ⟨_, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, hxe, hx1⟩
      dsimp only [P] at hx1; simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hx1
      rcases Finset.mem_insert.mp hxe with rfl | h2
      · have hv1eq : finSub v2 1 = v1 := by
          ext; dsimp [finSub, v1, v2]; rw [Nat.mod_eq_of_lt (by omega : 1 < K)]
          have : 2 + (K - 1) = 1 + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (Finset.mem_erase.mp hx1).1 hv1eq
      · rw [Finset.mem_singleton] at h2
        have hv2eq : x = v2 := by
          rw [h2]; ext; dsimp [finSub, v2]; rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
          have : 2 + (K - 1) + 1 = 2 + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx1).2).2 (by rw [hv2eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [Fin.sum_univ_two] at hsm
    have ht0 := hW_pair (cycleEdgeSub K hK (finSub v0 1)) (cycleEdgeSub K hK v2) _ hmem_0a hmem_0b
    have ht1 := hW_pair (cycleEdgeSub K hK v0) (cycleEdgeSub K hK (finSub v2 1)) _ hmem_1a hmem_1b
    linarith
  -- Step 2: `H_q(X_{Rest}) ≥ (K - 2) * (3 - 3 * R2) * L`!
  -- Helper: from `cycle_single_cut_bound` + `cycle_keep_edge`, for any `k` and non-adjacent `d`,
  -- `HqCond (X k) (XSet ((univ.erase d).erase k)) ≥ (3 - 3 R2) L`!
  have hsingle : ∀ (k d : Fin K), d ≠ k → d ≠ ⟨(k.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ →
      d ≠ ⟨(k.1 + (K - 1)) % K, Nat.mod_lt _ (by omega)⟩ →
      HqCond sch.q sch.dist (sch.X k) (sch.XSet ((Finset.univ.erase d).erase k)) ≥ (3 - 3 * R2) * (sch.L : ℝ) := by
    intro k d hd0 hd1 hd_prev
    have hcut := cycle_single_cut_bound K hK sch hvalid k d hd0 hd1 hd_prev
    dsimp only at hcut
    have hkeep := cycle_keep_edge K hK sch hvalid hach k
    have hY : Hq sch.q sch.dist (sch.Y (Finset.univ.erase d)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
        k (Finset.mem_erase.mpr ⟨hd0.symm, Finset.mem_univ _⟩)) ≤ R2 * (sch.L : ℝ) :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 _ _ _ _)
    linarith
  -- Helper: if `prev ⊆ (univ.erase d).erase k`, then `H2Cond (X k) (XSet prev) ≥ (3 - 3 R2) * L * log2 q`!
  have hstep_X : ∀ (k d : Fin K) (prev : Finset (Fin K)),
      d ≠ k → d ≠ ⟨(k.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ →
      d ≠ ⟨(k.1 + (K - 1)) % K, Nat.mod_lt _ (by omega)⟩ →
      prev ⊆ (Finset.univ.erase d).erase k →
      H2Cond sch.dist (sch.X k) (sch.XSet prev) ≥ (3 - 3 * R2) * ((sch.L : ℝ) * log2 sch.q) := by
    intro k d prev hd0 hd1 hd_prev hsub
    have hs := hsingle k d hd0 hd1 hd_prev
    unfold HqCond at hs
    have h1 := (le_div_iff₀ hqpos).mp hs
    have h2 : H2Cond sch.dist (sch.X k) (sch.XSet ((Finset.univ.erase d).erase k)) ≤
        H2Cond sch.dist (sch.X k) (sch.XSet prev) := by
      let proj : (∀ u : ↥((Finset.univ.erase d).erase k), sch.XType u.1) → (∀ u : ↥prev, sch.XType u.1) :=
        fun p u => p ⟨u.1, hsub u.2⟩
      have hc : proj ∘ sch.XSet ((Finset.univ.erase d).erase k) = sch.XSet prev := rfl
      rw [← hc]
      exact H2Cond_comp_right_le sch.dist (sch.X k) (sch.XSet ((Finset.univ.erase d).erase k)) proj
    linarith
  -- Now prove `H2(XSet Rest) ≥ (K - 2) * (3 - 3 * R2) * (L * log2 q)`!
  have hRest : H2 sch.dist (sch.XSet Rest) ≥ ((K - 2 : ℕ) : ℝ) * ((3 - 3 * R2) * ((sch.L : ℝ) * log2 sch.q)) := by
    by_cases hK4 : K = 4
    · -- `K = 4`: `Rest = {1, 3}`, and `X_1 ⊥ X_3` (disjoint incident edges in `C_4`)!
      let v3 : Fin K := ⟨3, by omega⟩
      have hRest4 : Rest = {v1, v3} := by
        ext x; simp only [Rest, S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨h0, h2⟩
          have hx0 : x.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hx2 : x.1 ≠ 2 := fun h => h2 (Fin.ext h)
          have hxK : x.1 < 4 := by omega
          have : x.1 = 1 ∨ x.1 = 3 := by omega
          rcases this with h1 | h3
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h3)
        · rintro (rfl | rfl)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega,
                   by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v3] at this; omega,
                   by intro h; have := congrArg Fin.val h; dsimp [v2, v3] at this; omega⟩
      have hX13_eq : H2 sch.dist (sch.XSet Rest) = H2 sch.dist (fun ω => (sch.X v1 ω, sch.X v3 ω)) := by
        apply le_antisymm
        · let fromP : (sch.XType v1 × sch.XType v3) → (∀ u : ↥Rest, sch.XType u.1) :=
            fun p u => if h : u.1 = v1 then cast (congrArg sch.XType h.symm) p.1
              else cast (congrArg sch.XType (by
                have hu : u.1 ∈ ({v1, v3} : Finset (Fin K)) := by rw [← hRest4]; exact u.2
                exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp hu).resolve_left h)).symm)) p.2
          have hc : fromP ∘ (fun ω => (sch.X v1 ω, sch.X v3 ω)) = sch.XSet Rest := by
            funext ω u; rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, fromP, SecAggScheme.XSet]
            split_ifs with h
            · subst h; rfl
            · have hu' : u ∈ ({v1, v3} : Finset (Fin K)) := by rw [← hRest4]; exact hu
              have hu3 : u = v3 := Finset.mem_singleton.mp ((Finset.mem_insert.mp hu').resolve_left h)
              subst hu3; rfl
          rw [← hc]; exact H2_comp_le sch.dist (fun ω => (sch.X v1 ω, sch.X v3 ω)) fromP
        · let toP : (∀ u : ↥Rest, sch.XType u.1) → (sch.XType v1 × sch.XType v3) :=
            fun f => (f ⟨v1, by rw [hRest4]; exact Finset.mem_insert_self _ _⟩,
                      f ⟨v3, by rw [hRest4]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
          have hc : toP ∘ sch.XSet Rest = fun ω => (sch.X v1 ω, sch.X v3 ω) := rfl
          rw [← hc]; exact H2_comp_le sch.dist (sch.XSet Rest) toP
      -- `X v1 ⊥ X v3` because `v1 ≠ v3` and no edge of `C_4` contains both `v1` and `v3`!
      have hind13 : I2Cond sch.dist (sch.X v1) (sch.X v3) (fun _ => ()) = 0 := by
        let pIdx : Finset (PrimIdx H) := {Sum.inl v1} ∪ (Finset.univ.filter fun e : ↥H.edges => v1 ∈ e.1).image Sum.inr
        let qIdx : Finset (PrimIdx H) := {Sum.inl v3} ∪ (Finset.univ.filter fun e : ↥H.edges => v3 ∈ e.1).image Sum.inr
        have hsep : pIdx ∩ qIdx ⊆ ∅ := by
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
          · rw [Finset.mem_singleton] at h1 h2; rw [h1] at h2; injection h2 with h13
            have := congrArg Fin.val h13; dsimp [v1, v3] at this; omega
          · rw [Finset.mem_singleton] at h1; rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; rw [h1] at heq; exact nomatch heq
          · rw [Finset.mem_singleton] at h2; rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; rw [h2] at heq; exact nomatch heq
          · rcases Finset.mem_image.mp h1 with ⟨e1, he1, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨e2, he2, heq⟩; injection heq with hee; subst e2
            have hv1e := (Finset.mem_filter.mp he1).2
            have hv3e := (Finset.mem_filter.mp he2).2
            rcases (cycleEdgeSub_bijective K hK).2 e1 with ⟨i, rfl⟩
            rcases (cycleEdge_mem_iff K hK v1 i).mp hv1e with rfl | rfl <;>
              rcases (cycleEdge_mem_iff K hK v3 _).mp hv3e with hA | hB
            · have := congrArg Fin.val hA; dsimp [v1, v3] at this; omega
            · have := congrArg Fin.val hB; dsimp [finSub, v1, v3] at this; rw [hK4] at this; norm_num at this
            · have := congrArg Fin.val hA; dsimp [finSub, v1, v3] at this; rw [hK4] at this; norm_num at this
            · have := congrArg Fin.val hB; dsimp [finSub, v1, v3] at this; rw [hK4] at this; norm_num at this
        let fP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) → sch.XType v1 := fun p =>
          sch.enc1 v1 (p ⟨Sum.inl v1, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩)
            (fun e => p ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)⟩)
        let fQ : ((idx : ↥qIdx) → sch.PrimCoord idx.1) → sch.XType v3 := fun q =>
          sch.enc1 v3 (q ⟨Sum.inl v3, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩)
            (fun e => q ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)⟩)
        have hi := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx ∅ hsep fP fQ
        change I2Cond sch.dist (sch.X v1) (sch.X v3) (restrictTuple (fun idx ω => ω idx) ∅) = 0 at hi
        rw [I2Cond_eq_sub] at hi ⊢
        have he1 := H2Cond_eq_of_bij sch.dist (sch.X v1) (restrictTuple (fun idx ω => ω idx) ∅) (fun _ => ())
          (fun _ => ()) (fun _ x => False.elim (Finset.notMem_empty x.1 x.2)) rfl
          (by funext ω x; exact False.elim (Finset.notMem_empty x.1 x.2))
        have he2 := H2Cond_eq_of_bij sch.dist (sch.X v1)
          (fun ω => (sch.X v3 ω, restrictTuple (fun idx ω => ω idx) ∅ ω)) (fun ω => (sch.X v3 ω, ()))
          (fun p => (p.1, ())) (fun p => (p.1, fun x => False.elim (Finset.notMem_empty x.1 x.2))) rfl
          (by funext ω; exact Prod.ext rfl (funext fun x => False.elim (Finset.notMem_empty x.1 x.2)))
        linarith
      rw [I2Cond_eq_sub] at hind13
      have hH_const : ∀ (α : Type) [Fintype α] (X : sch.Omega → α), H2Cond sch.dist X (fun _ => ()) = H2 sch.dist X := by
        intro α _ X; unfold H2Cond
        have h0 : H2 sch.dist (fun _ => ()) = 0 := by
          have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
          simp [log2] at hb; linarith
        have hp : H2 sch.dist (fun ω => (X ω, ())) = H2 sch.dist X :=
          le_antisymm (H2_comp_le sch.dist X (fun x => (x, ()))) (H2_comp_le sch.dist (fun ω => (X ω, ())) Prod.fst)
        linarith
      have hpair_eq : H2 sch.dist (fun ω => (sch.X v1 ω, sch.X v3 ω)) = H2 sch.dist (sch.X v1) + H2 sch.dist (sch.X v3) := by
        have h1 : H2Cond sch.dist (sch.X v1) (fun ω => (sch.X v3 ω, ())) = H2Cond sch.dist (sch.X v1) (sch.X v3) :=
          H2Cond_eq_of_bij sch.dist (sch.X v1) _ _ Prod.fst (fun x => (x, ())) rfl rfl
        have h2 := hH_const _ (sch.X v1)
        rw [h1, h2] at hind13
        unfold H2Cond at hind13
        linarith
      have hb1 : H2 sch.dist (sch.X v1) ≥ (3 - 3 * R2) * ((sch.L : ℝ) * log2 sch.q) := by
        have h := hstep_X v1 v3 ∅
          (by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; rw [hK4] at this; norm_num at this)
          (by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; rw [hK4] at this; norm_num at this)
          (Finset.empty_subset _)
        have hle := H2Cond_le sch.dist (sch.X v1) (sch.XSet ∅)
        linarith
      have hb3 : H2 sch.dist (sch.X v3) ≥ (3 - 3 * R2) * ((sch.L : ℝ) * log2 sch.q) := by
        have h := hstep_X v3 v1 ∅
          (by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; rw [hK4] at this; norm_num at this)
          (by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; rw [hK4] at this; norm_num at this)
          (Finset.empty_subset _)
        have hle := H2Cond_le sch.dist (sch.X v3) (sch.XSet ∅)
        linarith
      have hK2 : ((K - 2 : ℕ) : ℝ) = 2 := by rw [hK4]; norm_num
      rw [hX13_eq, hpair_eq, hK2]; linarith
    · -- `K ≥ 5`: chain rule in order `1, 3, 4, ..., K - 1`!
      have hK5 : 5 ≤ K := by omega
      -- Define prefix `pref t := {x ∈ Rest | x.1 < t}` for `t ∈ {0, ..., K}`!
      -- Notice `pref 0 = ∅`, `pref K = Rest`, and as `t` goes from `0` to `K`:
      -- `t = 0, 2` are not in `Rest`; `t = 1` uses `d = 3`; `3 ≤ t ≤ K - 2` uses `d = 0`; `t = K - 1` uses `d = 2`!
      let pref (t : ℕ) : Finset (Fin K) := Rest.filter fun x => x.1 < t
      have hchain : ∀ t : ℕ, t ≤ K →
          H2 sch.dist (sch.XSet (pref t)) ≥ ((pref t).card : ℝ) * ((3 - 3 * R2) * ((sch.L : ℝ) * log2 sch.q)) := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 : pref 0 = ∅ := by ext x; simp [pref]
          rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
          exact H2_nonneg sch.dist _
        | succ t ih =>
          intro htK
          have hih := ih (by omega)
          let vt : Fin K := ⟨t, by omega⟩
          by_cases hmem : vt ∈ Rest
          · have hins : pref (t + 1) = insert vt (pref t) := by
              ext x; simp only [pref, Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hxR, hxt⟩
                by_cases hxeq : x.1 = t
                · exact Or.inl (Fin.ext hxeq)
                · exact Or.inr ⟨hxR, by omega⟩
              · rintro (rfl | ⟨hxR, hxt⟩)
                · exact ⟨hmem, by dsimp [vt]; omega⟩
                · exact ⟨hxR, by omega⟩
            have hnot : vt ∉ pref t := by simp [pref, vt]
            -- Chain rule: `H2(XSet (insert vt (pref t))) = H2(XSet (pref t)) + H2Cond (X vt) (XSet (pref t))`!
            have hH_add : H2 sch.dist (sch.XSet (pref (t + 1))) =
                H2 sch.dist (sch.XSet (pref t)) + H2Cond sch.dist (sch.X vt) (sch.XSet (pref t)) := by
              rw [hins]; unfold H2Cond
              have hbij : H2 sch.dist (sch.XSet (insert vt (pref t))) =
                  H2 sch.dist (fun ω => (sch.X vt ω, sch.XSet (pref t) ω)) := by
                let toIns : (sch.XType vt × (∀ u : ↥(pref t), sch.XType u.1)) → (∀ u : ↥(insert vt (pref t)), sch.XType u.1) :=
                  fun p u => if h : u.1 = vt then cast (congrArg sch.XType h.symm) p.1
                    else p.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
                have hc : toIns ∘ (fun ω => (sch.X vt ω, sch.XSet (pref t) ω)) = sch.XSet (insert vt (pref t)) := by
                  funext ω u; rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, toIns, SecAggScheme.XSet]
                  split_ifs with h
                  · subst h; rfl
                  · rfl
                apply le_antisymm
                · rw [← hc]; exact H2_comp_le sch.dist (fun ω => (sch.X vt ω, sch.XSet (pref t) ω)) toIns
                · let fromIns : (∀ u : ↥(insert vt (pref t)), sch.XType u.1) → (sch.XType vt × (∀ u : ↥(pref t), sch.XType u.1)) :=
                    fun f => (f ⟨vt, Finset.mem_insert_self _ _⟩, fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
                  have hc2 : fromIns ∘ sch.XSet (insert vt (pref t)) = fun ω => (sch.X vt ω, sch.XSet (pref t) ω) := rfl
                  rw [← hc2]; exact H2_comp_le sch.dist (sch.XSet (insert vt (pref t))) fromIns
              linarith
            -- Pick `d` for `vt`: `t = 1 → d = 3`, `3 ≤ t ≤ K - 2 → d = 0`, `t = K - 1 → d = 2`!
            have hvt_ne0 : t ≠ 0 := fun h => (Finset.mem_sdiff.mp hmem).2 (by
              have : vt = v0 := Fin.ext h; rw [this]; exact Finset.mem_insert_self _ _)
            have hvt_ne2 : t ≠ 2 := fun h => (Finset.mem_sdiff.mp hmem).2 (by
              have : vt = v2 := Fin.ext h; rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hstep : H2Cond sch.dist (sch.X vt) (sch.XSet (pref t)) ≥ (3 - 3 * R2) * ((sch.L : ℝ) * log2 sch.q) := by
              by_cases ht1 : t = 1
              · apply hstep_X vt ⟨3, by omega⟩ (pref t)
                · intro h; have := congrArg Fin.val h; dsimp [vt] at this; omega
                · intro h; have := congrArg Fin.val h; dsimp [vt] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
                · intro h; have h2 := congrArg Fin.val h; dsimp [vt] at h2; have h1 : t + (K - 1) = K := (by omega); rw [h1, Nat.mod_self] at h2; omega
                · intro x hx
                  have hxlt := (Finset.mem_filter.mp hx).2
                  exact Finset.mem_erase.mpr ⟨by intro h; subst h; dsimp [vt] at hxlt; omega,
                    Finset.mem_erase.mpr ⟨by intro h; subst h; dsimp at hxlt; omega, Finset.mem_univ _⟩⟩
              · by_cases htlast : t = K - 1
                · apply hstep_X vt v2 (pref t)
                  · intro h; have := congrArg Fin.val h; dsimp [vt, v2] at this; omega
                  · intro h; have h2 := congrArg Fin.val h; dsimp [vt, v2] at h2; have h1 : t + 1 = K := (by omega); rw [h1, Nat.mod_self] at h2; omega
                  · intro h; have := congrArg Fin.val h; dsimp [vt, v2] at this
                    have h1 : t + (K - 1) = (K - 2) + K := by omega
                    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
                  · intro x hx
                    have hxR := (Finset.mem_filter.mp hx).1
                    have hxlt := (Finset.mem_filter.mp hx).2
                    exact Finset.mem_erase.mpr ⟨by intro h; subst h; dsimp [vt] at hxlt; omega,
                      Finset.mem_erase.mpr ⟨by intro h; subst h; exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), Finset.mem_univ _⟩⟩
                · -- `3 ≤ t ≤ K - 2`: pick `d = v0`!
                  apply hstep_X vt v0 (pref t)
                  · intro h; have := congrArg Fin.val h; dsimp [vt, v0] at this; omega
                  · intro h; have := congrArg Fin.val h; dsimp [vt, v0] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
                  · intro h; have := congrArg Fin.val h; dsimp [vt, v0] at this
                    have h1 : t + (K - 1) = (t - 1) + K := by omega
                    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
                  · intro x hx
                    have hxR := (Finset.mem_filter.mp hx).1
                    have hxlt := (Finset.mem_filter.mp hx).2
                    exact Finset.mem_erase.mpr ⟨by intro h; subst h; dsimp [vt] at hxlt; omega,
                      Finset.mem_erase.mpr ⟨by intro h; subst h; exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_insert_self _ _), Finset.mem_univ _⟩⟩
            rw [hH_add, hins, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
            linarith
          · have heq : pref (t + 1) = pref t := by
              ext x; simp only [pref, Finset.mem_filter]
              constructor
              · rintro ⟨hxR, hxt⟩
                have hne : x.1 ≠ t := fun h => hmem (by convert hxR; exact Fin.ext h.symm)
                exact ⟨hxR, by omega⟩
              · rintro ⟨hxR, hxt⟩; exact ⟨hxR, by omega⟩
            rw [heq]; exact hih
      have hprefK : pref K = Rest := by ext x; simp [pref, x.2]
      have hcardR : Rest.card = K - 2 := by
        dsimp only [Rest]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega)]
      have hfinal := hchain K le_rfl
      rw [hprefK, hcardR] at hfinal; exact hfinal
  -- Step 3: Combine `sum_H2_Z_ge_H2_XAll`, `H2(XAll) = H2(XSet Rest) + H2Cond (XSet S) (XSet Rest)`, `hRest`, and `h2sep`!
  have hXAll_eq : H2 sch.dist sch.XAll = H2 sch.dist (sch.XSet Rest) + H2Cond sch.dist (sch.XSet S) (sch.XSet Rest) := by
    unfold H2Cond
    have hbij : H2 sch.dist sch.XAll = H2 sch.dist (fun ω => (sch.XSet S ω, sch.XSet Rest ω)) := by
      let fromP : ((∀ u : ↥S, sch.XType u.1) × (∀ u : ↥Rest, sch.XType u.1)) → (∀ u : Fin K, sch.XType u) :=
        fun p u => if h : u ∈ S then p.1 ⟨u, h⟩ else p.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      have hc : fromP ∘ (fun ω => (sch.XSet S ω, sch.XSet Rest ω)) = sch.XAll := by
        funext ω u; dsimp only [Function.comp_apply, fromP, SecAggScheme.XSet, SecAggScheme.XAll]
        split_ifs <;> rfl
      apply le_antisymm
      · rw [← hc]; exact H2_comp_le sch.dist (fun ω => (sch.XSet S ω, sch.XSet Rest ω)) fromP
      · let toP : (∀ u : Fin K, sch.XType u) → ((∀ u : ↥S, sch.XType u.1) × (∀ u : ↥Rest, sch.XType u.1)) :=
          fun f => (fun u => f u.1, fun u => f u.1)
        have hc2 : toP ∘ sch.XAll = fun ω => (sch.XSet S ω, sch.XSet Rest ω) := rfl
        rw [← hc2]; exact H2_comp_le sch.dist sch.XAll toP
    linarith
  have hsumZ := sum_H2_Z_ge_H2_XAll sch hvalid (by omega) (by omega)
  unfold HqCond at h2sep
  have h2sep2 := (le_div_iff₀ hqpos).mp h2sep
  have hRe : ∑ e : ↥H.edges, H2 sch.dist (sch.Z e) ≤ (∑ e : ↥H.edges, Re e) * ((sch.L : ℝ) * log2 sch.q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have he := hach.2.2.2 e
    unfold Hq at he
    rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at he
    linarith
  have hLqpos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  have hcast : ((3 * K - 1 : ℕ) : ℝ) = ((K - 2 : ℕ) : ℝ) * 3 + 5 := by
    have : 3 * K - 1 = (K - 2) * 3 + 5 := by omega
    exact_mod_cast this
  have hmul : (((3 * K - 1 : ℕ) : ℝ) * (1 - R2)) * ((sch.L : ℝ) * log2 sch.q) ≤
      (∑ e : ↥H.edges, Re e) * ((sch.L : ℝ) * log2 sch.q) := by
    rw [hcast]; nlinarith
  exact le_of_mul_le_mul_right hmul hLqpos

end CycleConversesPart2

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
