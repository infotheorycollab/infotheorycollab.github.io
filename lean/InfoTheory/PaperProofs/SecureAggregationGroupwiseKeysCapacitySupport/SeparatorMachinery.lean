import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.ShearerConverse

/-!
# Vertex-Separator Converse Machinery (Theorem 6)

Formalizes **Theorem 6** (`thm:separator-machinery`) of
`paper/secure-aggregation-groupwise-keys-capacity/main.tex`:
- **Part 1:** Keep-`i` bound (Eq. (13)), Keep-`i`/Drop-`i` submodular tradeoff (Eq. (14)),
  and graph degree specialization `(δ - (K - U)) R_1 + δ R_2 ≥ δ`.
- **Part 2:** `U_2`-sharpened `(s, m)`-separator communication bound (Eq. (15)) and
  `(s, m, j)`-key bound (Eq. (16)).
- **Part 3:** Exact cycle `C_K` (Eqs. (17)–(19)) and complete bipartite `K_{2,m}` corollaries
  at `U = K - 1, T = 0`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

namespace SecAggScheme

variable {K U T : ℕ} {H : Hypergraph K} (S : SecAggScheme H U T)

/-! ### Part 1: Keep-`i` Bound and Keep-`i`/Drop-`i` Submodular Tradeoff (Eqs. (13)–(14)) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 6, Part 1 — Keep-`i` Bound (Eq. (13))**:
    For any `i ∉ C` (`|C| ≤ T`) and `A` of size `U` containing `C ∪ {i}`, letting
    `P_{i, C, A} := {e ∈ E_{i, C} | e ∩ A = {i}}`, we have
    `H_q(W_i | X_i, D_C, Z_{E_{i, C} \ P_{i, C, A}}) ≤ H_q(Y_i^A)`. -/
theorem keep_i_bound (hdec : S.IsDecodable) (C : Finset (Fin K)) (i : Fin K) (hi : i ∉ C)
    (A : Finset (Fin K)) (hA : A.card = U) (hsub : insert i C ⊆ A) :
    let Eic := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1)
    let P := Eic.filter (fun e => e.1 ∩ A = {i})
    HqCond S.q S.dist (S.W i)
      (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) (Eic \ P) ω)) ≤
      Hq S.q S.dist (S.Y A (le_of_eq hA.symm) i (hsub (Finset.mem_insert_self i C))) := by
  intro Eic P
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  have hiA : i ∈ A := hsub (Finset.mem_insert_self i C)
  have hCA : C ⊆ A := (Finset.subset_insert i C).trans hsub
  have hdec0 := hdec A A (le_of_eq hA.symm) Finset.Subset.rfl (le_of_eq hA.symm)
  unfold HqCond at hdec0
  have hdec2 : H2Cond S.dist (S.Sigma A)
      (fun ω => (S.XSet A ω, S.YSet A A (le_of_eq hA.symm) Finset.Subset.rfl ω)) = 0 :=
    (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
  let Kset := Eic \ P
  let s3Idx : Finset (PrimIdx H) := DIdx H C ∪ Kset.image Sum.inr
  let s1Idx : Finset (PrimIdx H) :=
    insert (Sum.inl i) ((Finset.univ : Finset ↥H.edges).filter (fun e => i ∈ e.1) |>.image Sum.inr)
  let Arest := (A.erase i) \ C
  let s2Idx : Finset (PrimIdx H) :=
    Arest.image Sum.inl ∪ ((Finset.univ : Finset ↥H.edges).filter (fun e => i ∉ e.1) |>.image Sum.inr)
  have hsep : s1Idx ∩ s2Idx ⊆ s3Idx := by
    intro idx hidx
    rcases Finset.mem_inter.mp hidx with ⟨h1, h2⟩
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h2' with ⟨k, hk, heq⟩
        have hki : k = i := Sum.inl.inj heq
        exact absurd hki (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1
      · rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h1' with ⟨e1, he1, rfl⟩
      rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp h2' with ⟨e2, he2, heq⟩
        have he12 : e2 = e1 := Sum.inr.inj heq
        subst he12
        exact absurd (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
  let rest (ω : S.Omega) := restrictTuple (fun idx (ω : S.Omega) => ω idx) s2Idx ω
  let s3Var (ω : S.Omega) := restrictTuple (fun idx (ω : S.Omega) => ω idx) s3Idx ω
  -- Every `k ∈ A \ {i}` has `W_k` and all incident `Z_e` in `s3Idx ∪ s2Idx`
  let getW : (S.XType i × S.YType A (le_of_eq hA.symm) i ×
      (∀ idx : ↥s3Idx, S.PrimCoord idx.1) × (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) →
      ∀ k : Fin K, k ∈ A.erase i → Fin S.L → S.F := fun p k hk =>
    if hkC : k ∈ C then
      p.2.2.1 ⟨Sum.inl k, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkC))⟩
    else
      p.2.2.2 ⟨Sum.inl k, Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_sdiff.mpr ⟨hk, hkC⟩))⟩
  let getZ : (S.XType i × S.YType A (le_of_eq hA.symm) i ×
      (∀ idx : ↥s3Idx, S.PrimCoord idx.1) × (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) →
      ∀ (e : ↥H.edges), ¬ Disjoint e.1 (A.erase i) → S.KeyType e := fun p e hnd =>
    if hdC : Disjoint e.1 C then
      if hi_e : i ∈ e.1 then
        have heK : e ∈ Kset := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, hi_e⟩, ?_⟩
          intro hP
          have hinter : e.1 ∩ A = {i} := (Finset.mem_filter.mp hP).2
          rcases Finset.not_disjoint_iff.mp hnd with ⟨x, hxe, hxAe⟩
          have hxA : x ∈ A := Finset.mem_of_mem_erase hxAe
          have hxi : x ≠ i := (Finset.mem_erase.mp hxAe).1
          have hmem : x ∈ ({i} : Finset (Fin K)) := hinter ▸ Finset.mem_inter.mpr ⟨hxe, hxA⟩
          exact hxi (Finset.mem_singleton.mp hmem)
        p.2.2.1 ⟨Sum.inr e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ heK)⟩
      else
        p.2.2.2 ⟨Sum.inr e, Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_e⟩))⟩
    else
      p.2.2.1 ⟨Sum.inr e, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC⟩)))⟩
  let toObs : (S.XType i × S.YType A (le_of_eq hA.symm) i ×
      (∀ idx : ↥s3Idx, S.PrimCoord idx.1) × (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) →
      ((∀ k : ↥A, S.XType k.1) × (∀ k : ↥A, S.YType A (le_of_eq hA.symm) k.1)) := fun p =>
    (fun k =>
      if hki : k.1 = i then hki.symm ▸ p.1
      else S.enc1 k.1 (getW p k.1 (Finset.mem_erase.mpr ⟨hki, k.2⟩))
        (fun e => getZ p e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, Finset.mem_erase.mpr ⟨hki, k.2⟩⟩)),
     fun k =>
      if hki : k.1 = i then hki.symm ▸ p.2.1
      else S.enc2 A (le_of_eq hA.symm) k.1 k.2 (getW p k.1 (Finset.mem_erase.mpr ⟨hki, k.2⟩))
        (fun e => getZ p e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, Finset.mem_erase.mpr ⟨hki, k.2⟩⟩)))
  have htoObs : (fun ω => (S.XSet A ω, S.YSet A A (le_of_eq hA.symm) Finset.Subset.rfl ω)) =
      toObs ∘ (fun ω => (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω)) := by
    funext ω
    have hgW : ∀ k hk, getW (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω) k hk = S.W k ω := by
      intro k hk; dsimp [getW, s3Var, rest, restrictTuple, W]; by_cases hkC : k ∈ C <;> simp [hkC] <;> rfl
    have hgZ : ∀ e hnd, getZ (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω) e hnd = S.Z e ω := by
      intro e hnd; dsimp [getZ, s3Var, rest, restrictTuple, Z]
      by_cases hdC : Disjoint e.1 C
      · by_cases hi_e : i ∈ e.1 <;> simp [hdC, hi_e] <;> rfl
      · simp [hdC]; rfl
    refine Prod.ext ?_ ?_
    · funext k; dsimp [XSet, toObs]
      split_ifs with hki
      · cases k with | mk v hv => dsimp at hki; subst hki; rfl
      · dsimp [X, ZUser]; rw [hgW k.1 (Finset.mem_erase.mpr ⟨hki, k.2⟩)]; congr 1; funext e
        exact (hgZ e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, Finset.mem_erase.mpr ⟨hki, k.2⟩⟩)).symm
    · funext k; dsimp [YSet, toObs]
      split_ifs with hki
      · cases k with | mk v hv => dsimp at hki; subst hki; rfl
      · dsimp [Y, ZUser]; rw [hgW k.1 (Finset.mem_erase.mpr ⟨hki, k.2⟩)]; congr 1; funext e
        exact (hgZ e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, Finset.mem_erase.mpr ⟨hki, k.2⟩⟩)).symm
  have hSig0 : H2Cond S.dist (S.Sigma A)
      (fun ω => (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω)) = 0 := by
    have hle := H2Cond_comp_right_le S.dist (S.Sigma A)
      (fun ω => (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω)) toObs
    have hge := H2Cond_nonneg S.dist (S.Sigma A)
      (fun ω => (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω))
    rw [← htoObs] at hle; linarith
  let recW : (Fin S.L → S.F) × (S.XType i × S.YType A (le_of_eq hA.symm) i ×
      (∀ idx : ↥s3Idx, S.PrimCoord idx.1) × (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) → (Fin S.L → S.F) :=
    fun p l => p.1 l - ∑ k ∈ (A.erase i).attach, getW p.2 k.1 k.2 l
  have hrecW : S.W i = recW ∘ (fun ω => (S.Sigma A ω,
      (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω))) := by
    funext ω l
    have hgW : ∀ k hk, getW (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω) k hk = S.W k ω := by
      intro k hk; dsimp [getW, s3Var, rest, restrictTuple, W]; by_cases hkC : k ∈ C <;> simp [hkC] <;> rfl
    change S.W i ω l = (∑ k ∈ A, S.W k ω l) -
      ∑ k ∈ (A.erase i).attach, getW (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω) k.1 k.2 l
    have hsum : (∑ k ∈ (A.erase i).attach,
        getW (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω) k.1 k.2 l) =
        ∑ k ∈ A.erase i, S.W k ω l := by
      rw [← Finset.sum_attach (A.erase i) (fun k => S.W k ω l)]
      exact Finset.sum_congr rfl fun k _ => congrFun (hgW k.1 k.2) l
    rw [hsum, ← Finset.add_sum_erase A (fun k => S.W k ω l) hiA]; ring
  have hW_full0 : H2Cond S.dist (S.W i)
      (fun ω => (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω)) = 0 := by
    let obs (ω : S.Omega) := (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω)
    have hle1 := H2Cond_comp_left_le S.dist (fun ω => (S.Sigma A ω, obs ω)) recW obs
    rw [← hrecW] at hle1
    have hpair : H2Cond S.dist (fun ω => (S.Sigma A ω, obs ω)) obs = 0 := by
      have hc := H2Cond_pair_left S.dist (S.Sigma A) obs obs
      have hself : H2Cond S.dist obs obs = 0 := by
        unfold H2Cond
        have : H2 S.dist (fun ω => (obs ω, obs ω)) = H2 S.dist obs := by
          apply le_antisymm
          · exact H2_comp_le S.dist obs (fun p => (p, p))
          · exact H2_comp_le S.dist (fun ω => (obs ω, obs ω)) Prod.fst
        linarith
      have hle2 : H2Cond S.dist (S.Sigma A) (fun ω => (obs ω, obs ω)) ≤
          H2Cond S.dist (S.Sigma A) obs :=
        H2Cond_comp_right_le S.dist (S.Sigma A) (fun ω => (obs ω, obs ω)) Prod.fst
      have hge2 := H2Cond_nonneg S.dist (S.Sigma A) (fun ω => (obs ω, obs ω))
      linarith
    have hge := H2Cond_nonneg S.dist (S.W i) obs
    linarith
  -- Drop `Y_i^A` at cost `H2(Y_i^A)`
  have hW_rest_le : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, (s3Var ω, rest ω))) ≤
      H2 S.dist (S.Y A (le_of_eq hA.symm) i hiA) := by
    have hc := H2Cond_pair_left S.dist (S.W i) (S.Y A (le_of_eq hA.symm) i hiA)
      (fun ω => (S.X i ω, (s3Var ω, rest ω)))
    have hreord : H2Cond S.dist (S.W i)
        (fun ω => (S.Y A (le_of_eq hA.symm) i hiA ω, (S.X i ω, (s3Var ω, rest ω)))) =
        H2Cond S.dist (S.W i)
          (fun ω => (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω)) := by
      apply le_antisymm
      · exact H2Cond_comp_right_le S.dist (S.W i)
          (fun ω => (S.Y A (le_of_eq hA.symm) i hiA ω, (S.X i ω, (s3Var ω, rest ω))))
          (fun p => (p.2.1, p.1, p.2.2))
      · exact H2Cond_comp_right_le S.dist (S.W i)
          (fun ω => (S.X i ω, S.Y A (le_of_eq hA.symm) i hiA ω, s3Var ω, rest ω))
          (fun p => (p.2.1, (p.1, p.2.2)))
    have hYle := H2Cond_le S.dist (S.Y A (le_of_eq hA.symm) i hiA)
      (fun ω => (S.X i ω, (s3Var ω, rest ω)))
    have hWle : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, (s3Var ω, rest ω))) ≤
        H2Cond S.dist (fun ω => (S.W i ω, S.Y A (le_of_eq hA.symm) i hiA ω))
          (fun ω => (S.X i ω, (s3Var ω, rest ω))) :=
      H2Cond_comp_left_le S.dist
        (fun ω => (S.W i ω, S.Y A (le_of_eq hA.symm) i hiA ω)) Prod.fst
        (fun ω => (S.X i ω, (s3Var ω, rest ω)))
    linarith
  -- Independence `(W_i, X_i) ⊥ rest | s3Var`
  let f1 : (∀ idx : ↥s1Idx, S.PrimCoord idx.1) → (Fin S.L → S.F) × S.XType i := fun p =>
    (p ⟨Sum.inl i, Finset.mem_insert_self _ _⟩,
     S.enc1 i (p ⟨Sum.inl i, Finset.mem_insert_self _ _⟩)
       (fun e => p ⟨Sum.inr e.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩))⟩))
  have hind := I2Cond_piDist_eq_zero S.primDist s1Idx s2Idx s3Idx hsep f1 id
  rw [← S.dist_eq_piDist] at hind
  change I2Cond S.dist (fun ω => (S.W i ω, S.X i ω)) rest s3Var = 0 at hind
  have hind_W : I2Cond S.dist (S.W i) rest (fun ω => (S.X i ω, s3Var ω)) = 0 := by
    have hge := I2Cond_nonneg S.dist (S.W i) rest (fun ω => (S.X i ω, s3Var ω))
    have hge2 := I2Cond_nonneg S.dist (S.X i) rest s3Var
    rw [I2Cond_eq_sub] at hind hge hge2 ⊢
    have hc1 := H2Cond_pair_left S.dist (S.W i) (S.X i) s3Var
    have hc2 := H2Cond_pair_left S.dist (S.W i) (S.X i) (fun ω => (rest ω, s3Var ω))
    have hrb := H2Cond_reord_3b S.dist (S.W i) (S.X i) rest s3Var
    linarith
  rw [I2Cond_eq_sub] at hind_W
  have hreord2 : H2Cond S.dist (S.W i) (fun ω => (rest ω, (S.X i ω, s3Var ω))) =
      H2Cond S.dist (S.W i) (fun ω => (S.X i ω, (s3Var ω, rest ω))) := by
    apply le_antisymm
    · exact H2Cond_comp_right_le S.dist (S.W i)
        (fun ω => (rest ω, (S.X i ω, s3Var ω))) (fun p => (p.2.1, (p.2.2, p.1)))
    · exact H2Cond_comp_right_le S.dist (S.W i)
        (fun ω => (S.X i ω, (s3Var ω, rest ω))) (fun p => (p.2.2, (p.1, p.2.1)))
  have hW_s3 : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω)) ≤
      H2 S.dist (S.Y A (le_of_eq hA.symm) i hiA) := by linarith
  -- Identify `(X_i, s3Var)` with `(X_i, D_C, Z_{E_{i, C} \ P})`
  let toTarget : (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1)) →
      (S.XType i ×
        ((∀ _ : ↥C, Fin S.L → S.F) ×
          (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
        (∀ e : ↥Kset, S.KeyType e.1)) := fun p =>
    (p.1,
     (fun k => p.2 ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩,
      fun e => p.2 ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩)))⟩),
     fun e => p.2 ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2)⟩)
  let fromTarget : (S.XType i ×
      ((∀ _ : ↥C, Fin S.L → S.F) ×
        (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
      (∀ e : ↥Kset, S.KeyType e.1)) → (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1)) := fun p =>
    (p.1, fun idx => by
      cases h : idx.1 with
      | inl k =>
        have hkC : k ∈ C := by
          have hm := idx.2; rw [h] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_union.mp h1 with h3 | h4
            · rcases Finset.mem_image.mp h3 with ⟨k', hk', heq⟩; cases heq; exact hk'
            · rcases Finset.mem_image.mp h4 with ⟨_, _, heq⟩; cases heq
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
        exact p.2.1.1 ⟨k, hkC⟩
      | inr e =>
        by_cases hd : Disjoint e.1 C
        · have heK : e ∈ Kset := by
            have hm := idx.2; rw [h] at hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with h3 | h4
              · rcases Finset.mem_image.mp h3 with ⟨_, _, heq⟩; cases heq
              · rcases Finset.mem_image.mp h4 with ⟨e', he', heq⟩
                cases heq; exact absurd hd (Finset.mem_filter.mp he').2
            · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩
              cases heq; exact he'
          exact p.2.2 ⟨e, heK⟩
        · exact p.2.1.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, hd⟩⟩)
  have hcomp_t : (fun ω => (S.X i ω, s3Var ω)) =
      fromTarget ∘ (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) Kset ω)) := by
    funext ω; refine Prod.ext rfl ?_; funext idx
    cases idx with | mk v hv =>
    cases v with
    | inl k => dsimp [fromTarget, s3Var, restrictTuple]; rfl
    | inr e =>
      dsimp [fromTarget, s3Var, restrictTuple]
      by_cases hd : Disjoint e.1 C <;> simp [hd] <;> rfl
  have hle_t := H2Cond_comp_right_le S.dist (S.W i)
    (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) Kset ω)) fromTarget
  rw [← hcomp_t] at hle_t
  unfold HqCond Hq
  exact div_le_div_of_nonneg_right (le_trans hle_t hW_s3) hqpos.le

set_option maxHeartbeats 800000 in
/-- Generalized Drop-`i` determinacy for any coalition `C` of size `|C| ≤ T` and any
    `B ⊆ [K] \ {i}` of size `U` containing `C`. -/
lemma drop_i_determinacy_le (hdec : S.IsDecodable) (C : Finset (Fin K))
    (i : Fin K) (hi : i ∉ C) (B : Finset (Fin K)) (hB : B.card = U) (hCB : C ⊆ B) (hiB : i ∉ B) :
    HqCond S.q S.dist (S.W i)
      (fun ω => (S.X i ω, S.D C ω,
        restrictTuple (fun e ω => S.Z e ω)
          ((Finset.univ : Finset ↥H.edges).filter (fun e =>
            Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 (B \ C))) ω)) = 0 := by
  have hqpos : 0 < log2 S.q := log2_pos_of_two_le S.two_le_q
  let U1 := insert i B
  have hU1_card : U ≤ U1.card := by rw [Finset.card_insert_of_notMem hiB, hB]; omega
  have hdec0 := hdec U1 B hU1_card (Finset.subset_insert i B) (le_of_eq hB.symm)
  unfold HqCond at hdec0
  have hdec2 : H2Cond S.dist (S.Sigma U1)
      (fun ω => (S.XSet U1 ω, S.YSet U1 B hU1_card (Finset.subset_insert i B) ω)) = 0 :=
    (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
  let B' := B \ C
  let M := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 B')
  let s3Idx : Finset (PrimIdx H) := DIdx H C ∪ M.image Sum.inr
  let s1Idx : Finset (PrimIdx H) :=
    insert (Sum.inl i) ((Finset.univ : Finset ↥H.edges).filter (fun e => i ∈ e.1) |>.image Sum.inr)
  let s2Idx : Finset (PrimIdx H) :=
    B'.image Sum.inl ∪ ((Finset.univ : Finset ↥H.edges).filter (fun e => i ∉ e.1) |>.image Sum.inr)
  have hsep : s1Idx ∩ s2Idx ⊆ s3Idx := by
    intro idx hidx
    rcases Finset.mem_inter.mp hidx with ⟨h1, h2⟩
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h2' with ⟨k, hk, heq⟩
        exact absurd (Sum.inl.inj heq ▸ (Finset.mem_sdiff.mp hk).1) hiB
      · rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h1' with ⟨e1, he1, rfl⟩
      rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp h2' with ⟨e2, he2, heq⟩
        have he12 : e2 = e1 := Sum.inr.inj heq
        subst he12
        exact absurd (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
  let rest (ω : S.Omega) := restrictTuple (fun idx (ω : S.Omega) => ω idx) s2Idx ω
  let s3Var (ω : S.Omega) := restrictTuple (fun idx (ω : S.Omega) => ω idx) s3Idx ω
  let getW : (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) × (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) →
      ∀ k : Fin K, k ∈ B → Fin S.L → S.F := fun p k hk =>
    if hkC : k ∈ C then
      p.2.1 ⟨Sum.inl k, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkC))⟩
    else
      p.2.2 ⟨Sum.inl k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hk, hkC⟩))⟩
  let getZ : (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) × (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) →
      ∀ (e : ↥H.edges), ¬ Disjoint e.1 B → S.KeyType e := fun p e hnd =>
    if hdC : Disjoint e.1 C then
      if hi_e : i ∈ e.1 then
        have hndB' : ¬ Disjoint e.1 B' := by
          rw [Finset.not_disjoint_iff] at hnd ⊢
          rcases hnd with ⟨x, hxe, hxB⟩
          exact ⟨x, hxe, Finset.mem_sdiff.mpr ⟨hxB, Finset.disjoint_left.mp hdC hxe⟩⟩
        p.2.1 ⟨Sum.inr e, Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, hi_e, hndB'⟩))⟩
      else
        p.2.2 ⟨Sum.inr e, Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_e⟩))⟩
    else
      p.2.1 ⟨Sum.inr e, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC⟩)))⟩
  let toObs : (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) × (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) →
      ((∀ k : ↥U1, S.XType k.1) × (∀ k : ↥B, S.YType U1 hU1_card k.1)) := fun p =>
    (fun k =>
      if hki : k.1 = i then hki.symm ▸ p.1
      else S.enc1 k.1 (getW p k.1 ((Finset.mem_insert.mp k.2).resolve_left hki))
        (fun e => getZ p e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, (Finset.mem_insert.mp k.2).resolve_left hki⟩)),
     fun k =>
      S.enc2 U1 hU1_card k.1 (Finset.mem_insert_of_mem k.2) (getW p k.1 k.2)
        (fun e => getZ p e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, k.2⟩)))
  have htoObs : (fun ω => (S.XSet U1 ω, S.YSet U1 B hU1_card (Finset.subset_insert i B) ω)) =
      toObs ∘ (fun ω => (S.X i ω, s3Var ω, rest ω)) := by
    funext ω
    have hgW : ∀ k hk, getW (S.X i ω, s3Var ω, rest ω) k hk = S.W k ω := by
      intro k hk; dsimp [getW, s3Var, rest, restrictTuple, W]; by_cases hkC : k ∈ C <;> simp [hkC] <;> rfl
    have hgZ : ∀ e hnd, getZ (S.X i ω, s3Var ω, rest ω) e hnd = S.Z e ω := by
      intro e hnd; dsimp [getZ, s3Var, rest, restrictTuple, Z]
      by_cases hdC : Disjoint e.1 C
      · by_cases hi_e : i ∈ e.1 <;> simp [hdC, hi_e] <;> rfl
      · simp [hdC]; rfl
    refine Prod.ext ?_ ?_
    · funext k; dsimp [XSet, toObs]
      split_ifs with hki
      · cases k with | mk v hv => dsimp at hki; subst hki; rfl
      · dsimp [X, ZUser]; rw [hgW k.1 ((Finset.mem_insert.mp k.2).resolve_left hki)]; congr 1; funext e
        exact (hgZ e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, (Finset.mem_insert.mp k.2).resolve_left hki⟩)).symm
    · funext k; dsimp [YSet, Y, toObs, ZUser]; rw [hgW k.1 k.2]; congr 1; funext e
      exact (hgZ e.1 (by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, k.2⟩)).symm
  have hSig0 : H2Cond S.dist (S.Sigma U1) (fun ω => (S.X i ω, s3Var ω, rest ω)) = 0 := by
    have hle := H2Cond_comp_right_le S.dist (S.Sigma U1) (fun ω => (S.X i ω, s3Var ω, rest ω)) toObs
    have hge := H2Cond_nonneg S.dist (S.Sigma U1) (fun ω => (S.X i ω, s3Var ω, rest ω))
    rw [← htoObs] at hle; linarith
  let recW : (Fin S.L → S.F) × (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1) ×
      (∀ idx : ↥s2Idx, S.PrimCoord idx.1)) → (Fin S.L → S.F) :=
    fun p l => p.1 l - ∑ k ∈ B.attach, getW p.2 k.1 k.2 l
  have hrecW : S.W i = recW ∘ (fun ω => (S.Sigma U1 ω, (S.X i ω, s3Var ω, rest ω))) := by
    funext ω l
    have hgW : ∀ k hk, getW (S.X i ω, s3Var ω, rest ω) k hk = S.W k ω := by
      intro k hk; dsimp [getW, s3Var, rest, restrictTuple, W]; by_cases hkC : k ∈ C <;> simp [hkC] <;> rfl
    change S.W i ω l = (∑ k ∈ U1, S.W k ω l) - ∑ k ∈ B.attach, getW (S.X i ω, s3Var ω, rest ω) k.1 k.2 l
    have hsum : (∑ k ∈ B.attach, getW (S.X i ω, s3Var ω, rest ω) k.1 k.2 l) = ∑ k ∈ B, S.W k ω l := by
      rw [← Finset.sum_attach B (fun k => S.W k ω l)]
      exact Finset.sum_congr rfl fun k _ => congrFun (hgW k.1 k.2) l
    rw [hsum, Finset.sum_insert hiB]; ring
  have hW_full0 : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω, rest ω)) = 0 := by
    let obs (ω : S.Omega) := (S.X i ω, s3Var ω, rest ω)
    have hle1 := H2Cond_comp_left_le S.dist (fun ω => (S.Sigma U1 ω, obs ω)) recW obs
    rw [← hrecW] at hle1
    have hpair : H2Cond S.dist (fun ω => (S.Sigma U1 ω, obs ω)) obs = 0 := by
      have hc := H2Cond_pair_left S.dist (S.Sigma U1) obs obs
      have hself : H2Cond S.dist obs obs = 0 := by
        unfold H2Cond
        have : H2 S.dist (fun ω => (obs ω, obs ω)) = H2 S.dist obs := by
          apply le_antisymm
          · exact H2_comp_le S.dist obs (fun p => (p, p))
          · exact H2_comp_le S.dist (fun ω => (obs ω, obs ω)) Prod.fst
        linarith
      have hle2 : H2Cond S.dist (S.Sigma U1) (fun ω => (obs ω, obs ω)) ≤
          H2Cond S.dist (S.Sigma U1) obs :=
        H2Cond_comp_right_le S.dist (S.Sigma U1) (fun ω => (obs ω, obs ω)) Prod.fst
      have hge2 := H2Cond_nonneg S.dist (S.Sigma U1) (fun ω => (obs ω, obs ω))
      linarith
    have hge := H2Cond_nonneg S.dist (S.W i) obs
    linarith
  let f1 : (∀ idx : ↥s1Idx, S.PrimCoord idx.1) → (Fin S.L → S.F) × S.XType i := fun p =>
    (p ⟨Sum.inl i, Finset.mem_insert_self _ _⟩,
     S.enc1 i (p ⟨Sum.inl i, Finset.mem_insert_self _ _⟩)
       (fun e => p ⟨Sum.inr e.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩))⟩))
  have hind := I2Cond_piDist_eq_zero S.primDist s1Idx s2Idx s3Idx hsep f1 id
  rw [← S.dist_eq_piDist] at hind
  change I2Cond S.dist (fun ω => (S.W i ω, S.X i ω)) rest s3Var = 0 at hind
  have hind_W : I2Cond S.dist (S.W i) rest (fun ω => (S.X i ω, s3Var ω)) = 0 := by
    have hge := I2Cond_nonneg S.dist (S.W i) rest (fun ω => (S.X i ω, s3Var ω))
    have hge2 := I2Cond_nonneg S.dist (S.X i) rest s3Var
    rw [I2Cond_eq_sub] at hind hge hge2 ⊢
    have hc1 := H2Cond_pair_left S.dist (S.W i) (S.X i) s3Var
    have hc2 := H2Cond_pair_left S.dist (S.W i) (S.X i) (fun ω => (rest ω, s3Var ω))
    have hrb := H2Cond_reord_3b S.dist (S.W i) (S.X i) rest s3Var
    linarith
  rw [I2Cond_eq_sub] at hind_W
  have hreord : H2Cond S.dist (S.W i) (fun ω => (rest ω, (S.X i ω, s3Var ω))) =
      H2Cond S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω, rest ω)) := by
    apply le_antisymm
    · exact H2Cond_comp_right_le S.dist (S.W i)
        (fun ω => (rest ω, (S.X i ω, s3Var ω))) (fun p => (p.2.1, p.2.2, p.1))
    · exact H2Cond_comp_right_le S.dist (S.W i)
        (fun ω => (S.X i ω, s3Var ω, rest ω)) (fun p => (p.2.2, (p.1, p.2.1)))
  have hW_s3 : H2Cond S.dist (S.W i) (fun ω => (S.X i ω, s3Var ω)) = 0 := by linarith
  let fromTarget : (S.XType i ×
      ((∀ _ : ↥C, Fin S.L → S.F) ×
        (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, S.KeyType e.1)) ×
      (∀ e : ↥M, S.KeyType e.1)) → (S.XType i × (∀ idx : ↥s3Idx, S.PrimCoord idx.1)) := fun p =>
    (p.1, fun idx => by
      cases h : idx.1 with
      | inl k =>
        have hkC : k ∈ C := by
          have hm := idx.2; rw [h] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_union.mp h1 with h3 | h4
            · rcases Finset.mem_image.mp h3 with ⟨k', hk', heq⟩; cases heq; exact hk'
            · rcases Finset.mem_image.mp h4 with ⟨_, _, heq⟩; cases heq
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
        exact p.2.1.1 ⟨k, hkC⟩
      | inr e =>
        by_cases hd : Disjoint e.1 C
        · have heM : e ∈ M := by
            have hm := idx.2; rw [h] at hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with h3 | h4
              · rcases Finset.mem_image.mp h3 with ⟨_, _, heq⟩; cases heq
              · rcases Finset.mem_image.mp h4 with ⟨e', he', heq⟩
                cases heq; exact absurd hd (Finset.mem_filter.mp he').2
            · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩
              cases heq; exact he'
          exact p.2.2 ⟨e, heM⟩
        · exact p.2.1.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, hd⟩⟩)
  have hcomp_t : (fun ω => (S.X i ω, s3Var ω)) =
      fromTarget ∘ (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) M ω)) := by
    funext ω; refine Prod.ext rfl ?_; funext idx
    cases idx with | mk v hv =>
    cases v with
    | inl k => dsimp [fromTarget, s3Var, restrictTuple]; rfl
    | inr e =>
      dsimp [fromTarget, s3Var, restrictTuple]
      by_cases hd : Disjoint e.1 C <;> simp [hd] <;> rfl
  have hle_t := H2Cond_comp_right_le S.dist (S.W i)
    (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) M ω)) fromTarget
  rw [← hcomp_t] at hle_t
  have hge_t := H2Cond_nonneg S.dist (S.W i)
    (fun ω => (S.X i ω, S.D C ω, restrictTuple (fun e ω => S.Z e ω) M ω))
  unfold HqCond
  rw [le_antisymm (by linarith) hge_t, zero_div]

end SecAggScheme

/-! ### Theorem 6 Part 1: Keep-`i`/Drop-`i` Submodular Tradeoff (Eq. (14)) & Graph Specialization -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 6, Part 1 (Eq. (14))**: Keep-`i`/Drop-`i` submodular tradeoff on any hypergraph. -/
theorem thm_separator_keep_drop_tradeoff {K U T : ℕ} {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (sch : SecAggScheme H U T) {R1 R2 : ℝ} {Re : ↥H.edges → ℝ}
    (hach : sch.AchievesRates R1 R2 Re)
    (i : Fin K) (C : Finset (Fin K)) (hCT : C.card ≤ T) (hiC : i ∉ C)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (Bs : Finset (Finset (Fin K))) (hBs : ∀ B ∈ Bs, B.card = U ∧ C ⊆ B ∧ i ∉ B)
    (μB : ↥Bs → ℝ) (hμB_nn : ∀ B, 0 ≤ μB B) (hμB_sum : ∑ B : ↥Bs, μB B = 1)
    (As : Finset (Finset (Fin K))) (hAs : ∀ A ∈ As, A.card = U ∧ insert i C ⊆ A)
    (μA : ↥As → ℝ) (hμA_nn : ∀ A, 0 ≤ μA A) (hμA_sum : ∑ A : ↥As, μA A = 1)
    (θ : ℝ)
    (hθ : ∀ e : ↥H.edges, Disjoint e.1 C → i ∈ e.1 →
      θ ≤ (1 - lam) * (∑ B : ↥Bs, if Disjoint e.1 B.1 then μB B else 0) +
          lam * (∑ A : ↥As, if e.1 ∩ A.1 = {i} then μA A else 0)) :
    (1 - θ) * R1 + lam * R2 ≥ 1 := by
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hLpos : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hLqpos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  let Eic := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1)
  let eqv : ↥Eic ≃ Fin Eic.card := Fintype.equivFinOfCardEq (Fintype.card_coe Eic)
  let f : Finset (Fin Eic.card) → ℝ := fun J =>
    H2Cond sch.dist (sch.X i) (fun ω =>
      (sch.W i ω, sch.D C ω,
        restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) Jᶜ ω))
  have hf_poly : IsPolymatroid Eic.card f := sch.H2Cond_complement_isPolymatroid C i
  have hf_univ_le : f Finset.univ ≤ R1 * ((sch.L : ℝ) * log2 sch.q) := by
    have h1 : f Finset.univ ≤ H2 sch.dist (sch.X i) := H2Cond_le sch.dist (sch.X i) _
    have h2 := hach.2.1 i
    unfold Hq at h2
    rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at h2
    linarith
  have hiHC : i ∈ Hypergraph.honestUsers C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiC⟩
  -- Round-1 privacy gives `f(univ) = H_2(X_i | D_C)`
  have hf_univ_eq : f Finset.univ = H2Cond sch.dist (sch.X i) (sch.D C) := by
    have hpriv := (sch.lem_prelim_round1_privacy hach.1 hTU hUK C hCT).1
    unfold IqCond at hpriv
    have hpriv2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) = 0 :=
      (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
    have hWX_ind : I2Cond sch.dist (sch.W i) (sch.X i) (sch.D C) = 0 := by
      have hge := I2Cond_nonneg sch.dist (sch.W i) (sch.X i) (sch.D C)
      have h1 : I2Cond sch.dist (sch.W i) (sch.X i) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (sch.X i) (sch.D C) := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet _), I2Cond_eq_sub, I2Cond_eq_sub]
        have hsub := H2Cond_comp_right_le sch.dist (sch.X i)
          (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, sch.D C ω)) (fun p => (p.1 ⟨i, hiHC⟩, p.2))
        change H2Cond sch.dist (sch.X i) (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, sch.D C ω)) ≤
          H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) at hsub
        linarith
      have h2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (sch.X i) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have hsub := H2Cond_comp_right_le sch.dist (sch.WSet (Hypergraph.honestUsers C))
          (fun ω => (sch.XAll ω, sch.D C ω)) (fun p => (p.1 i, p.2))
        change H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (fun ω => (sch.XAll ω, sch.D C ω)) ≤
          H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (fun ω => (sch.X i ω, sch.D C ω)) at hsub
        linarith
      linarith
    rw [I2Cond_comm, I2Cond_eq_sub] at hWX_ind
    have h1 : f Finset.univ = H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) := by
      dsimp only [f]
      apply le_antisymm
      · exact H2Cond_comp_right_le sch.dist (sch.X i)
          (fun ω => (sch.W i ω, sch.D C ω,
            restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (Finset.univ)ᶜ ω))
          (fun t => (t.1, t.2.1))
      · let inv : ((Fin sch.L → sch.F) ×
            ((∀ _ : ↥C, Fin sch.L → sch.F) ×
              (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1))) →
            ((Fin sch.L → sch.F) ×
              ((∀ _ : ↥C, Fin sch.L → sch.F) ×
                (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
              (∀ j : ↥((Finset.univ : Finset (Fin Eic.card))ᶜ), sch.KeyType (eqv.symm j.1).1)) :=
          fun t => (t.1, t.2, fun j => absurd j.2 (by simp))
        have hc : (fun ω => (sch.W i ω, sch.D C ω,
            restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (Finset.univ)ᶜ ω)) =
            inv ∘ (fun ω => (sch.W i ω, sch.D C ω)) := by
          funext ω; refine Prod.ext rfl (Prod.ext rfl ?_)
          funext j; exact absurd j.2 (by simp)
        have := H2Cond_comp_right_le sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) inv
        rwa [← hc] at this
    linarith
  -- Helper: for any `J ⊆ Fin Eic.card`, `H_2(W_i | D_C, Z_{Jᶜ}) = L log2 q`
  have hW_ind_J : ∀ J : Finset (Fin Eic.card),
      H2Cond sch.dist (sch.W i)
        (fun ω => (sch.D C ω, restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) Jᶜ ω)) =
        (sch.L : ℝ) * log2 sch.q := by
    intro J
    let dIdx := SecAggScheme.DIdx H C ∪ (Jᶜ).image (fun j => Sum.inr (eqv.symm j).1)
    have hdisj : Disjoint ({Sum.inl i} : Finset (PrimIdx H)) dIdx := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_union.mp h1 with h3 | h4
        · rcases Finset.mem_image.mp h3 with ⟨k, hk, heq⟩; cases heq; exact hiC hk
        · rcases Finset.mem_image.mp h4 with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
    let fW : (∀ idx : ↥({Sum.inl i} : Finset (PrimIdx H)), sch.PrimCoord idx.1) → (Fin sch.L → sch.F) :=
      fun p => p ⟨Sum.inl i, Finset.mem_singleton_self _⟩
    let fDZ : (∀ idx : ↥dIdx, sch.PrimCoord idx.1) →
        (((∀ _ : ↥C, Fin sch.L → sch.F) ×
          (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ j : ↥(Jᶜ), sch.KeyType (eqv.symm j.1).1)) :=
      fun p =>
        ((fun k => p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩,
          fun e => p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩)))⟩),
         fun j => p ⟨Sum.inr (eqv.symm j.1).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩)
    have hind := I2Cond_piDist_eq_zero sch.primDist {Sum.inl i} dIdx ∅
      (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]) fW fDZ
    rw [← sch.dist_eq_piDist] at hind
    change I2Cond sch.dist (sch.W i)
      (fun ω => (sch.D C ω, restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) Jᶜ ω))
      (restrictTuple (fun idx (ω : sch.Omega) => ω idx) ∅) = 0 at hind
    rw [I2Cond_eq_sub, sch.H2Cond_empty_prim, sch.H2Cond_pair_empty_prim] at hind
    have hW := sch.Hq_W i
    unfold Hq at hW
    have hW2 : H2 sch.dist (sch.W i) = (sch.L : ℝ) * log2 sch.q :=
      (div_eq_iff (ne_of_gt hqpos)).mp hW
    linarith
  -- Helper: `L log2 q + f(J) - H_2(W_i | X_i, D_C, Z_{Jᶜ}) ≤ f(univ)`
  have hf_step : ∀ J : Finset (Fin Eic.card),
      (sch.L : ℝ) * log2 sch.q + f J -
        H2Cond sch.dist (sch.W i)
          (fun ω => (sch.X i ω, (sch.D C ω,
            restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) Jᶜ ω))) ≤
      f Finset.univ := by
    intro J
    let ZM (ω : sch.Omega) := restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) Jᶜ ω
    have hle_ZM : H2Cond sch.dist (sch.X i) (fun ω => (sch.D C ω, ZM ω)) ≤
        H2Cond sch.dist (sch.X i) (sch.D C) :=
      H2Cond_comp_right_le sch.dist (sch.X i) _ Prod.fst
    have hW_ind := hW_ind_J J
    have hc1 := H2Cond_pair_left sch.dist (sch.W i) (sch.X i) (fun ω => (sch.D C ω, ZM ω))
    have hc2 := H2Cond_pair_left sch.dist (sch.X i) (sch.W i) (fun ω => (sch.D C ω, ZM ω))
    have hcomm : H2Cond sch.dist (fun ω => (sch.W i ω, sch.X i ω)) (fun ω => (sch.D C ω, ZM ω)) =
        H2Cond sch.dist (fun ω => (sch.X i ω, sch.W i ω)) (fun ω => (sch.D C ω, ZM ω)) := by
      unfold H2Cond; congr 1
      exact H2_eq_of_bij sch.dist _ _
        { toFun := fun t => ((t.1.2, t.1.1), t.2), invFun := fun t => ((t.1.2, t.1.1), t.2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ => rfl)
    have hfeq : H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, (sch.D C ω, ZM ω))) = f J := rfl
    linarith
  -- Drop-`i` sets `DB B` and Keep-`i` sets `PA A`
  let DB (B : ↥Bs) : Finset (Fin Eic.card) :=
    Finset.univ.filter (fun j => Disjoint (eqv.symm j).1.1 B.1)
  let PA (A : ↥As) : Finset (Fin Eic.card) :=
    Finset.univ.filter (fun j => (eqv.symm j).1.1 ∩ A.1 = {i})
  have hdrop : ∀ B : ↥Bs, (sch.L : ℝ) * log2 sch.q + f (DB B) ≤ f Finset.univ := by
    intro B
    rcases hBs B.1 B.2 with ⟨hBcard, hCB, hiB⟩
    have hdet := sch.drop_i_determinacy_le hach.1.1 C i hiC B.1 hBcard hCB hiB
    unfold HqCond at hdet
    have hdet2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ : Finset ↥H.edges).filter (fun e =>
            Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 (B.1 \ C))) ω)) = 0 :=
      (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
    let Mtarget := (Finset.univ : Finset ↥H.edges).filter (fun e =>
      Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 (B.1 \ C))
    let proj : (sch.XType i ×
        (((∀ _ : ↥C, Fin sch.L → sch.F) ×
          (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ j : ↥((DB B)ᶜ), sch.KeyType (eqv.symm j.1).1))) →
        (sch.XType i ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) ×
            (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ e : ↥Mtarget, sch.KeyType e.1)) := fun p =>
      (p.1, p.2.1, fun e =>
        have heEic : e.1 ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp e.2).2.1, (Finset.mem_filter.mp e.2).2.2.1⟩
        have hmem : eqv ⟨e.1, heEic⟩ ∈ (DB B)ᶜ := by
          simp only [DB, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]
          intro hdisj
          exact (Finset.mem_filter.mp e.2).2.2.2 (hdisj.mono_right Finset.sdiff_subset)
        (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEic⟩)) ▸
          p.2.2 ⟨eqv ⟨e.1, heEic⟩, hmem⟩)
    have hcomp : (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) Mtarget ω)) =
        proj ∘ (fun ω => (sch.X i ω, (sch.D C ω,
          restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (DB B)ᶜ ω))) := by
      funext ω; refine Prod.ext rfl (Prod.ext rfl ?_); funext e
      dsimp [proj, restrictTuple]
      have heEic : e.1 ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp e.2).2.1, (Finset.mem_filter.mp e.2).2.2.1⟩
      exact (eqRec_apply (fun x => sch.Z x ω)
        (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEic⟩))).symm
    have hle := H2Cond_comp_right_le sch.dist (sch.W i)
      (fun ω => (sch.X i ω, (sch.D C ω,
        restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (DB B)ᶜ ω))) proj
    rw [← hcomp] at hle
    have hstep := hf_step (DB B)
    linarith [hdet2]
  have hkeep : ∀ A : ↥As, (1 - R2) * ((sch.L : ℝ) * log2 sch.q) + f (PA A) ≤ f Finset.univ := by
    intro A
    rcases hAs A.1 A.2 with ⟨hAcard, hAsub⟩
    have hkb := sch.keep_i_bound hach.1.1 C i hiC A.1 hAcard hAsub
    have hR2 := hach.2.2.1 A.1 (le_of_eq hAcard.symm) i (hAsub (Finset.mem_insert_self i C))
    have hkb2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
        restrictTuple (fun e ω => sch.Z e ω) (Eic \ Eic.filter (fun e => e.1 ∩ A.1 = {i})) ω)) ≤
        R2 * ((sch.L : ℝ) * log2 sch.q) := by
      unfold HqCond Hq at hkb hR2
      rw [div_le_iff₀ hLpos] at hR2
      have h1 := le_trans hkb hR2
      rw [div_le_iff₀ hqpos] at h1
      linarith
    let Ktarget := Eic \ Eic.filter (fun e => e.1 ∩ A.1 = {i})
    let proj : (sch.XType i ×
        (((∀ _ : ↥C, Fin sch.L → sch.F) ×
          (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ j : ↥((PA A)ᶜ), sch.KeyType (eqv.symm j.1).1))) →
        (sch.XType i ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) ×
            (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
          (∀ e : ↥Ktarget, sch.KeyType e.1)) := fun p =>
      (p.1, p.2.1, fun e =>
        have heEic : e.1 ∈ Eic := (Finset.mem_sdiff.mp e.2).1
        have hmem : eqv ⟨e.1, heEic⟩ ∈ (PA A)ᶜ := by
          simp only [PA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]
          intro heq
          exact (Finset.mem_sdiff.mp e.2).2 (Finset.mem_filter.mpr ⟨heEic, heq⟩)
        (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEic⟩)) ▸
          p.2.2 ⟨eqv ⟨e.1, heEic⟩, hmem⟩)
    have hcomp : (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) Ktarget ω)) =
        proj ∘ (fun ω => (sch.X i ω, (sch.D C ω,
          restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (PA A)ᶜ ω))) := by
      funext ω; refine Prod.ext rfl (Prod.ext rfl ?_); funext e
      dsimp [proj, restrictTuple]
      have heEic : e.1 ∈ Eic := (Finset.mem_sdiff.mp e.2).1
      exact (eqRec_apply (fun x => sch.Z x ω)
        (congrArg Subtype.val (Equiv.symm_apply_apply eqv ⟨e.1, heEic⟩))).symm
    have hle := H2Cond_comp_right_le sch.dist (sch.W i)
      (fun ω => (sch.X i ω, (sch.D C ω,
        restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) (PA A)ᶜ ω))) proj
    rw [← hcomp] at hle
    have hstep := hf_step (PA A)
    linarith [hkb2]
  -- Combine `DB` and `PA` into one family indexed by `↥Bs ⊕ ↥As` and apply `polymatroid_shearer_weighted`
  let Fset : ↥Bs ⊕ ↥As → Finset (Fin Eic.card)
    | Sum.inl B => DB B
    | Sum.inr A => PA A
  let w : ↥Bs ⊕ ↥As → ℝ
    | Sum.inl B => (1 - lam) * μB B
    | Sum.inr A => lam * μA A
  have hw_nn : ∀ t : ↥Bs ⊕ ↥As, 0 ≤ w t := by
    rintro (B | A)
    · exact mul_nonneg (by linarith) (hμB_nn B)
    · exact mul_nonneg hlam0 (hμA_nn A)
  have hcov : ∀ j : Fin Eic.card, θ ≤ ∑ t : ↥Bs ⊕ ↥As, if j ∈ Fset t then w t else 0 := by
    intro j
    rw [Fintype.sum_sum_type]
    have h1 : (∑ B : ↥Bs, if j ∈ DB B then (1 - lam) * μB B else 0) =
        (1 - lam) * ∑ B : ↥Bs, if Disjoint (eqv.symm j).1.1 B.1 then μB B else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases h : Disjoint (eqv.symm j).1.1 B.1 <;> simp [DB, h]
    have h2 : (∑ A : ↥As, if j ∈ PA A then lam * μA A else 0) =
        lam * ∑ A : ↥As, if (eqv.symm j).1.1 ∩ A.1 = {i} then μA A else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases h : (eqv.symm j).1.1 ∩ A.1 = {i} <;> simp [PA, h]
    change θ ≤ (∑ B : ↥Bs, if j ∈ DB B then (1 - lam) * μB B else 0) +
        (∑ A : ↥As, if j ∈ PA A then lam * μA A else 0)
    rw [h1, h2]
    have he := Finset.mem_filter.mp (eqv.symm j).2
    exact hθ (eqv.symm j).1 he.2.1 he.2.2
  have hsh := polymatroid_shearer_weighted hf_poly Fset w hw_nn θ hcov
  have hsum_drop : (1 - lam) * ((sch.L : ℝ) * log2 sch.q) +
      ∑ B : ↥Bs, ((1 - lam) * μB B) * f (DB B) ≤ (1 - lam) * f Finset.univ := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ↥Bs)) fun B _ =>
      mul_le_mul_of_nonneg_left (hdrop B) (mul_nonneg (show 0 ≤ 1 - lam by linarith) (hμB_nn B))
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hμB_sum,
      mul_one] at h
    linarith
  have hsum_keep : lam * ((1 - R2) * ((sch.L : ℝ) * log2 sch.q)) +
      ∑ A : ↥As, (lam * μA A) * f (PA A) ≤ lam * f Finset.univ := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ↥As)) fun A _ =>
      mul_le_mul_of_nonneg_left (hkeep A) (mul_nonneg hlam0 (hμA_nn A))
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hμA_sum,
      mul_one] at h
    linarith
  have hsh' : θ * f Finset.univ ≤
      (∑ B : ↥Bs, ((1 - lam) * μB B) * f (DB B)) + ∑ A : ↥As, (lam * μA A) * f (PA A) := by
    rwa [Fintype.sum_sum_type] at hsh
  have hcomb : (1 - lam * R2) * ((sch.L : ℝ) * log2 sch.q) ≤ (1 - θ) * f Finset.univ := by
    linarith
  have h1θ_nn : 0 ≤ 1 - θ := by
    -- If `Eic` is empty, `θ` can be arbitrary; wait: if `Eic` is empty then `f(univ) = 0`!
    by_cases hE : Eic.Nonempty
    · obtain ⟨e0, he0⟩ := hE
      have he0' := Finset.mem_filter.mp he0
      have hθle := hθ e0 he0'.2.1 he0'.2.2
      have hb1 : (∑ B : ↥Bs, if Disjoint e0.1 B.1 then μB B else 0) ≤ 1 := by
        calc _ ≤ ∑ B : ↥Bs, μB B := Finset.sum_le_sum fun B _ => by split_ifs <;> linarith [hμB_nn B]
          _ = 1 := hμB_sum
      have ha1 : (∑ A : ↥As, if e0.1 ∩ A.1 = {i} then μA A else 0) ≤ 1 := by
        calc _ ≤ ∑ A : ↥As, μA A := Finset.sum_le_sum fun A _ => by split_ifs <;> linarith [hμA_nn A]
          _ = 1 := hμA_sum
      nlinarith
    · -- If `Eic` is empty, `1 - lam * R2 ≤ 0` would contradict or `R2 ≥ 1/d`; wait: actually
      -- `f(univ) = 0` forces `(1 - lam * R2) * L log2 q ≤ 0`, impossible? Wait: `lam * R2 ≥ 1`!
      -- Wait: if `Eic = ∅`, then `L log2 q ≤ R2 * L log2 q` from Keep-`i` (or `Drop-i` gives `L ≤ 0`!).
      -- Since `Bs` or `As` is nonempty (`∑ μB = 1`), `hdrop` gives `L log2 q + 0 ≤ 0`, contradiction!
      exfalso
      have hBs_ne : Bs.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have : (∑ B : ↥Bs, μB B) = 0 := by
          rw [Finset.sum_eq_zero]; intro B _; exact absurd B.2 (by simp [hne])
        linarith
      obtain ⟨B0, hB0⟩ := hBs_ne
      have hd0 := hdrop ⟨B0, hB0⟩
      have hEmpty : Eic = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
      have hEq : DB ⟨B0, hB0⟩ = Finset.univ := by
        ext j; exact absurd (eqv.symm j).2 (by simp [hEmpty])
      rw [hEq] at hd0; linarith
  have hfinal : (1 - lam * R2) * ((sch.L : ℝ) * log2 sch.q) ≤
      (1 - θ) * (R1 * ((sch.L : ℝ) * log2 sch.q)) :=
    le_trans hcomb (mul_le_mul_of_nonneg_left hf_univ_le h1θ_nn)
  have hdiv : 1 - lam * R2 ≤ (1 - θ) * R1 := by
    have : (1 - lam * R2) * ((sch.L : ℝ) * log2 sch.q) ≤
        ((1 - θ) * R1) * ((sch.L : ℝ) * log2 sch.q) := by linarith
    exact le_of_mul_le_mul_right this hLqpos
  linarith

/-- **Theorem 6, Part 1 — Graph Specialization**:
    On any graph `G` (every edge has size 2) with `δ := |E_{i, C}| ≥ K - U`,
    `(δ - (K - U)) R_1 + δ R_2 ≥ δ`. -/
theorem thm_separator_graph_degree_tradeoff {K U T : ℕ} {H : Hypergraph K}
    (hgraph : ∀ e ∈ H.edges, e.card = 2)
    (hTU : T < U) (hUK : U < K)
    (sch : SecAggScheme H U T) {R1 R2 : ℝ} {Re : ↥H.edges → ℝ}
    (hach : sch.AchievesRates R1 R2 Re)
    (i : Fin K) (C : Finset (Fin K)) (hCT : C.card ≤ T) (hiC : i ∉ C)
    (hdeg : K - U ≤ ((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1)).card) :
    let δ : ℝ := (((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1)).card : ℝ)
    (δ - ((K - U : ℕ) : ℝ)) * R1 + δ * R2 ≥ δ := by
  intro δ
  let Eic := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1)
  -- Neighbors of `i` in `G_C`: for each `e ∈ Eic`, `e.1 = {i, v}` with `v ∈ H_C \ {i}`
  let N : Finset (Fin K) := (Hypergraph.honestUsers C).erase i |>.filter (fun v => ({i, v} : Finset (Fin K)) ∈ H.edges)
  have hN_card : N.card = Eic.card := by
    refine Finset.card_bij (fun v hv => ⟨{i, v}, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      have hv1 := Finset.mem_filter.mp hv
      have hv2 := Finset.mem_erase.mp hv1.1
      have hvC : v ∉ C := (Finset.mem_sdiff.mp hv2.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self i {v}⟩
      rw [Finset.disjoint_left]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiC
      · rw [Finset.mem_singleton.mp hx']; exact hvC
    · intro v1 hv1 v2 hv2 heq
      have hset : ({i, v1} : Finset (Fin K)) = {i, v2} := congrArg Subtype.val heq
      have hv1i : v1 ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hv1).1).1
      have hmem : v1 ∈ ({i, v2} : Finset (Fin K)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v1)
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hv1i)
    · intro e he
      have he' := Finset.mem_filter.mp he
      have hcard2 : e.1.card = 2 := hgraph e.1 e.2
      have herase : (e.1.erase i).card = 1 := by rw [Finset.card_erase_of_mem he'.2.2, hcard2]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp herase
      have hve : v ∈ e.1.erase i := hv ▸ Finset.mem_singleton_self v
      have hvi : v ≠ i := (Finset.mem_erase.mp hve).1
      have hve1 : v ∈ e.1 := Finset.mem_of_mem_erase hve
      have heq : e.1 = {i, v} := by
        ext x; constructor
        · intro hx
          by_cases hxi : x = i
          · subst hxi; exact Finset.mem_insert_self _ _
          · have : x ∈ e.1.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
            rw [hv, Finset.mem_singleton] at this; subst this
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact he'.2.2
          · rw [Finset.mem_singleton.mp hx']; exact hve1
      have hvN : v ∈ N := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvi,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp he'.2.1 hve1⟩⟩, ?_⟩
        rw [← heq]; exact e.2
      exact ⟨v, hvN, Subtype.ext heq.symm⟩
  -- Drop `(K - U)` neighbors of `i` in `G_C`: `As = {univ \ D | D ∈ N.powersetCard (K - U)}`
  let Ds := N.powersetCard (K - U)
  let As := Ds.image (fun D => Finset.univ \ D)
  have hAs_spec : ∀ A ∈ As, A.card = U ∧ insert i C ⊆ A := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨D, hD, rfl⟩
    have hDsub := (Finset.mem_powersetCard.mp hD).1
    have hDcard := (Finset.mem_powersetCard.mp hD).2
    refine ⟨?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hDcard]
      omega
    · intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxD => ?_⟩
      have hxN := hDsub hxD
      have hx1 := Finset.mem_erase.mp (Finset.mem_filter.mp hxN).1
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact hx1.1 rfl
      · exact (Finset.mem_sdiff.mp hx1.2).2 hxC
  have hDs_pos : 0 < Ds.card := by
    rw [Finset.card_powersetCard, hN_card]; exact Nat.choose_pos hdeg
  have hAs_card : As.card = Ds.card := by
    refine Finset.card_image_of_injOn fun D1 _ D2 _ heq => ?_
    ext x
    have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    tauto
  have hAs_pos : (0 : ℝ) < (As.card : ℝ) := by rw [hAs_card]; exact Nat.cast_pos.mpr hDs_pos
  -- Need one dummy `Bs` (with `lam = 1`, `1 - lam = 0` so `μB` drops out!)
  have hB_ex : ∃ B : Finset (Fin K), B.card = U ∧ C ⊆ B ∧ i ∉ B := by
    have hle : U - C.card ≤ ((Finset.univ.erase i) \ C).card := by
      have hsub : C ⊆ Finset.univ.erase i := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hiC (h ▸ hx), Finset.mem_univ _⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hle
    refine ⟨C ∪ B', ?_, Finset.subset_union_left, ?_⟩
    · have hdisj : Disjoint C B' :=
        Disjoint.mono_right hB'sub disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, hB'card]; omega
    · intro hiU
      rcases Finset.mem_union.mp hiU with hi1 | hi2
      · exact hiC hi1
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB'sub hi2)).1).1 rfl
  obtain ⟨B0, hB0⟩ := hB_ex
  have hθ : ∀ e : ↥H.edges, Disjoint e.1 C → i ∈ e.1 →
      ((K - U : ℕ) : ℝ) / δ ≤
        (1 - (1 : ℝ)) * (∑ B : ↥({B0} : Finset (Finset (Fin K))), if Disjoint e.1 B.1 then (1 : ℝ) else 0) +
        (1 : ℝ) * (∑ A : ↥As, if e.1 ∩ A.1 = {i} then (1 : ℝ) / (As.card : ℝ) else 0) := by
    intro e hdC hie
    simp only [sub_self, zero_mul, zero_add, one_mul]
    have hcard2 : e.1.card = 2 := hgraph e.1 e.2
    have herase : (e.1.erase i).card = 1 := by rw [Finset.card_erase_of_mem hie, hcard2]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp herase
    have hve : v ∈ e.1.erase i := hv ▸ Finset.mem_singleton_self v
    have hvi : v ≠ i := (Finset.mem_erase.mp hve).1
    have hve1 : v ∈ e.1 := Finset.mem_of_mem_erase hve
    have he_eq : e.1 = {i, v} := by
      ext x; constructor
      · intro hx
        by_cases hxi : x = i
        · subst hxi; exact Finset.mem_insert_self _ _
        · have : x ∈ e.1.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
          rw [hv, Finset.mem_singleton] at this; subst this
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hie
        · rw [Finset.mem_singleton.mp hx']; exact hve1
    have hvN : v ∈ N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvi,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdC hve1⟩⟩, ?_⟩
      rw [← he_eq]; exact e.2
    have hcount : (Finset.univ.filter (fun A : ↥As => e.1 ∩ A.1 = {i})).card =
        Nat.choose (Eic.card - 1) (K - U - 1) := by
      have hbij : (Finset.univ.filter (fun A : ↥As => e.1 ∩ A.1 = {i})).card =
          ((N.erase v).powersetCard (K - U - 1)).card := by
        refine Finset.card_bij (fun A _ => (Finset.univ \ A.1).erase v) ?_ ?_ ?_
        · intro A hA
          rcases Finset.mem_image.mp A.2 with ⟨D, hD, hDA⟩
          have hDc : Finset.univ \ A.1 = D := by
            rw [← hDA]; ext x; simp
          rw [hDc]
          have hvD : v ∈ D := by
            by_contra hvD
            have hvA : v ∈ A.1 := by rw [← hDA]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvD⟩
            have hmem : v ∈ ({i} : Finset (Fin K)) :=
              (Finset.mem_filter.mp hA).2 ▸ Finset.mem_inter.mpr ⟨hve1, hvA⟩
            exact hvi (Finset.mem_singleton.mp hmem)
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.mem_powersetCard.mp hD).1, ?_⟩
          rw [Finset.card_erase_of_mem hvD, (Finset.mem_powersetCard.mp hD).2]
        · intro A1 hA1 A2 hA2 heq
          rcases Finset.mem_image.mp A1.2 with ⟨D1, hD1, hDA1⟩
          rcases Finset.mem_image.mp A2.2 with ⟨D2, hD2, hDA2⟩
          have hDc1 : Finset.univ \ A1.1 = D1 := by rw [← hDA1]; ext x; simp
          have hDc2 : Finset.univ \ A2.1 = D2 := by rw [← hDA2]; ext x; simp
          rw [hDc1, hDc2] at heq
          have hvD1 : v ∈ D1 := by
            by_contra hvD
            have hvA : v ∈ A1.1 := by rw [← hDA1]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvD⟩
            exact hvi (Finset.mem_singleton.mp ((Finset.mem_filter.mp hA1).2 ▸ Finset.mem_inter.mpr ⟨hve1, hvA⟩))
          have hvD2 : v ∈ D2 := by
            by_contra hvD
            have hvA : v ∈ A2.1 := by rw [← hDA2]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvD⟩
            exact hvi (Finset.mem_singleton.mp ((Finset.mem_filter.mp hA2).2 ▸ Finset.mem_inter.mpr ⟨hve1, hvA⟩))
          have hD12 : D1 = D2 := by
            rw [← Finset.insert_erase hvD1, ← Finset.insert_erase hvD2, heq]
          exact Subtype.ext (by rw [← hDA1, ← hDA2, hD12])
        · intro D' hD'
          have hD'sub := (Finset.mem_powersetCard.mp hD').1
          have hD'card := (Finset.mem_powersetCard.mp hD').2
          have hvD' : v ∉ D' := fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl
          let D := insert v D'
          have hD : D ∈ Ds := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hvN, hD'sub.trans (Finset.erase_subset _ _)⟩, ?_⟩
            rw [Finset.card_insert_of_notMem hvD', hD'card]; omega
          let A : ↥As := ⟨Finset.univ \ D, Finset.mem_image_of_mem _ hD⟩
          refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · ext x
            simp only [A, he_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl, hxD⟩
              · rfl
              · exact absurd (Finset.mem_insert_self x D') hxD
            · rintro rfl
              refine ⟨Or.inl rfl, fun hiD => ?_⟩
              have hiN := (Finset.mem_powersetCard.mp hD).1 hiD
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp hiN).1).1 rfl
          · have hDc : Finset.univ \ A.1 = D := by ext x; simp [A]
            rw [hDc]; exact Finset.erase_insert hvD'
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hvN, hN_card]
    rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul, mul_one_div,
        hAs_card, Finset.card_powersetCard, hN_card]
    have hdeg' : K - U ≤ Eic.card := hdeg
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; exact Nat.cast_pos.mpr (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose Eic.card (K - U) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hdeg')
    apply le_of_eq
    rw [div_eq_div_iff (ne_of_gt hδ_pos) (ne_of_gt hch_pos)]
    have hnat : (K - U) * Nat.choose Eic.card (K - U) =
        Eic.card * Nat.choose (Eic.card - 1) (K - U - 1) := by
      have h1 := mul_choose_succ (Eic.card - 1) (K - U - 1)
      rw [show Eic.card - 1 + 1 = Eic.card by omega, show K - U - 1 + 1 = K - U by omega] at h1
      linarith
    have hnatR : ((K - U : ℕ) : ℝ) * (Nat.choose Eic.card (K - U) : ℝ) =
        (Eic.card : ℝ) * (Nat.choose (Eic.card - 1) (K - U - 1) : ℝ) := by exact_mod_cast hnat
    dsimp only [δ]; linarith
  have hkd := thm_separator_keep_drop_tradeoff hTU hUK sch hach i C hCT hiC 1 (by norm_num) (by norm_num)
    {B0} (fun B hB => (Finset.mem_singleton.mp hB) ▸ hB0) (fun _ => 1) (fun _ => by norm_num) (by simp)
    As hAs_spec (fun _ => 1 / (As.card : ℝ)) (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hAs_pos)])
    (((K - U : ℕ) : ℝ) / δ) hθ
  have hδ_pos : 0 < δ := by dsimp only [δ]; exact Nat.cast_pos.mpr (by omega)
  have hmul : δ * ((1 - ((K - U : ℕ) : ℝ) / δ) * R1 + 1 * R2) ≥ δ * 1 :=
    mul_le_mul_of_nonneg_left hkd hδ_pos.le
  have hsimp : δ * ((1 - ((K - U : ℕ) : ℝ) / δ) * R1 + 1 * R2) =
      (δ - ((K - U : ℕ) : ℝ)) * R1 + δ * R2 := by
    field_simp [ne_of_gt hδ_pos]
  linarith

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
