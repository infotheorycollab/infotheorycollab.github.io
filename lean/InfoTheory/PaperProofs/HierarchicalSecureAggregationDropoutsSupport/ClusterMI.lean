import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.CommAndAchiev

/-!
# Theorem 2: Cluster Multi-Information, Reconstruction, and Exact `T = 1` Excess Key Rate

Formalizes all three parts of Theorem 2 (`thm:cluster-mi`):
1. **Part 1 (Universal cluster multi-information, Eq. 13)**:
   `∑_{u ∈ B} H_q(Z_{C'_u} | Z_T) ≥ H_q(Z_{F \ T} | Z_T) + L` for arbitrary rates.
2. **Part 2 (Strengthened reconstruction Eq. 16 and universal key bounds on `R_{X_1} = 1`, Eqs. 14–15)**:
   Including the `V₀ = 1` upgrade `d → max(U, V + 1/k)` and greedy chaining for `R_Σ`.
3. **Part 3 (Exact realized excess source-key rate at `T = 1`, Eqs. 16–17)**:
   `R_Σ - R_Z ≥ rec_II(x, y)` on `R_real_cl ∩ {R_{X_1} = 1}`, compactness/subsequence deduction
   `R_Σ ≥ R_Z_lb(x, y) + rec_II(x, y)` on `R_star ∩ {R_{X_1} = 1}`, and the exact `b = 0` value
   `rec_II(1/(U₀V₀ - 1), V₀/(U₀V₀ - 1)) = max(U, V + V₀/(U₀V₀ - 1))`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

section ClusterMIHelpers

variable {U U₀ V V₀ T : ℕ}

/-- Helper: cluster subset `F = ⋃_{u ∈ B} ({u} × C_u)`. -/
def decodingSet (B : Finset (Fin U)) (C_u : Fin U → Finset (Fin V)) : Finset (User U V) :=
  Finset.univ.filter fun i : User U V => i.1 ∈ B ∧ i.2 ∈ C_u i.1

/-- Helper: `H(f(Z_Σ) | W_M, g(Z_Σ)) = H(f(Z_Σ) | g(Z_Σ))` since `W_M` is independent of `Z_Σ`. -/
lemma rvHc_drop_W_all {α β : Type*} [Fintype α] [Fintype β]
    (S : Scheme U U₀ V V₀ T) (fRV : S.Ω → α) (gRV : S.Ω → β)
    (f : S.ZSigmaType → α) (g : S.ZSigmaType → β)
    (hf : fRV = fun ω => f (S.ZSigma_rv ω)) (hg : gRV = fun ω => g (S.ZSigma_rv ω)) :
    rvHc S.dist fRV (fun ω => (S.W_all ω, gRV ω)) =
    rvHc S.dist fRV gRV := by
  subst hf; subst hg
  have h := S.rvHc_drop_indep_W ∅ (fun p => f p.2) (fun p => g p.2)
  let p1 : ((User U V → Fin S.L → S.Fq) × β) →
      ((∀ _ : (Finset.univ \ ∅ : Finset (User U V)), Fin S.L → S.Fq) × β) :=
    fun t => (fun i => t.1 i.1, t.2)
  let p2 : ((∀ _ : (Finset.univ \ ∅ : Finset (User U V)), Fin S.L → S.Fq) × β) →
      ((User U V → Fin S.L → S.Fq) × β) :=
    fun t => (fun i => t.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_empty i⟩⟩, t.2)
  have hle1 := rvHc_cond_comp_le S.dist (fun ω => f (S.ZSigma_rv ω))
    (fun ω => (S.W_all ω, g (S.ZSigma_rv ω))) p1
  have hle2 := rvHc_cond_comp_le S.dist (fun ω => f (S.ZSigma_rv ω))
    (fun ω => (S.W_sub (Finset.univ \ ∅) ω, g (S.ZSigma_rv ω))) p2
  have hfn1 : (fun ω => p1 (S.W_all ω, g (S.ZSigma_rv ω))) =
      (fun ω => (S.W_sub (Finset.univ \ ∅) ω, g (S.ZSigma_rv ω))) := rfl
  have hfn2 : (fun ω => p2 (S.W_sub (Finset.univ \ ∅) ω, g (S.ZSigma_rv ω))) =
      (fun ω => (S.W_all ω, g (S.ZSigma_rv ω))) := rfl
  rw [hfn1] at hle1
  rw [hfn2] at hle2
  exact le_antisymm (hle1.trans h.le) (h.symm.le.trans hle2)

/-- Helper: `H(Z_A | W_M, Z_T) = H(Z_A | Z_T)` since `W_M` is independent of `Z_Σ`. -/
lemma rvHc_Z_sub_drop_W (S : Scheme U U₀ V V₀ T) (A Tset : Finset (User U V)) :
    rvHc S.dist (S.Z_sub A) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) =
    rvHc S.dist (S.Z_sub A) (S.Z_sub Tset) :=
  rvHc_drop_W_all S (S.Z_sub A) (S.Z_sub Tset)
    (fun z i => S.keyAssign i.1 z) (fun z i => S.keyAssign i.1 z) rfl rfl

/-- Helper: `H(Z_A | W_T, Z_T) = H(Z_A | Z_T)` since `W_T` is a function of `W_M ⊥ Z_Σ`. -/
lemma rvHc_Z_sub_drop_WT (S : Scheme U U₀ V V₀ T) (A Tset : Finset (User U V)) :
    rvHc S.dist (S.Z_sub A) (S.K_T Tset) = rvHc S.dist (S.Z_sub A) (S.Z_sub Tset) := by
  have h1 := rvHc_cond_comp_le S.dist (S.Z_sub A) (S.K_T Tset) (fun t => t.2)
  have h2 := rvHc_cond_comp_le S.dist (S.Z_sub A) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    (fun t => (fun i : Tset => t.1 i.1, t.2))
  change rvHc S.dist (S.Z_sub A) (S.K_T Tset) ≤ rvHc S.dist (S.Z_sub A) (S.Z_sub Tset) at h1
  change rvHc S.dist (S.Z_sub A) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ≤
    rvHc S.dist (S.Z_sub A) (S.K_T Tset) at h2
  have h3 := rvHc_Z_sub_drop_W S A Tset
  linarith

/-- **Theorem 2, Part 1 (Universal Cluster Multi-Information, Eq. 13)**:
    For every valid scheme (arbitrary rates), every `B` (`|B| = U₀`), `C_u` (`|C_u u| = V₀` for `u ∈ B`),
    and every `Tset ⊆ F` (`|Tset| ≤ T`):
    `∑_{u ∈ B} H(Z_{C'_u} | Z_T) ≥ H(Z_{F \ T} | Z_T) + L * log₂ q`. -/
theorem thm_cluster_mi_part1 (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀)
    (Tset : Finset (User U V)) (_hT_sub : Tset ⊆ decodingSet B C_u) (hT_card : Tset.card ≤ T) :
    let F := decodingSet B C_u
    rvHc S.dist (S.Z_sub (F \ Tset)) (S.Z_sub Tset) +
        (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
      ∑ u ∈ B, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  intro F
  -- Extend C_u to an admissible pattern P with A_u = C_u on B (and arbitrary V₀-subset outside B)
  have hV_ge : V₀ ≤ (Finset.univ : Finset (Fin V)).card := by simp; omega
  obtain ⟨Av0, _, hAv0⟩ := Finset.exists_subset_card_eq hV_ge
  let A_u' : Fin U → Finset (Fin V) := fun u => if u ∈ B then C_u u else Av0
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := A_u'
      hA := fun u => by dsimp [A_u']; split_ifs with hu; exact le_of_eq (hCu u hu).symm; omega
      B := B
      hB := by omega
      C_u := A_u'
      hC_sub := fun _ _ => Finset.Subset.refl _
      hC_card := fun u hu => by dsimp [A_u']; rw [ite_eq_left hu]; exact le_of_eq (hCu u hu).symm
      D := B
      hD_sub := Finset.Subset.refl _
      hD_card := by omega }
  have hPA_eq : P.A_set = F := by
    ext ⟨u, v⟩
    simp only [AdmissiblePattern.A_set, P, A_u', F, decodingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hv⟩; rw [ite_eq_left hu] at hv; exact ⟨hu, hv⟩
    · rintro ⟨hu, hv⟩; exact ⟨hu, by rw [ite_eq_left hu]; exact hv⟩
  -- Index B by Fin U₀ via Finset.equivFinOfCardEq
  let eB : B ≃ Fin U₀ := B.equivFinOfCardEq hB
  let uOf : Fin U₀ → Fin U := fun j => (eB.symm j).1
  have huOf_mem : ∀ j : Fin U₀, uOf j ∈ B := fun j => (eB.symm j).2
  let C' : Fin U₀ → Finset (User U V) := fun j => (C_u (uOf j)).image (fun v => (uOf j, v)) \ Tset
  let X_rv : ∀ j : Fin U₀, S.Ω → (∀ i : C' j, S.ZType i.1) := fun j => S.Z_sub (C' j)
  let B_rv : Fin U₀ → S.Ω → (S.Y1Type × S.Y2Type) :=
    fun j ω => (S.Y1_rv (uOf j) (C_u (uOf j)) ω, S.Y2_rv (uOf j) (C_u (uOf j)) F ω)
  let Cond : S.Ω → ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
    fun ω => (S.W_all ω, S.Z_sub Tset ω)
  -- Each B_rv j is deterministic given (X_rv j, Cond)
  have hdetB : ∀ j : Fin U₀, ∃ φ : (∀ i : C' j, S.ZType i.1) ×
      ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) → (S.Y1Type × S.Y2Type),
      ∀ ω, B_rv j ω = φ (X_rv j ω, Cond ω) := by
    intro j
    refine ⟨fun t =>
      (S.g1 (uOf j) (C_u (uOf j)) (fun v =>
          let z_v : S.ZType (uOf j, v.1) :=
            if hT' : (uOf j, v.1) ∈ Tset then t.2.2 ⟨(uOf j, v.1), hT'⟩
            else t.1 ⟨(uOf j, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩
          S.f1 (uOf j, v.1) (t.2.1 (uOf j, v.1)) z_v),
       S.g2 (uOf j) (C_u (uOf j)) F (fun v =>
          let z_v : S.ZType (uOf j, v.1) :=
            if hT' : (uOf j, v.1) ∈ Tset then t.2.2 ⟨(uOf j, v.1), hT'⟩
            else t.1 ⟨(uOf j, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩
          S.f2 (uOf j, v.1) (t.2.1 (uOf j, v.1)) z_v F)), fun ω => ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [B_rv, Scheme.Y1_rv, Scheme.X1_rv, Scheme.Z_rv, X_rv, Cond, Scheme.W_all, Scheme.Z_sub]
      congr 1; funext v; split_ifs <;> rfl
    · simp only [B_rv, Scheme.Y2_rv, Scheme.X2_rv, Scheme.Z_rv, X_rv, Cond, Scheme.W_all, Scheme.Z_sub]
      congr 1; funext v; split_ifs <;> rfl
  choose φB hφB using hdetB
  -- Apply cond_multi_info_data_proc!
  have hdp := cond_multi_info_data_proc S.dist X_rv B_rv Cond φB hφB
  -- Relate restrictRV X_rv Finset.univ to S.Z_sub (F \ Tset)
  have hX_eq : rvHc S.dist (restrictRV X_rv Finset.univ) Cond =
      rvHc S.dist (S.Z_sub (F \ Tset)) (S.Z_sub Tset) := by
    let eX : (∀ j : (Finset.univ : Finset (Fin U₀)), ∀ i : C' j.1, S.ZType i.1) ≃
        (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1) :=
      { toFun := fun f ⟨⟨u, v⟩, huv⟩ =>
          have huB : u ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huv).1).2.1
          have hvC : v ∈ C_u u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huv).1).2.2
          have hj : uOf (eB ⟨u, huB⟩) = u := by dsimp [uOf]; simp
          have hmem : (u, v) ∈ C' (eB ⟨u, huB⟩) := by
            rw [Finset.mem_sdiff]; refine ⟨Finset.mem_image.mpr ⟨v, ?_, ?_⟩, (Finset.mem_sdiff.mp huv).2⟩
            · rw [hj]; exact hvC
            · exact Prod.ext hj rfl
          f ⟨eB ⟨u, huB⟩, Finset.mem_univ _⟩ ⟨(u, v), hmem⟩
        invFun := fun g j ⟨i, hi⟩ =>
          have hiF : i ∈ F := by
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hi).1 with ⟨v, hv, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huOf_mem j.1, hv⟩
          g ⟨i, Finset.mem_sdiff.mpr ⟨hiF, (Finset.mem_sdiff.mp hi).2⟩⟩
        left_inv := fun f => by
          funext ⟨j, _⟩ ⟨⟨u, v⟩, huv⟩
          have hu_eq : u = uOf j := by
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp huv).1 with ⟨v', _, hv'⟩
            exact (Prod.mk.inj hv'.symm).1
          subst hu_eq
          dsimp only
          have hj_eq : eB ⟨uOf j, huOf_mem j⟩ = j := eB.apply_symm_apply j
          generalize_proofs hp1 hp2 hp3
          revert hp2 hp3; rw [hj_eq]; intro _ _; rfl
        right_inv := fun g => by funext ⟨⟨u, v⟩, huv⟩; rfl }
    have h1 := rvHc_equiv_left S.dist (restrictRV X_rv Finset.univ) eX Cond
    have hfn : (fun ω => eX (restrictRV X_rv Finset.univ ω)) = S.Z_sub (F \ Tset) := by
      funext ω ⟨⟨u, v⟩, huv⟩; rfl
    rw [hfn] at h1
    rw [← h1]
    exact rvHc_Z_sub_drop_W S (F \ Tset) Tset
  -- Relate each H(X_rv j | Cond) = H(Z_{C' j} | Z_T) and sum over Fin U₀ = sum over B
  have hsumX : (∑ j : Fin U₀, rvHc S.dist (X_rv j) Cond) =
      ∑ u ∈ B, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := by
    have h1 : ∀ j : Fin U₀, rvHc S.dist (X_rv j) Cond = rvHc S.dist (S.Z_sub (C' j)) (S.Z_sub Tset) :=
      fun j => rvHc_Z_sub_drop_W S (C' j) Tset
    simp_rw [h1]
    rw [← Finset.sum_coe_sort B (fun u => rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset))]
    exact Fintype.sum_equiv eB.symm _ _ fun _ => rfl
  -- Relay privacy for each j : Fin U₀: H(B_rv j | Cond) = H(B_rv j | K_T)
  have hrel_j : ∀ j : Fin U₀, rvHc S.dist (B_rv j) Cond = rvHc S.dist (B_rv j) (S.K_T Tset) := by
    intro j
    have hrel := hval.rel_priv P (uOf j) Tset hT_card
    -- B_rv j is a deterministic function of (X1_cluster (uOf j), X2_cluster (uOf j) P.A_set)
    let φ_j : ((Fin V → S.X1Type) ×
        (∀ _ : (Finset.univ.filter fun v : Fin V => (uOf j, v) ∈ P.A_set), S.X2Type)) →
        (S.Y1Type × S.Y2Type) := fun t =>
      (S.g1 (uOf j) (C_u (uOf j)) (fun v => t.1 v.1),
       S.g2 (uOf j) (C_u (uOf j)) F (fun v =>
         t.2 ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           rw [hPA_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huOf_mem j, v.2⟩⟩⟩))
    have hdp_j := rvIc_zero_of_comp_right S.dist S.W_all
      (fun ω => (S.X1_cluster (uOf j) ω, S.X2_cluster (uOf j) P.A_set ω)) φ_j (S.K_T Tset) hrel
    have hfn : (fun ω => φ_j (S.X1_cluster (uOf j) ω, S.X2_cluster (uOf j) P.A_set ω)) = B_rv j := by
      funext ω; refine Prod.ext rfl ?_; simp only [φ_j, B_rv, Scheme.Y2_rv, Scheme.X2_cluster, hPA_eq]
    rw [hfn, rvIc_symm] at hdp_j
    have heq1 := rvHc_eq_of_rvIc_zero S.dist (B_rv j) S.W_all (S.K_T Tset) hdp_j
    -- (W_all, K_T) is equivalent to (W_all, Z_T) = Cond since W_T is deterministic given W_all!
    have heq2 : rvHc S.dist (B_rv j) (fun ω => (S.W_all ω, S.K_T Tset ω)) = rvHc S.dist (B_rv j) Cond := by
      apply le_antisymm
      · let proj1 : ((User U V → Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
            ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) := fun t => (t.1, t.2.2)
        exact rvHc_cond_comp_le S.dist (B_rv j) (fun ω => (S.W_all ω, S.K_T Tset ω)) proj1
      · let lift1 : ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
            ((User U V → Fin S.L → S.Fq) ×
              ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
          fun t => (t.1, (fun i => t.1 i.1, t.2))
        exact rvHc_cond_comp_le S.dist (B_rv j) Cond lift1
    linarith
  -- Server privacy + decodability for A = F:
  -- H(restrictRV B_rv univ | Cond) = H(restrictRV B_rv univ | K_T) - L * log₂ q
  have hsrv_B : rvHc S.dist (restrictRV B_rv Finset.univ) Cond =
      rvHc S.dist (restrictRV B_rv Finset.univ) (S.K_T Tset) -
        (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    have hsrv := hval.srv_priv P Tset hT_card
    -- restrictRV B_rv univ is a deterministic function of (Y1_all P, Y2_B P)
    let φ_srv : ((Fin U → S.Y1Type) × (∀ _ : B, S.Y2Type)) →
        (∀ _ : (Finset.univ : Finset (Fin U₀)), S.Y1Type × S.Y2Type) := fun t j =>
      (t.1 (uOf j.1), t.2 (eB.symm j.1))
    have hdp_s := rvIc_zero_of_comp_right S.dist S.W_all
      (fun ω => (S.Y1_all P ω, S.Y2_B P ω)) φ_srv (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) hsrv
    have hfn : (fun ω => φ_srv (S.Y1_all P ω, S.Y2_B P ω)) = restrictRV B_rv Finset.univ := by
      funext ω ⟨j, _⟩
      refine Prod.ext ?_ ?_
      · simp only [φ_srv, Scheme.Y1_all, P, A_u', restrictRV, B_rv, uOf, ite_eq_left (huOf_mem j)]
      · simp only [φ_srv, Scheme.Y2_B, P, A_u', restrictRV, B_rv, uOf, hPA_eq, ite_eq_left (huOf_mem j)]
    rw [hfn, rvIc_symm] at hdp_s
    have heq1 := rvHc_eq_of_rvIc_zero S.dist (restrictRV B_rv Finset.univ) S.W_all
      (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) hdp_s
    -- Since S_F and W_T are deterministic given W_all, (W_all, (S_F, K_T)) ~ Cond!
    have heq2 : rvHc S.dist (restrictRV B_rv Finset.univ)
        (fun ω => (S.W_all ω, (S.sumSet P.A_set ω, S.K_T Tset ω))) =
        rvHc S.dist (restrictRV B_rv Finset.univ) Cond := by
      apply le_antisymm
      · let proj2 : ((User U V → Fin S.L → S.Fq) ×
            ((Fin S.L → S.Fq) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) →
            ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) := fun t => (t.1, t.2.2.2)
        exact rvHc_cond_comp_le S.dist (restrictRV B_rv Finset.univ)
          (fun ω => (S.W_all ω, (S.sumSet P.A_set ω, S.K_T Tset ω))) proj2
      · let lift2 : ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
            ((User U V → Fin S.L → S.Fq) ×
              ((Fin S.L → S.Fq) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) :=
          fun t => (t.1, (fun l => ∑ i ∈ P.A_set, t.1 i l, (fun i => t.1 i.1, t.2)))
        exact rvHc_cond_comp_le S.dist (restrictRV B_rv Finset.univ) Cond lift2
    -- Decodability: H(S_F | restrictRV B_rv univ, K_T) = 0
    have hdec := hval.dec P
    have hSF_det : rvHc S.dist (S.sumSet P.A_set)
        (fun ω => (restrictRV B_rv Finset.univ ω, S.K_T Tset ω)) = 0 := by
      let φ_dec : ((∀ _ : (Finset.univ : Finset (Fin U₀)), S.Y1Type × S.Y2Type) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          ((∀ _ : B, S.Y1Type) × (∀ _ : B, S.Y2Type)) := fun t =>
        (fun u => (t.1 ⟨eB u, Finset.mem_univ _⟩).1, fun u => (t.1 ⟨eB u, Finset.mem_univ _⟩).2)
      have hle := rvHc_cond_comp_le S.dist (S.sumSet P.A_set)
        (fun ω => (restrictRV B_rv Finset.univ ω, S.K_T Tset ω)) φ_dec
      have hfn_dec : (fun ω => φ_dec (restrictRV B_rv Finset.univ ω, S.K_T Tset ω)) =
          (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) := by
        funext ω; refine Prod.ext (funext fun ⟨u, hu⟩ => ?_) (funext fun ⟨u, hu⟩ => ?_)
        · simp only [φ_dec, restrictRV, B_rv, uOf, Equiv.symm_apply_apply,
            Scheme.Y1_B, P, A_u', ite_eq_left hu]
        · simp only [φ_dec, restrictRV, B_rv, uOf, Equiv.symm_apply_apply,
            Scheme.Y2_D, P, A_u', hPA_eq, ite_eq_left hu]
      rw [hfn_dec] at hle
      linarith [rvHc_nonneg S.dist (S.sumSet P.A_set)
        (fun ω => (restrictRV B_rv Finset.univ ω, S.K_T Tset ω))]
    -- Chain rule on (S_F, restrictRV B_rv univ) | K_T
    have hcr1 := rvHc_chain_rule S.dist (S.sumSet P.A_set) (restrictRV B_rv Finset.univ) (S.K_T Tset)
    have hcr2 := rvHc_chain_rule S.dist (restrictRV B_rv Finset.univ) (S.sumSet P.A_set) (S.K_T Tset)
    have hsw := rvHc_equiv_left S.dist
      (fun ω => (S.sumSet P.A_set ω, restrictRV B_rv Finset.univ ω)) (Equiv.prodComm _ _) (S.K_T Tset)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    -- H(S_F | K_T) = L * log₂ q since |F| = U₀ * V₀ > (U₀ - 1) * V₀ > T ≥ |Tset|
    have hF_card : F.card = U₀ * V₀ := by
      have hbi : F = B.biUnion (fun u => (C_u u).image (fun v => (u, v))) := by
        ext ⟨u, v⟩; simp [F, decodingSet]
      rw [hbi, Finset.card_biUnion]
      · have h1 : ∀ u ∈ B, ((C_u u).image (fun v => (u, v))).card = V₀ := fun u hu => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu u hu]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hB, smul_eq_mul]
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hFne : (P.A_set \ Tset).Nonempty := by
      rw [hPA_eq, Finset.nonempty_iff_ne_empty]
      intro hem
      have hle : F.card ≤ Tset.card := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
      have : (U₀ - 1) * V₀ ≤ U₀ * V₀ := Nat.mul_le_mul_right V₀ (by omega)
      omega
    have hSF_ent := S.rvHc_sumSet_given_K_T P.A_set Tset hFne
    linarith
  -- Subadditivity: H(restrictRV B_rv univ | K_T) ≤ ∑ j, H(B_rv j | K_T)
  have hsubB := rvHc_restrict_subadd S.dist B_rv Finset.univ (S.K_T Tset)
  have hsumB : ∑ j : Fin U₀, rvHc S.dist (B_rv j) Cond =
      ∑ j : Fin U₀, rvHc S.dist (B_rv j) (S.K_T Tset) :=
    Finset.sum_congr rfl fun j _ => hrel_j j
  linarith

/-- Helper: `H(W_M | X, Z_F) = 0` for any `U₀`-cluster decoding set `F = decodingSet B C_u`. -/
lemma lem_recon_det_W (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀) :
    let F := decodingSet B C_u
    rvHc S.dist S.W_all (fun ω => ((fun i : User U V => S.X1_rv i ω), S.Z_sub F ω)) = 0 := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  intro F
  let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
  -- Suffices to show H(W_i | X, Z_F) = 0 for every user i : User U V
  have hsub := rvHc_restrict_subadd S.dist S.W_rv Finset.univ (fun ω => (X ω, S.Z_sub F ω))
  have heqW : rvHc S.dist S.W_all (fun ω => (X ω, S.Z_sub F ω)) =
      rvHc S.dist (restrictRV S.W_rv Finset.univ) (fun ω => (X ω, S.Z_sub F ω)) := by
    let e : (User U V → Fin S.L → S.Fq) ≃
        (∀ _ : (Finset.univ : Finset (User U V)), Fin S.L → S.Fq) :=
      { toFun := fun w i => w i.1
        invFun := fun g i => g ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (rvHc_equiv_left S.dist S.W_all e _).symm
  -- First show H(W_i | X, Z_F) = 0 for i ∈ F by single-user injectivity
  have hdet_in : ∀ i ∈ F, rvHc S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω)) = 0 := by
    intro i hi
    have hinj := S.lem_round1_single_user_inj hadm hval i
    let proj : ((User U V → S.X1Type) × (∀ j : F, S.ZType j.1)) → (S.ZType i × S.X1Type) :=
      fun t => (t.2 ⟨i, hi⟩, t.1 i)
    have hle := rvHc_cond_comp_le S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω)) proj
    change rvHc S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω)) ≤
      rvHc S.dist (S.W_rv i) (fun ω => (S.Z_rv i ω, S.X1_rv i ω)) at hle
    linarith [rvHc_nonneg S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω))]
  -- Hence H(W_F | X, Z_F) = 0
  have hdet_WF : rvHc S.dist (S.W_sub F) (fun ω => (X ω, S.Z_sub F ω)) = 0 := by
    have hs := rvHc_restrict_subadd S.dist S.W_rv F (fun ω => (X ω, S.Z_sub F ω))
    have h0 : ∑ i ∈ F, rvHc S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω)) = 0 :=
      Finset.sum_eq_zero hdet_in
    have heq : rvHc S.dist (S.W_sub F) (fun ω => (X ω, S.Z_sub F ω)) =
        rvHc S.dist (restrictRV S.W_rv F) (fun ω => (X ω, S.Z_sub F ω)) := rfl
    linarith [rvHc_nonneg S.dist (S.W_sub F) (fun ω => (X ω, S.Z_sub F ω))]
  -- Helper: for any admissible pattern P with C_u(u) = C_u u for u ∈ B and D = B,
  -- S_{P.A_set} is deterministic given (W_F, X, Z_F), hence given (X, Z_F)!
  have hdet_SA : ∀ (P : AdmissiblePattern U U₀ V V₀),
      P.D = B → (∀ u ∈ B, P.C_u u = C_u u) →
      rvHc S.dist (S.sumSet P.A_set) (fun ω => (X ω, S.Z_sub F ω)) = 0 := by
    intro P hPD hPC
    have hdec := hval.dec P
    -- Both Y1_B P and Y2_D P are deterministic given (W_F, (X, Z_F))!
    let φP : ((∀ _ : F, Fin S.L → S.Fq) × ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1))) →
        ((∀ _ : P.B, S.Y1Type) × (∀ _ : P.D, S.Y2Type)) := fun t =>
      (fun u => S.g1 u.1 (P.A_u u.1) (fun v => t.2.1 (u.1, v.1)),
       fun u =>
         have huB : u.1 ∈ B := hPD ▸ u.2
         S.g2 u.1 (P.C_u u.1) P.A_set (fun v =>
           have hvC : v.1 ∈ C_u u.1 := (hPC u.1 huB) ▸ v.2
           have hmem : (u.1, v.1) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, hvC⟩
           S.f2 (u.1, v.1) (t.1 ⟨(u.1, v.1), hmem⟩) (t.2.2 ⟨(u.1, v.1), hmem⟩) P.A_set))
    have hle := rvHc_cond_comp_le S.dist (S.sumSet P.A_set)
      (fun ω => (S.W_sub F ω, (X ω, S.Z_sub F ω))) φP
    have hfn : (fun ω => φP (S.W_sub F ω, (X ω, S.Z_sub F ω))) =
        (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) := by
      funext ω; refine Prod.ext rfl (funext fun ⟨u, hu⟩ => rfl)
    rw [hfn] at hle
    have h0 : rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.W_sub F ω, (X ω, S.Z_sub F ω))) = 0 := by
      linarith [rvHc_nonneg S.dist (S.sumSet P.A_set) (fun ω => (S.W_sub F ω, (X ω, S.Z_sub F ω)))]
    exact rvHc_zero_of_trans S.dist (S.sumSet P.A_set) (S.W_sub F)
      (fun ω => (X ω, S.Z_sub F ω)) h0 hdet_WF
  -- Now for any i ∉ F:
  have hdet_all : ∀ i : User U V, rvHc S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω)) = 0 := by
    intro i
    by_cases hiF : i ∈ F
    · exact hdet_in i hiF
    · -- Pattern P₁: B₁ = Finset.univ, A_u = Finset.univ, C_u on B = C_u u (else univ), D = B
      let P1 : AdmissiblePattern U U₀ V V₀ :=
        { A_u := fun _ => Finset.univ
          hA := fun _ => by simp; omega
          B := Finset.univ
          hB := by simp; omega
          C_u := fun u => if u ∈ B then C_u u else Finset.univ
          hC_sub := fun _ _ => Finset.subset_univ _
          hC_card := fun u _ => by split_ifs with hu; exact le_of_eq (hCu u hu).symm; (simp; omega)
          D := B
          hD_sub := Finset.subset_univ _
          hD_card := by omega }
      -- Pattern P₂: same as P₁ except erase i.2 from A_u i.1 (valid since V > V₀ and i ∉ F!)
      let A2 : Fin U → Finset (Fin V) := fun u =>
        if u = i.1 then Finset.univ.erase i.2 else Finset.univ
      let P2 : AdmissiblePattern U U₀ V V₀ :=
        { A_u := A2
          hA := fun u => by
            dsimp [A2]; split_ifs
            · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
            · simp; omega
          B := Finset.univ
          hB := by simp; omega
          C_u := fun u => if u ∈ B then C_u u else Finset.univ.erase i.2
          hC_sub := fun u _ => by
            dsimp [A2]; split_ifs with hu1 hu2
            · intro v hv; rw [Finset.mem_erase]
              refine ⟨fun hvi => hiF ?_, Finset.mem_univ _⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2 ▸ hu1, hvi ▸ (hu2 ▸ hv)⟩
            · exact Finset.subset_univ _
            · exact Finset.Subset.refl _
            · exact Finset.subset_univ _
          hC_card := fun u _ => by
            split_ifs with hu
            · exact le_of_eq (hCu u hu).symm
            · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
          D := B
          hD_sub := Finset.subset_univ _
          hD_card := by omega }
      have h1 := hdet_SA P1 rfl (fun u hu => by dsimp [P1]; rw [ite_eq_left hu])
      have h2 := hdet_SA P2 rfl (fun u hu => by dsimp [P2]; rw [ite_eq_left hu])
      -- W_i = S_{P1.A_set} - S_{P2.A_set}!
      have hP1A : P1.A_set = Finset.univ := by ext x; simp [AdmissiblePattern.A_set, P1]
      have hP2A : P2.A_set = Finset.univ.erase i := by
        ext ⟨u, v⟩
        simp only [AdmissiblePattern.A_set, P2, A2, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_eq]
        by_cases hu : u = i.1
        · subst hu; simp [Prod.ext_iff]
        · simp [hu, Prod.ext_iff]
      have hdiff : ∀ ω, S.W_rv i ω = fun l => S.sumSet P1.A_set ω l - S.sumSet P2.A_set ω l := by
        intro ω; funext l
        rw [hP1A, hP2A]
        simp only [Scheme.sumSet, Scheme.W_rv]
        rw [← Finset.add_sum_erase Finset.univ (fun k => ω.1 k l) (Finset.mem_univ i)]
        ring
      have hpair0 : rvHc S.dist (fun ω => (S.sumSet P1.A_set ω, S.sumSet P2.A_set ω))
          (fun ω => (X ω, S.Z_sub F ω)) = 0 := by
        have hcr := rvHc_chain_rule S.dist (S.sumSet P1.A_set) (S.sumSet P2.A_set)
          (fun ω => (X ω, S.Z_sub F ω))
        have hle := rvHc_conditioning_reduces S.dist (S.sumSet P2.A_set) (S.sumSet P1.A_set)
          (fun ω => (X ω, S.Z_sub F ω))
        have hnn := rvHc_nonneg S.dist (fun ω => (S.sumSet P1.A_set ω, S.sumSet P2.A_set ω))
          (fun ω => (X ω, S.Z_sub F ω))
        linarith
      have hleW := rvHc_comp_le S.dist (fun ω => (S.sumSet P1.A_set ω, S.sumSet P2.A_set ω))
        (fun p l => p.1 l - p.2 l) (fun ω => (X ω, S.Z_sub F ω))
      have hfnW : (fun ω => (fun p l => p.1 l - p.2 l) (S.sumSet P1.A_set ω, S.sumSet P2.A_set ω)) =
          S.W_rv i := funext fun ω => (hdiff ω).symm
      rw [hfnW] at hleW
      linarith [rvHc_nonneg S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω))]
  have hsum0 : ∑ i : User U V, rvHc S.dist (S.W_rv i) (fun ω => (X ω, S.Z_sub F ω)) = 0 :=
    Finset.sum_eq_zero fun i _ => hdet_all i
  linarith [rvHc_nonneg S.dist S.W_all (fun ω => (X ω, S.Z_sub F ω))]

/-- **Strengthened Reconstruction Inequality (Eq. 16)**:
    For ANY `B` (`|B| = U₀`), `C_u` (`|C_u u| = V₀` for `u ∈ B`), and ANY `Tset ⊆ F` (`|Tset| ≤ T`):
    `H(Z_{F \ T} | Z_T) ≥ H(X, Z_F | W_M, Z_T) - (UV - |Tset|)(R_{X_1} - 1) * L * log₂ q`. -/
theorem lem_recon_strong (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀)
    (Tset : Finset (User U V)) (_hT_sub : Tset ⊆ decodingSet B C_u) :
    let F := decodingSet B C_u
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) -
        ((U * V - Tset.card : ℕ) : ℝ) * (S.R_X1 - 1) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.Z_sub (F \ Tset)) (S.Z_sub Tset) := by
  intro F X
  -- Chain rule 1: H(W_{M\T}, (X, Z_{F\T}) | K_T) = H(W_{M\T} | K_T) + H(X, Z_{F\T} | W_{M\T}, K_T)
  --   = (UV - |Tset|) * L * log₂ q + H(X, Z_F | W_M, Z_T)
  have hcr1 := rvHc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset))
    (fun ω => (X ω, S.Z_sub (F \ Tset) ω)) (S.K_T Tset)
  have hcr2 := rvHc_chain_rule S.dist (fun ω => (X ω, S.Z_sub (F \ Tset) ω))
    (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset)
  have hsw := rvHc_equiv_left S.dist
    (fun ω => (S.W_sub (Finset.univ \ Tset) ω, (X ω, S.Z_sub (F \ Tset) ω)))
    (Equiv.prodComm _ _) (S.K_T Tset)
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  -- H(W_{M\T} | K_T) = (UV - |Tset|) * L * log₂ q
  have hW_ent : rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset) =
      ((U * V - Tset.card : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    have h1 := S.rvHc_W_sub_given_W_ZSigma (Finset.univ \ Tset) Tset
    have hs1 : (Finset.univ \ Tset) \ Tset = Finset.univ \ Tset := by ext x; simp
    have hcard : (Finset.univ \ Tset : Finset (User U V)).card = U * V - Tset.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hs1, hcard] at h1
    have hle1 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
      (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
      (fun t => (t.1, fun i : Tset => S.keyAssign i.1 t.2))
    change rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
      rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset) at hle1
    have hle2 := rvHc_le_log2_card S.dist (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset)
    have hlogcard : log2 (Fintype.card (∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) : ℝ) =
        ((U * V - Tset.card : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [Fintype.card_fun, Fintype.card_coe, hcard]
      unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]; congr 1; exact S.log2_card_vec
    linarith
  -- H(W_{M\T} | (X, Z_{F\T}), K_T) = 0 by lem_recon_det_W (since Z_F is deterministic given (Z_{F\T}, Z_T))
  have hdetW : rvHc S.dist (S.W_sub (Finset.univ \ Tset))
      (fun ω => ((X ω, S.Z_sub (F \ Tset) ω), S.K_T Tset ω)) = 0 := by
    have hW0 := lem_recon_det_W S hadm hval B hB C_u hCu
    let φ1 : ((User U V → S.X1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1)) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) := fun t =>
      (t.1.1, fun i => if h : i.1 ∈ Tset then t.2.2 ⟨i.1, h⟩
        else t.1.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩)
    have hle1 := rvHc_cond_comp_le S.dist S.W_all
      (fun ω => ((X ω, S.Z_sub (F \ Tset) ω), S.K_T Tset ω)) φ1
    have hfn1 : (fun ω => φ1 ((X ω, S.Z_sub (F \ Tset) ω), S.K_T Tset ω)) =
        (fun ω => (X ω, S.Z_sub F ω)) := by
      funext ω; refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_); simp only [φ1, Scheme.Z_sub, Scheme.K_T]; split_ifs <;> rfl
    rw [hfn1] at hle1
    have hle2 := rvHc_comp_le S.dist S.W_all (fun w (i : (Finset.univ \ Tset : Finset (User U V))) => w i.1)
      (fun ω => ((X ω, S.Z_sub (F \ Tset) ω), S.K_T Tset ω))
    have hfn2 : (fun ω => (fun w (i : (Finset.univ \ Tset : Finset (User U V))) => w i.1) (S.W_all ω)) =
        S.W_sub (Finset.univ \ Tset) := rfl
    rw [hfn2] at hle2
    linarith [rvHc_nonneg S.dist (S.W_sub (Finset.univ \ Tset))
      (fun ω => ((X ω, S.Z_sub (F \ Tset) ω), S.K_T Tset ω))]
  -- H(X, Z_{F\T} | W_{M\T}, K_T) = H(X, Z_F | W_M, Z_T)
  have hXZ_eq : rvHc S.dist (fun ω => (X ω, S.Z_sub (F \ Tset) ω))
      (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) =
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    let eC : ((∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) ≃
        ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
      { toFun := fun t => (fun i => if h : i ∈ Tset then t.2.1 ⟨i, h⟩
          else t.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩, t.2.2)
        invFun := fun t => (fun i => t.1 i.1, (fun i => t.1 i.1, t.2))
        left_inv := fun ⟨wnc, wT, zT⟩ => by
          refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
          · simp [(Finset.mem_sdiff.mp hi).2]
          · simp [hi]
        right_inv := fun ⟨w, zT⟩ => by
          refine Prod.ext (funext fun i => ?_) rfl; dsimp only; split_ifs <;> rfl }
    have h1 := rvHc_cond_equiv S.dist (fun ω => (X ω, S.Z_sub (F \ Tset) ω))
      (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) eC
    have hfnC : (fun ω => eC (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) =
        (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
      funext ω; refine Prod.ext (funext fun i => ?_) rfl
      simp only [eC, Scheme.W_sub, Scheme.K_T, Scheme.W_all, Equiv.coe_fn_mk]; split_ifs <;> rfl
    rw [hfnC] at h1
    -- Given Z_T, (X, Z_{F\T}) and (X, Z_F) are mutually deterministic!
    let toF : ((User U V → S.X1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1)) ×
        ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) := fun t =>
      (t.1.1, fun i => if h : i.1 ∈ Tset then t.2.2 ⟨i.1, h⟩
        else t.1.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩)
    let fromF : ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) ×
        ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        ((User U V → S.X1Type) × (∀ i : (F \ Tset : Finset (User U V)), S.ZType i.1)) := fun t =>
      (t.1.1, fun i => t.1.2 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
    have hd1 : rvHc S.dist (fun ω => (X ω, S.Z_sub F ω))
        (fun ω => ((X ω, S.Z_sub (F \ Tset) ω), (S.W_all ω, S.Z_sub Tset ω))) = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ toF fun ω => by
        refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
        simp only [toF, Scheme.Z_sub]; split_ifs <;> rfl
    have hd2 : rvHc S.dist (fun ω => (X ω, S.Z_sub (F \ Tset) ω))
        (fun ω => ((X ω, S.Z_sub F ω), (S.W_all ω, S.Z_sub Tset ω))) = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ fromF fun _ => rfl
    have hc1 := rvHc_chain_rule S.dist (fun ω => (X ω, S.Z_sub (F \ Tset) ω))
      (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    have hc2 := rvHc_chain_rule S.dist (fun ω => (X ω, S.Z_sub F ω))
      (fun ω => (X ω, S.Z_sub (F \ Tset) ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    have hsw' := rvHc_equiv_left S.dist
      (fun ω => ((X ω, S.Z_sub (F \ Tset) ω), (X ω, S.Z_sub F ω)))
      (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw'
    linarith
  -- Upper bound H(X, Z_{F\T} | K_T) ≤ H(X | K_T) + H(Z_{F\T} | Z_T) ≤ (UV - |Tset|) R_{X_1} L log₂ q + H(Z_{F\T} | Z_T)
  have hcrX := rvHc_chain_rule S.dist X (S.Z_sub (F \ Tset)) (S.K_T Tset)
  have hcondZ := rvHc_conditioning_reduces S.dist (S.Z_sub (F \ Tset)) X (S.K_T Tset)
  have hdropW := rvHc_Z_sub_drop_WT S (F \ Tset) Tset
  have hX_ub : rvHc S.dist X (S.K_T Tset) ≤
      ((U * V - Tset.card : ℕ) : ℝ) * (S.R_X1 * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
    have hle_nc : rvHc S.dist X (S.K_T Tset) ≤
        rvHc S.dist (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset)) (S.K_T Tset) := by
      let ψ : (∀ _ : (Finset.univ \ Tset : Finset (User U V)), S.X1Type) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
          (User U V → S.X1Type) := fun t i =>
        if h : i ∈ Tset then S.f1 i (t.2.1 ⟨i, h⟩) (t.2.2 ⟨i, h⟩)
        else t.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      have hdet : rvHc S.dist X
          (fun ω => (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset) ω, S.K_T Tset ω)) = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ ψ (fun ω => by
          funext i; dsimp only [ψ, X, Scheme.X1_rv, Scheme.K_T, Scheme.Z_rv, restrictRV]; split_ifs <;> rfl)
      have ha := rvHc_chain_rule S.dist (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset)) X (S.K_T Tset)
      have hb := rvHc_chain_rule S.dist X (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset)) (S.K_T Tset)
      have hs := rvHc_equiv_left S.dist
        (fun ω => (X ω, restrictRV (fun i ω => X ω i) (Finset.univ \ Tset) ω))
        (Equiv.prodComm _ _) (S.K_T Tset)
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hs
      have hnn := rvHc_nonneg S.dist (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset))
        (fun ω => (X ω, S.K_T Tset ω))
      linarith
    have hsub := rvHc_restrict_subadd S.dist (fun i ω => X ω i) (Finset.univ \ Tset) (S.K_T Tset)
    have hsum_le : ∑ i ∈ Finset.univ \ Tset, rvHc S.dist (fun ω => X ω i) (S.K_T Tset) ≤
        ((Finset.univ \ Tset).card : ℝ) * log2 (Fintype.card S.X1Type : ℝ) := by
      calc _ ≤ ∑ _i ∈ Finset.univ \ Tset, log2 (Fintype.card S.X1Type : ℝ) :=
            Finset.sum_le_sum fun i _ => rvHc_le_log2_card _ _ _
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ \ Tset : Finset (User U V)).card = U * V - Tset.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hRX : log2 (Fintype.card S.X1Type : ℝ) =
        S.R_X1 * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.R_X1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
    rw [hcard, hRX] at hsum_le
    linarith
  linarith [mul_sub ((U * V - Tset.card : ℕ) : ℝ) S.R_X1 1]

/-- Helper: For any colluder set `J` (`|J| ≤ T`) and any `i ∉ J`, `H(Z_i | Z_J) ≥ L * log₂ q`.
    In particular, `H(Z_T) ≥ |T| * L * log₂ q` for every `|T| ≤ T`. -/
lemma lem_Zi_given_ZJ_ge_L (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (J : Finset (User U V)) (hJ : J.card ≤ T) (i : User U V) (hi : i ∉ J) :
    (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤ rvHc S.dist (S.Z_rv i) (S.Z_sub J) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  -- By relay privacy at relay i.1 with colluder set J, I(W_M; X_i^{(1)} | K_J) = 0,
  -- so H(Z_i | Z_J) = H(Z_i | W_M, Z_J) ≥ H(X_i^{(1)} | W_M, Z_J) = H(X_i^{(1)} | K_J)
  --   ≥ H(X_i^{(1)} | Z_i, W_J, Z_J) ≥ H(W_i | Z_i, W_J, Z_J) = L * log₂ q!
  have h1 : rvHc S.dist (S.X1_rv i) (fun ω => (S.W_all ω, S.Z_sub J ω)) ≤
      rvHc S.dist (S.Z_rv i) (fun ω => (S.W_all ω, S.Z_sub J ω)) := by
    let φ : S.ZType i × ((User U V → Fin S.L → S.Fq) × (∀ j : J, S.ZType j.1)) → S.X1Type :=
      fun t => S.f1 i (t.2.1 i) t.1
    have hdet : rvHc S.dist (S.X1_rv i)
        (fun ω => (S.Z_rv i ω, (S.W_all ω, S.Z_sub J ω))) = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ φ (fun _ => rfl)
    have hcr1 := rvHc_chain_rule S.dist (S.Z_rv i) (S.X1_rv i) (fun ω => (S.W_all ω, S.Z_sub J ω))
    have hcr2 := rvHc_chain_rule S.dist (S.X1_rv i) (S.Z_rv i) (fun ω => (S.W_all ω, S.Z_sub J ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (S.Z_rv i ω, S.X1_rv i ω))
      (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub J ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist (S.Z_rv i) (fun ω => (S.X1_rv i ω, (S.W_all ω, S.Z_sub J ω)))
    linarith
  have h2 : rvHc S.dist (S.Z_rv i) (fun ω => (S.W_all ω, S.Z_sub J ω)) =
      rvHc S.dist (S.Z_rv i) (S.Z_sub J) :=
    rvHc_drop_W_all S (S.Z_rv i) (S.Z_sub J)
      (fun z => S.keyAssign i z) (fun z j => S.keyAssign j.1 z) rfl rfl
  -- Relay privacy at u = i.1 with trivial full pattern P0 gives H(X_i^{(1)} | W_M, Z_J) = H(X_i^{(1)} | K_J)
  let P0 : AdmissiblePattern U U₀ V V₀ :=
    { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
      B := Finset.univ, hB := by simp; omega
      C_u := fun _ => Finset.univ, hC_sub := fun _ _ => Finset.Subset.refl _
      hC_card := fun _ _ => by simp; omega
      D := Finset.univ, hD_sub := Finset.Subset.refl _, hD_card := by simp; omega }
  have hrel := hval.rel_priv P0 i.1 J hJ
  have hdp := rvIc_zero_of_comp_right S.dist S.W_all
    (fun ω => (S.X1_cluster i.1 ω, S.X2_cluster i.1 P0.A_set ω)) (fun t => t.1 i.2) (S.K_T J) hrel
  rw [rvIc_symm] at hdp
  have h3 := rvHc_eq_of_rvIc_zero S.dist (S.X1_rv i) S.W_all (S.K_T J) hdp
  have h3' : rvHc S.dist (S.X1_rv i) (fun ω => (S.W_all ω, S.K_T J ω)) =
      rvHc S.dist (S.X1_rv i) (fun ω => (S.W_all ω, S.Z_sub J ω)) := by
    apply le_antisymm
    · let p1 : ((User U V → Fin S.L → S.Fq) ×
          ((∀ _ : J, Fin S.L → S.Fq) × (∀ j : J, S.ZType j.1))) →
          ((User U V → Fin S.L → S.Fq) × (∀ j : J, S.ZType j.1)) := fun t => (t.1, t.2.2)
      exact rvHc_cond_comp_le S.dist (S.X1_rv i) (fun ω => (S.W_all ω, S.K_T J ω)) p1
    · let l1 : ((User U V → Fin S.L → S.Fq) × (∀ j : J, S.ZType j.1)) →
          ((User U V → Fin S.L → S.Fq) ×
            ((∀ _ : J, Fin S.L → S.Fq) × (∀ j : J, S.ZType j.1))) :=
        fun t => (t.1, (fun j => t.1 j.1, t.2))
      exact rvHc_cond_comp_le S.dist (S.X1_rv i) (fun ω => (S.W_all ω, S.Z_sub J ω)) l1
  -- H(X_i^{(1)} | K_J) ≥ H(X_i^{(1)} | W_J, Z_Σ) ≥ H(W_i | W_J, Z_Σ) = L * log₂ q
  have h4 : rvHc S.dist (S.X1_rv i) (fun ω => (S.W_sub J ω, S.ZSigma_rv ω)) ≤
      rvHc S.dist (S.X1_rv i) (S.K_T J) := by
    let p2 : ((∀ _ : J, Fin S.L → S.Fq) × S.ZSigmaType) →
        ((∀ _ : J, Fin S.L → S.Fq) × (∀ j : J, S.ZType j.1)) :=
      fun t => (t.1, fun j => S.keyAssign j.1 t.2)
    exact rvHc_cond_comp_le S.dist (S.X1_rv i) (fun ω => (S.W_sub J ω, S.ZSigma_rv ω)) p2
  have hinj := S.lem_round1_single_user_inj_ZSigma hadm hval i
  have hdetW : rvHc S.dist (S.W_rv i)
      (fun ω => (S.X1_rv i ω, (S.W_sub J ω, S.ZSigma_rv ω))) = 0 := by
    let p3 : S.X1Type × ((∀ _ : J, Fin S.L → S.Fq) × S.ZSigmaType) → (S.ZSigmaType × S.X1Type) :=
      fun t => (t.2.2, t.1)
    have hle := rvHc_cond_comp_le S.dist (S.W_rv i)
      (fun ω => (S.X1_rv i ω, (S.W_sub J ω, S.ZSigma_rv ω))) p3
    linarith [rvHc_nonneg S.dist (S.W_rv i) (fun ω => (S.X1_rv i ω, (S.W_sub J ω, S.ZSigma_rv ω)))]
  have hcr1 := rvHc_chain_rule S.dist (S.X1_rv i) (S.W_rv i) (fun ω => (S.W_sub J ω, S.ZSigma_rv ω))
  have hcr2 := rvHc_chain_rule S.dist (S.W_rv i) (S.X1_rv i) (fun ω => (S.W_sub J ω, S.ZSigma_rv ω))
  have hsw := rvHc_equiv_left S.dist (fun ω => (S.X1_rv i ω, S.W_rv i ω))
    (Equiv.prodComm _ _) (fun ω => (S.W_sub J ω, S.ZSigma_rv ω))
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  have hnn := rvHc_nonneg S.dist (S.X1_rv i) (fun ω => (S.W_rv i ω, (S.W_sub J ω, S.ZSigma_rv ω)))
  have hWi : rvHc S.dist (S.W_rv i) (fun ω => (S.W_sub J ω, S.ZSigma_rv ω)) =
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    have h := S.rvHc_W_sub_given_W_ZSigma {i} J
    have hs : ({i} : Finset (User U V)) \ J = {i} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun hx => ⟨hx, hx ▸ hi⟩⟩
    rw [hs, Finset.card_singleton, Nat.cast_one, one_mul] at h
    let e1 : (∀ _ : ({i} : Finset (User U V)), Fin S.L → S.Fq) ≃ (Fin S.L → S.Fq) :=
      { toFun := fun f => f ⟨i, Finset.mem_singleton_self i⟩
        invFun := fun v _ => v
        left_inv := fun f => by funext ⟨j, hj⟩; have := Finset.mem_singleton.mp hj; subst this; rfl
        right_inv := fun _ => rfl }
    have he := rvHc_equiv_left S.dist (S.W_sub {i}) e1 (fun ω => (S.W_sub J ω, S.ZSigma_rv ω))
    have hfn_e : (fun ω => e1 (S.W_sub {i} ω)) = S.W_rv i := rfl
    rw [hfn_e] at he
    linarith
  linarith

/-- Helper: `H(Z_{Tset}) ≥ |Tset| * L * log₂ q` for every `|Tset| ≤ T`. -/
lemma lem_ZT_ge_card_L (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (Tset : Finset (User U V)) (hT : Tset.card ≤ T) :
    (Tset.card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvH S.dist (S.Z_sub Tset) := by
  induction Tset using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact rvH_nonneg S.dist _
  | insert i J hi ih =>
    have hJ : J.card ≤ T := by rw [Finset.card_insert_of_notMem hi] at hT; omega
    have hih := ih hJ
    have hstep := lem_Zi_given_ZJ_ge_L S hadm hval J hJ i hi
    -- H(Z_{insert i J}) = H(Z_J) + H(Z_i | Z_J)
    have hcr : rvH S.dist (S.Z_sub (insert i J)) = rvH S.dist (S.Z_sub J) + rvHc S.dist (S.Z_rv i) (S.Z_sub J) := by
      let e : (∀ j : (insert i J : Finset (User U V)), S.ZType j.1) ≃
          (S.ZType i × (∀ j : J, S.ZType j.1)) :=
        { toFun := fun f => (f ⟨i, Finset.mem_insert_self i J⟩,
            fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          invFun := fun p ⟨j, hj⟩ =>
            if h : j = i then h ▸ p.1
            else p.2 ⟨j, (Finset.mem_insert.mp hj).resolve_left h⟩
          left_inv := fun f => by
            funext ⟨j, hj⟩; dsimp only; split_ifs with h
            · subst h; rfl
            · rfl
          right_inv := fun ⟨z1, z2⟩ => by
            refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp [hji] }
      have he := rvH_equiv S.dist (S.Z_sub (insert i J)) e
      have hfn_e : (fun ω => e (S.Z_sub (insert i J) ω)) = (fun ω => (S.Z_rv i ω, S.Z_sub J ω)) := rfl
      rw [hfn_e] at he
      unfold rvHc
      linarith
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith

/-- Helper: For any relay `u` with `M_u ∩ Tset = ∅` (`|Tset| ≤ T`) and any `A` with `u ∈ B`
    (full Round-1 arrivals `A_v = M_v` and `C_u ⊆ M_u`),
    `H(X_{M_u}^{(1)}, Y_u^{(2)}(A) | W_M, Z_T) ≥ V * L * log₂ q + H(Y_u^{(2)}(A) | X, K_T)`. -/
lemma lem_relay_untouched_lb (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (P : AdmissiblePattern U U₀ V V₀) (u : Fin U)
    (Tset : Finset (User U V)) (hT : Tset.card ≤ T)
    (hdisj : Disjoint (cluster u) Tset)
    (huB : u ∈ P.B) :
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let Yu2 : S.Ω → S.Y2Type := S.Y2_rv u (P.C_u u) P.A_set
    (V : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
        rvHc S.dist Yu2 (fun ω => (X ω, S.K_T Tset ω)) ≤
      rvHc S.dist (fun ω => (S.X1_cluster u ω, Yu2 ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
  intro X Yu2
  -- By relay-u privacy for (P, Tset): I(W_M; (X1_cluster u, Yu2) | K_T) = 0,
  -- so H(X1_cluster u, Yu2 | W_M, Z_T) = H(X1_cluster u, Yu2 | K_T)
  --   = H(X1_cluster u | K_T) + H(Yu2 | X1_cluster u, K_T)
  --   ≥ H(X1_cluster u | W_T, Z_Σ) + H(Yu2 | X, K_T) ≥ V * L * log₂ q + H(Yu2 | X, K_T)!
  have hrel := hval.rel_priv P u Tset hT
  let φ_u : ((Fin V → S.X1Type) ×
      (∀ _ : (Finset.univ.filter fun v : Fin V => (u, v) ∈ P.A_set), S.X2Type)) →
      ((Fin V → S.X1Type) × S.Y2Type) := fun t =>
    (t.1, S.g2 u (P.C_u u) P.A_set (fun v =>
      t.2 ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, P.hC_sub u huB v.2⟩⟩⟩))
  have hdp := rvIc_zero_of_comp_right S.dist S.W_all
    (fun ω => (S.X1_cluster u ω, S.X2_cluster u P.A_set ω)) φ_u (S.K_T Tset) hrel
  have hfn : (fun ω => φ_u (S.X1_cluster u ω, S.X2_cluster u P.A_set ω)) =
      (fun ω => (S.X1_cluster u ω, Yu2 ω)) := rfl
  rw [hfn, rvIc_symm] at hdp
  have heq1 := rvHc_eq_of_rvIc_zero S.dist (fun ω => (S.X1_cluster u ω, Yu2 ω)) S.W_all (S.K_T Tset) hdp
  have heq2 : rvHc S.dist (fun ω => (S.X1_cluster u ω, Yu2 ω)) (fun ω => (S.W_all ω, S.K_T Tset ω)) =
      rvHc S.dist (fun ω => (S.X1_cluster u ω, Yu2 ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    apply le_antisymm
    · let p1 : ((User U V → Fin S.L → S.Fq) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) := fun t => (t.1, t.2.2)
      exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.K_T Tset ω)) p1
    · let l1 : ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
          ((User U V → Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
        fun t => (t.1, (fun i => t.1 i.1, t.2))
      exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.Z_sub Tset ω)) l1
  have hcr := rvHc_chain_rule S.dist (S.X1_cluster u) Yu2 (S.K_T Tset)
  -- H(Yu2 | X, K_T) ≤ H(Yu2 | X1_cluster u, K_T)
  have hY2_le : rvHc S.dist Yu2 (fun ω => (X ω, S.K_T Tset ω)) ≤
      rvHc S.dist Yu2 (fun ω => (S.X1_cluster u ω, S.K_T Tset ω)) := by
    let pX : ((User U V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        ((Fin V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
      fun t => (fun v => t.1 (u, v), t.2)
    exact rvHc_cond_comp_le S.dist Yu2 (fun ω => (X ω, S.K_T Tset ω)) pX
  -- H(X1_cluster u | K_T) ≥ H(X1_cluster u | W_T, Z_Σ) ≥ H(W_{M_u} | W_T, Z_Σ) = V * L * log₂ q
  have hX1_lb : (V : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.X1_cluster u) (S.K_T Tset) := by
    have hcond : rvHc S.dist (S.X1_cluster u) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
        rvHc S.dist (S.X1_cluster u) (S.K_T Tset) := by
      let pZ : ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
        fun t => (t.1, fun i => S.keyAssign i.1 t.2)
      exact rvHc_cond_comp_le S.dist (S.X1_cluster u) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) pZ
    have hdetW : rvHc S.dist (S.W_sub (cluster u))
        (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
      have hs := rvHc_restrict_subadd S.dist S.W_rv (cluster u)
        (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
      have h0 : ∑ i ∈ cluster u, rvHc S.dist (S.W_rv i)
          (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
        have hinj := S.lem_round1_single_user_inj_ZSigma hadm hval (u, v)
        let p_v : ((Fin V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType)) →
            (S.ZSigmaType × S.X1Type) := fun t => (t.2.2, t.1 v)
        have hle := rvHc_cond_comp_le S.dist (S.W_rv (u, v))
          (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) p_v
        have hfn_p : (fun ω => p_v (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) =
            (fun ω => (S.ZSigma_rv ω, S.X1_rv (u, v) ω)) := rfl
        rw [hfn_p] at hle
        linarith [rvHc_nonneg S.dist (S.W_rv (u, v))
          (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
      have heq : rvHc S.dist (S.W_sub (cluster u))
          (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) =
          rvHc S.dist (restrictRV S.W_rv (cluster u))
          (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) := rfl
      linarith [rvHc_nonneg S.dist (S.W_sub (cluster u))
        (fun ω => (S.X1_cluster u ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
    have hc1 := rvHc_chain_rule S.dist (S.X1_cluster u) (S.W_sub (cluster u))
      (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hc2 := rvHc_chain_rule S.dist (S.W_sub (cluster u)) (S.X1_cluster u)
      (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (S.X1_cluster u ω, S.W_sub (cluster u) ω))
      (Equiv.prodComm _ _) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist (S.X1_cluster u)
      (fun ω => (S.W_sub (cluster u) ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
    have hW_ent := S.rvHc_W_sub_given_W_ZSigma (cluster u) Tset
    have hsdiff : cluster u \ Tset = cluster u := Finset.sdiff_eq_self_of_disjoint hdisj
    have hcard : (cluster (V := V) u).card = V := by
      unfold cluster; rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    rw [hsdiff, hcard] at hW_ent
    linarith
  linarith

/-- Helper: For any `Tset` (`|Tset| ≤ T`) leaving every `M_u \ Tset` nonempty,
    `H(Z_Σ | Z_T) ≥ U * L * log₂ q`, and for any untouched relay `u₀` (`Disjoint (cluster u₀) Tset`),
    `H(Z_Σ | Z_T) ≥ V * L * log₂ q`. -/
lemma lem_XZF_lb_U_V (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀)
    (Tset : Finset (User U V)) (hT_sub : Tset ⊆ decodingSet B C_u) (hT_card : Tset.card ≤ T) :
    let F := decodingSet B C_u
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ∧
    (V : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  intro F X
  -- Every cluster u has M_u \ Tset nonempty since |M_u ∩ F| ≤ V₀ < V
  have hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty := by
    intro u
    by_cases huB : u ∈ B
    · have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by
        rw [hCu u huB, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨(u, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩⟩
      intro hmem; exact hv (Finset.mem_filter.mp (hT_sub hmem)).2.2
    · refine ⟨(u, ⟨0, by omega⟩), Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩⟩
      intro hmem; exact huB (Finset.mem_filter.mp (hT_sub hmem)).2.1
  -- (i) ≥ U * L * log₂ q via lem_round1_UL_bounds on full Round-1 Y
  have hU_lb : (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    have hUL := S.lem_round1_UL_bounds hadm hval (fun _ => Finset.univ) (fun _ => by simp; omega)
      Tset hT_card (fun u => hne u)
    let Y_vec : S.Ω → (Fin U → S.Y1Type) := fun ω u => S.Y1_rv u Finset.univ ω
    have hpriv := S.lem_round1_server_privacy hadm hval (fun _ => Finset.univ) (fun _ => by simp; omega)
      Tset hT_card
    rw [rvIc_symm] at hpriv
    have hY_eq := rvHc_eq_of_rvIc_zero S.dist Y_vec (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset) hpriv
    -- H(Y_vec | W_M, Z_T) = H(Y_vec | W_{M\T}, K_T) = H(Y_vec | K_T) ≥ UL
    have hY_cond : rvHc S.dist Y_vec (fun ω => (S.W_all ω, S.Z_sub Tset ω)) =
        rvHc S.dist Y_vec (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) := by
      apply le_antisymm
      · let p1 : ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
            ((∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) ×
              ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
          fun t => (fun i => t.1 i.1, (fun i => t.1 i.1, t.2))
        exact rvHc_cond_comp_le S.dist Y_vec (fun ω => (S.W_all ω, S.Z_sub Tset ω)) p1
      · let p2 : ((∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
            ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
          fun t => (fun i => if h : i ∈ Tset then t.2.1 ⟨i, h⟩
            else t.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩, t.2.2)
        have h := rvHc_cond_comp_le S.dist Y_vec
          (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) p2
        have hfn : (fun ω => p2 (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) =
            (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
          funext ω; refine Prod.ext (funext fun i => ?_) rfl
          simp only [p2, Scheme.W_sub, Scheme.K_T, Scheme.W_all]; split_ifs <;> rfl
        rw [hfn] at h; exact h
    have hY_le_XZ : rvHc S.dist Y_vec (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ≤
        rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
      let φY : ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) → (Fin U → S.Y1Type) :=
        fun t u => S.g1 u Finset.univ (fun v => t.1 (u, v.1))
      exact rvHc_comp_le S.dist (fun ω => (X ω, S.Z_sub F ω)) φY (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    linarith [hUL.1, hUL.2.1]
  -- (ii) ≥ V * L * log₂ q via an untouched relay u₀ ∉ B
  have hV_lb : (V : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    have hlt : B.card < (Finset.univ : Finset (Fin U)).card := by rw [hB]; simp; omega
    obtain ⟨u₀, _, hu₀B⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hdisj : Disjoint (cluster u₀) Tset := by
      rw [Finset.disjoint_left]; intro i hi hT'
      rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
      exact hu₀B (Finset.mem_filter.mp (hT_sub hT')).2.1
    let P0 : AdmissiblePattern U U₀ V V₀ :=
      { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
        B := Finset.univ, hB := by simp; omega
        C_u := fun _ => Finset.univ, hC_sub := fun _ _ => Finset.Subset.refl _
        hC_card := fun _ _ => by simp; omega
        D := Finset.univ, hD_sub := Finset.Subset.refl _, hD_card := by simp; omega }
    have hrel := lem_relay_untouched_lb S hadm hval P0 u₀ Tset hT_card hdisj (Finset.mem_univ u₀)
    -- Wait: X1_cluster u₀ is a function of X, whereas Yu2 is not needed here!
    -- Even simpler: H(X1_cluster u₀ | W_M, Z_T) ≥ V * L * log₂ q directly!
    have hrel0 := hval.rel_priv P0 u₀ Tset hT_card
    have hdp := rvIc_zero_of_comp_right S.dist S.W_all
      (fun ω => (S.X1_cluster u₀ ω, S.X2_cluster u₀ P0.A_set ω)) Prod.fst (S.K_T Tset) hrel0
    rw [rvIc_symm] at hdp
    have heq1 := rvHc_eq_of_rvIc_zero S.dist (S.X1_cluster u₀) S.W_all (S.K_T Tset) hdp
    have heq2 : rvHc S.dist (S.X1_cluster u₀) (fun ω => (S.W_all ω, S.K_T Tset ω)) =
        rvHc S.dist (S.X1_cluster u₀) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
      apply le_antisymm
      · let p1 : ((User U V → Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
            ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) := fun t => (t.1, t.2.2)
        exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.K_T Tset ω)) p1
      · let l1 : ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
            ((User U V → Fin S.L → S.Fq) ×
              ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
          fun t => (t.1, (fun i => t.1 i.1, t.2))
        exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.Z_sub Tset ω)) l1
    have hX1_le : rvHc S.dist (S.X1_cluster u₀) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ≤
        rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
      let φX1 : ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) → (Fin V → S.X1Type) :=
        fun t v => t.1 (u₀, v)
      exact rvHc_comp_le S.dist (fun ω => (X ω, S.Z_sub F ω)) φX1 (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    have hX1_ge : (V : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (S.X1_cluster u₀) (S.K_T Tset) := by
      have hcond : rvHc S.dist (S.X1_cluster u₀) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (S.X1_cluster u₀) (S.K_T Tset) := by
        let pZ : ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
          fun t => (t.1, fun i => S.keyAssign i.1 t.2)
        exact rvHc_cond_comp_le S.dist (S.X1_cluster u₀) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) pZ
      have hdetW : rvHc S.dist (S.W_sub (cluster u₀))
          (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
        have hs := rvHc_restrict_subadd S.dist S.W_rv (cluster u₀)
          (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
        have h0 : ∑ i ∈ cluster u₀, rvHc S.dist (S.W_rv i)
            (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
          have hinj := S.lem_round1_single_user_inj_ZSigma hadm hval (u₀, v)
          let p_v : ((Fin V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType)) →
              (S.ZSigmaType × S.X1Type) := fun t => (t.2.2, t.1 v)
          have hle := rvHc_cond_comp_le S.dist (S.W_rv (u₀, v))
            (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) p_v
          have hfn_p : (fun ω => p_v (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) =
              (fun ω => (S.ZSigma_rv ω, S.X1_rv (u₀, v) ω)) := rfl
          rw [hfn_p] at hle
          linarith [rvHc_nonneg S.dist (S.W_rv (u₀, v))
            (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
        have heq : rvHc S.dist (S.W_sub (cluster u₀))
            (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) =
            rvHc S.dist (restrictRV S.W_rv (cluster u₀))
            (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) := rfl
        linarith [rvHc_nonneg S.dist (S.W_sub (cluster u₀))
          (fun ω => (S.X1_cluster u₀ ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
      have hc1 := rvHc_chain_rule S.dist (S.X1_cluster u₀) (S.W_sub (cluster u₀))
        (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
      have hc2 := rvHc_chain_rule S.dist (S.W_sub (cluster u₀)) (S.X1_cluster u₀)
        (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (S.X1_cluster u₀ ω, S.W_sub (cluster u₀) ω))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist (S.X1_cluster u₀)
        (fun ω => (S.W_sub (cluster u₀) ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
      have hW_ent := S.rvHc_W_sub_given_W_ZSigma (cluster u₀) Tset
      have hsdiff : cluster u₀ \ Tset = cluster u₀ := Finset.sdiff_eq_self_of_disjoint hdisj
      have hcard : (cluster (V := V) u₀).card = V := by
        unfold cluster; rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      rw [hsdiff, hcard] at hW_ent
      linarith
    linarith
  exact ⟨hU_lb, hV_lb⟩

end ClusterMIHelpers

section Theorem2Part2And3

variable {U U₀ V V₀ T : ℕ}

/-- Helper: Placement I & II lower bounds on `H(X, Z_F | W_M, Z_T)` and `H(Z_Σ | Z_T)`.
    Given `B` (`|B| = U₀`), `C_u` (`|C_u u| = V₀` for `u ∈ B`), `Tset` (`|Tset| = T`) leaving every
    `M_u \ Tset` nonempty, let `B_full ⊆ B` be the `a` relays with `C_u u ⊆ Tset` and `u_part ∈ B \ B_full`
    be the relay with `|(C_u u_part) ∩ Tset| = r` (or `r = 0`), leaving `h - 1` untouched relays in `B`
    (or all `h` untouched when `r = 0` or under Placement II).
    Then:
    1. `∑_{u ∈ B \ B_full} H(Y_u^{(2)} | X, K_T) ≥ δ * L * log₂ q`
    2. `H(Y_{u_part}^{(2)} | X, K_T) ≤ uEff V₀ T S.xRate S.yRate * L * log₂ q`
    3. For any subset `B_untouched ⊆ B \ B_full` of size `m ≥ 1` disjoint from `Tset` on `M_u`,
       there exists `uStar ∈ B_untouched` with
       `H(X_{M_{uStar}}^{(1)}, Y_{uStar}^{(2)} | W_M, Z_T) ≥ (V + posPart (δ - bound_other) / m) * L * log₂ q`. -/
lemma lem_round2_residual_sum (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀)
    (Tset : Finset (User U V)) (hTcard : Tset.card = T)
    (hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty)
    (B_rem : Finset (Fin U)) (_hBrem_sub : B_rem ⊆ B)
    (hfull : ∀ u ∈ B \ B_rem, ∀ v ∈ C_u u, (u, v) ∈ Tset) :
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B
    let δ : ℝ := posPart (1 - ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1))
    δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      ∑ u ∈ B_rem, rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T Tset ω)) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  intro X A_B δ
  have hres := S.lem_round1_residual_uncertainty hadm hval Tset hTcard hne B (by omega)
  -- Build admissible pattern P with full Round-1 arrivals A_u = univ, B = D = B, C_u on B = C_u
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := fun _ => Finset.univ
      hA := fun _ => by simp; omega
      B := B
      hB := by omega
      C_u := fun u => if u ∈ B then C_u u else Finset.univ
      hC_sub := fun _ _ => Finset.subset_univ _
      hC_card := fun u hu => by rw [ite_eq_left hu]; exact le_of_eq (hCu u hu).symm
      D := B
      hD_sub := Finset.Subset.refl _
      hD_card := by omega }
  have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
  -- Y2_D P is deterministic given (restrictRV (fun u => Y2_rv u (C_u u) A_B) B_rem, X, K_T)
  let Y2_rem : S.Ω → (∀ _ : B_rem, S.Y2Type) := fun ω u => S.Y2_rv u.1 (C_u u.1) A_B ω
  have hdet_S : rvHc S.dist (S.sumSet A_B) (fun ω => (Y2_rem ω, (X ω, S.K_T Tset ω))) = 0 := by
    have hdec := hval.dec P
    rw [hPA] at hdec
    let φ : (∀ _ : B_rem, S.Y2Type) ×
        ((User U V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        ((∀ _ : B, S.Y1Type) × (∀ _ : B, S.Y2Type)) := fun t =>
      (fun u => S.g1 u.1 Finset.univ (fun v => t.2.1 (u.1, v.1)),
       fun u =>
         if hu : u.1 ∈ B_rem then t.1 ⟨u.1, hu⟩
         else S.g2 u.1 (C_u u.1) A_B (fun v =>
           have hvT : (u.1, v.1) ∈ Tset := hfull u.1 (Finset.mem_sdiff.mpr ⟨u.2, hu⟩) v.1 v.2
           S.f2 (u.1, v.1) (t.2.2.1 ⟨(u.1, v.1), hvT⟩) (t.2.2.2 ⟨(u.1, v.1), hvT⟩) A_B))
    have hle := rvHc_cond_comp_le S.dist (S.sumSet A_B)
      (fun ω => (Y2_rem ω, (X ω, S.K_T Tset ω))) φ
    have hfn : (fun ω => φ (Y2_rem ω, (X ω, S.K_T Tset ω))) =
        (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) := by
      funext ω; refine Prod.ext rfl (funext fun ⟨u, hu⟩ => ?_)
      simp only [φ, Scheme.Y2_D, P, hPA, ite_eq_left hu]
      split_ifs <;> rfl
    rw [hfn] at hle
    linarith [rvHc_nonneg S.dist (S.sumSet A_B) (fun ω => (Y2_rem ω, (X ω, S.K_T Tset ω)))]
  have hcr1 := rvHc_chain_rule S.dist Y2_rem (S.sumSet A_B) (fun ω => (X ω, S.K_T Tset ω))
  have hcr2 := rvHc_chain_rule S.dist (S.sumSet A_B) Y2_rem (fun ω => (X ω, S.K_T Tset ω))
  have hsw := rvHc_equiv_left S.dist (fun ω => (Y2_rem ω, S.sumSet A_B ω))
    (Equiv.prodComm _ _) (fun ω => (X ω, S.K_T Tset ω))
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  have hnn := rvHc_nonneg S.dist Y2_rem (fun ω => (S.sumSet A_B ω, (X ω, S.K_T Tset ω)))
  have hsub := rvHc_restrict_subadd S.dist (fun u => S.Y2_rv u (C_u u) A_B) B_rem
    (fun ω => (X ω, S.K_T Tset ω))
  have heq_rem : rvHc S.dist Y2_rem (fun ω => (X ω, S.K_T Tset ω)) =
      rvHc S.dist (restrictRV (fun u => S.Y2_rv u (C_u u) A_B) B_rem) (fun ω => (X ω, S.K_T Tset ω)) := rfl
  linarith

/-- Helper: Upper bound `H(Y_u^{(2)}(A) | X, K_T) ≤ min(y, |C_u \ Tset| * x) * L * log₂ q`. -/
lemma lem_Y2_ub_min (S : Scheme U U₀ V V₀ T) (u : Fin U) (Cu : Finset (Fin V))
    (A Tset : Finset (User U V)) :
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let rem : ℕ := (Cu.image (fun v => (u, v)) \ Tset).card
    rvHc S.dist (S.Y2_rv u Cu A) (fun ω => (X ω, S.K_T Tset ω)) ≤
      min S.yRate ((rem : ℝ) * S.xRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  intro X rem
  rw [min_mul_of_nonneg _ _ (le_of_lt S.L_log2_pos)]
  refine le_min ?_ ?_
  · have h1 := rvHc_le_log2_card S.dist (S.Y2_rv u Cu A) (fun ω => (X ω, S.K_T Tset ω))
    have h2 : log2 (Fintype.card S.Y2Type : ℝ) = S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.yRate; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
    linarith
  · let Cnc : Finset (User U V) := Cu.image (fun v => (u, v)) \ Tset
    let X2_nc : S.Ω → (∀ _ : Cnc, S.X2Type) := fun ω i => S.X2_rv i.1 A ω
    have hdet : rvHc S.dist (S.Y2_rv u Cu A) (fun ω => (X2_nc ω, (X ω, S.K_T Tset ω))) = 0 := by
      let φ : (∀ _ : Cnc, S.X2Type) ×
          ((User U V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          S.Y2Type := fun t =>
        S.g2 u Cu A (fun v =>
          if hT' : (u, v.1) ∈ Tset then
            S.f2 (u, v.1) (t.2.2.1 ⟨(u, v.1), hT'⟩) (t.2.2.2 ⟨(u, v.1), hT'⟩) A
          else
            t.1 ⟨(u, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩)
      refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
      simp only [φ, Scheme.Y2_rv, X2_nc, Scheme.X2_rv, Scheme.K_T, Scheme.Z_rv]
      congr 1; funext v; split_ifs <;> rfl
    have hcr1 := rvHc_chain_rule S.dist X2_nc (S.Y2_rv u Cu A) (fun ω => (X ω, S.K_T Tset ω))
    have hcr2 := rvHc_chain_rule S.dist (S.Y2_rv u Cu A) X2_nc (fun ω => (X ω, S.K_T Tset ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (X2_nc ω, S.Y2_rv u Cu A ω))
      (Equiv.prodComm _ _) (fun ω => (X ω, S.K_T Tset ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist X2_nc (fun ω => (S.Y2_rv u Cu A ω, (X ω, S.K_T Tset ω)))
    have hub := rvHc_le_log2_card S.dist X2_nc (fun ω => (X ω, S.K_T Tset ω))
    have hcard : log2 (Fintype.card (∀ _ : Cnc, S.X2Type) : ℝ) =
        (rem : ℝ) * S.xRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [Fintype.card_fun, Fintype.card_coe]
      unfold log2 Scheme.xRate
      push_cast; rw [Real.log_pow, mul_div_assoc, mul_assoc]
      congr 1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
    linarith

/-- Helper: For any `Tset` (`|Tset| ≤ T`) and relay `u` with `C_u u ⊆ M_u`,
    `H(Z_{C'_u} | Z_T) ≥ |C'_u| * L * log₂ q + H(Y_u^{(2)}(A) | X, K_T)` (where `C'_u = C_u u \ Tset`). -/
lemma lem_cluster_key_given_ZT_ge (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (P : AdmissiblePattern U U₀ V V₀) (u : Fin U) (huB : u ∈ P.B)
    (Tset : Finset (User U V)) (hT : Tset.card ≤ T) :
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let C' : Finset (User U V) := (P.C_u u).image (fun v => (u, v)) \ Tset
    (C'.card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
        rvHc S.dist (S.Y2_rv u (P.C_u u) P.A_set) (fun ω => (X ω, S.K_T Tset ω)) ≤
      rvHc S.dist (S.Z_sub C') (S.Z_sub Tset) := by
  intro X C'
  -- By relay-u privacy for (P, Tset):
  -- H(Z_{C'} | Z_T) = H(Z_{C'} | W_M, Z_T) ≥ H(X1_{C'}, Y2_u | W_M, Z_T)
  --   = H(X1_{C'}, Y2_u | K_T) = H(X1_{C'} | K_T) + H(Y2_u | X1_{C'}, K_T)
  --   ≥ |C'| * L * log₂ q + H(Y2_u | X, K_T)!
  let X1_C' : S.Ω → (∀ _ : C', S.X1Type) := fun ω i => S.X1_rv i.1 ω
  let Yu2 : S.Ω → S.Y2Type := S.Y2_rv u (P.C_u u) P.A_set
  have h1 : rvHc S.dist (fun ω => (X1_C' ω, Yu2 ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ≤
      rvHc S.dist (S.Z_sub C') (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    let φ : (∀ i : C', S.ZType i.1) × ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        ((∀ _ : C', S.X1Type) × S.Y2Type) := fun t =>
      (fun i => S.f1 i.1 (t.2.1 i.1) (t.1 i),
       S.g2 u (P.C_u u) P.A_set (fun v =>
         if hT' : (u, v.1) ∈ Tset then S.f2 (u, v.1) (t.2.1 (u, v.1)) (t.2.2 ⟨(u, v.1), hT'⟩) P.A_set
         else S.f2 (u, v.1) (t.2.1 (u, v.1))
           (t.1 ⟨(u, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩) P.A_set))
    have hdet : rvHc S.dist (fun ω => (X1_C' ω, Yu2 ω))
        (fun ω => (S.Z_sub C' ω, (S.W_all ω, S.Z_sub Tset ω))) = 0 := by
      refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
      refine Prod.ext rfl ?_
      simp only [φ, Yu2, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_all, Scheme.Z_sub, Scheme.Z_rv]
      congr 1; funext v; split_ifs <;> rfl
    have hcr1 := rvHc_chain_rule S.dist (S.Z_sub C') (fun ω => (X1_C' ω, Yu2 ω))
      (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    have hcr2 := rvHc_chain_rule S.dist (fun ω => (X1_C' ω, Yu2 ω)) (S.Z_sub C')
      (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (S.Z_sub C' ω, (X1_C' ω, Yu2 ω)))
      (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist (S.Z_sub C')
      (fun ω => ((X1_C' ω, Yu2 ω), (S.W_all ω, S.Z_sub Tset ω)))
    linarith
  have hdrop := rvHc_Z_sub_drop_W S C' Tset
  -- Relay-u privacy
  have hrel := hval.rel_priv P u Tset hT
  let φ_rel : ((Fin V → S.X1Type) ×
      (∀ _ : (Finset.univ.filter fun v : Fin V => (u, v) ∈ P.A_set), S.X2Type)) →
      ((∀ _ : C', S.X1Type) × S.Y2Type) := fun t =>
    (fun i => t.1 i.1.2,
     S.g2 u (P.C_u u) P.A_set (fun v =>
       t.2 ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, P.hC_sub u huB v.2⟩⟩⟩))
  have hdp := rvIc_zero_of_comp_right S.dist S.W_all
    (fun ω => (S.X1_cluster u ω, S.X2_cluster u P.A_set ω)) φ_rel (S.K_T Tset) hrel
  have hfn_rel : (fun ω => φ_rel (S.X1_cluster u ω, S.X2_cluster u P.A_set ω)) =
      (fun ω => (X1_C' ω, Yu2 ω)) := by
    funext ω; refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hi).1 with ⟨v, _, rfl⟩; rfl
  rw [hfn_rel, rvIc_symm] at hdp
  have heq1 := rvHc_eq_of_rvIc_zero S.dist (fun ω => (X1_C' ω, Yu2 ω)) S.W_all (S.K_T Tset) hdp
  have heq2 : rvHc S.dist (fun ω => (X1_C' ω, Yu2 ω)) (fun ω => (S.W_all ω, S.K_T Tset ω)) =
      rvHc S.dist (fun ω => (X1_C' ω, Yu2 ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    apply le_antisymm
    · let p1 : ((User U V → Fin S.L → S.Fq) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) := fun t => (t.1, t.2.2)
      exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.K_T Tset ω)) p1
    · let l1 : ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
          ((User U V → Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
        fun t => (t.1, (fun i => t.1 i.1, t.2))
      exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.Z_sub Tset ω)) l1
  have hcr := rvHc_chain_rule S.dist X1_C' Yu2 (S.K_T Tset)
  have hY2_le : rvHc S.dist Yu2 (fun ω => (X ω, S.K_T Tset ω)) ≤
      rvHc S.dist Yu2 (fun ω => (X1_C' ω, S.K_T Tset ω)) := by
    let pX : ((User U V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        ((∀ _ : C', S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
      fun t => (fun i => t.1 i.1, t.2)
    exact rvHc_cond_comp_le S.dist Yu2 (fun ω => (X ω, S.K_T Tset ω)) pX
  -- H(X1_C' | K_T) ≥ H(W_{C'} | W_T, Z_Σ) = |C'| * L * log₂ q
  have hX1_lb : (C'.card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist X1_C' (S.K_T Tset) := by
    have hcond : rvHc S.dist X1_C' (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
        rvHc S.dist X1_C' (S.K_T Tset) := by
      let pZ : ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
        fun t => (t.1, fun i => S.keyAssign i.1 t.2)
      exact rvHc_cond_comp_le S.dist X1_C' (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) pZ
    have hdetW : rvHc S.dist (S.W_sub C')
        (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
      have hs := rvHc_restrict_subadd S.dist S.W_rv C'
        (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
      have h0 : ∑ i ∈ C', rvHc S.dist (S.W_rv i)
          (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hinj := S.lem_round1_single_user_inj_ZSigma hadm hval i
        let p_i : ((∀ _ : C', S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType)) →
            (S.ZSigmaType × S.X1Type) := fun t => (t.2.2, t.1 ⟨i, hi⟩)
        have hle := rvHc_cond_comp_le S.dist (S.W_rv i)
          (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) p_i
        linarith [rvHc_nonneg S.dist (S.W_rv i)
          (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
      have heq : rvHc S.dist (S.W_sub C') (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) =
          rvHc S.dist (restrictRV S.W_rv C') (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) := rfl
      linarith [rvHc_nonneg S.dist (S.W_sub C') (fun ω => (X1_C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
    have hc1 := rvHc_chain_rule S.dist X1_C' (S.W_sub C') (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hc2 := rvHc_chain_rule S.dist (S.W_sub C') X1_C' (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (X1_C' ω, S.W_sub C' ω))
      (Equiv.prodComm _ _) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist X1_C' (fun ω => (S.W_sub C' ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
    have hW_ent := S.rvHc_W_sub_given_W_ZSigma C' Tset
    have hsdiff : C' \ Tset = C' := by ext x; simp [C']
    rw [hsdiff] at hW_ent
    linarith
  linarith

/-- Helper: Placement II lower bound `H(Z_Σ | Z_{Tset'}) ≥ (V + δ / h) * L * log₂ q`
    for ANY `Tset'` of size `T` that covers `a` full clusters `C_u` in `B` and puts its remaining
    `r` colluders in an outside relay `u₀ ∉ B` (leaving all `h` relays in `B \ B_full` untouched!). -/
lemma lem_ZSigma_lb_placementII (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀)
    (Tset : Finset (User U V)) (hTcard : Tset.card = T)
    (hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty)
    (B_un : Finset (Fin U)) (hBun_sub : B_un ⊆ B) (hBun_card : B_un.card = hParam U₀ V₀ T)
    (hBun_disj : ∀ u ∈ B_un, Disjoint (cluster u) Tset)
    (hfull : ∀ u ∈ B \ B_un, ∀ v ∈ C_u u, (u, v) ∈ Tset) :
    let δ : ℝ := posPart (1 - ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1))
    ((V : ℝ) + δ / (hParam U₀ V₀ T : ℝ)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨_, _, _, hh, _, _, _, _, _⟩ := admissible_facts hadm
  intro δ
  let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
  let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B
  have hsum := lem_round2_residual_sum S hadm hval B hB C_u hCu Tset hTcard hne B_un hBun_sub hfull
  -- By averaging over B_un (card h ≥ 2 > 0), pick uStar ∈ B_un with H(Y2_{uStar} | X, K_T) ≥ δ / h * L log₂ q
  have hBun_ne : B_un.Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∃ u ∈ B_un,
      (δ / (hParam U₀ V₀ T : ℝ)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T Tset ω)) := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ B_un, rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T Tset ω)) <
        ∑ _u ∈ B_un, (δ / (hParam U₀ V₀ T : ℝ)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hBun_ne hno
    rw [Finset.sum_const, nsmul_eq_mul, hBun_card] at hlt
    have hhpos : (0 : ℝ) < (hParam U₀ V₀ T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcancel : (hParam U₀ V₀ T : ℝ) *
        ((δ / (hParam U₀ V₀ T : ℝ)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
        δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      field_simp [ne_of_gt hhpos]
    linarith
  obtain ⟨uStar, huStar, hY2_ge⟩ := hex
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
      B := B, hB := by omega
      C_u := fun u => if u ∈ B then C_u u else Finset.univ
      hC_sub := fun _ _ => Finset.subset_univ _
      hC_card := fun u hu => by rw [ite_eq_left hu]; exact le_of_eq (hCu u hu).symm
      D := B, hD_sub := Finset.Subset.refl _, hD_card := by omega }
  have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
  have hPC : P.C_u uStar = C_u uStar := by dsimp [P]; rw [ite_eq_left (hBun_sub huStar)]
  have hrel := lem_relay_untouched_lb S hadm hval P uStar Tset (by omega) (hBun_disj uStar huStar) (hBun_sub huStar)
  rw [hPA, hPC] at hrel
  -- H(X1_cluster uStar, Y2_{uStar} | W_M, Z_T) ≤ H(Z_Σ | W_M, Z_T) = H(Z_Σ | Z_T)
  have hdet : rvHc S.dist (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω))
      (fun ω => (S.ZSigma_rv ω, (S.W_all ω, S.Z_sub Tset ω))) = 0 := by
    let φ : S.ZSigmaType × ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        ((Fin V → S.X1Type) × S.Y2Type) := fun t =>
      (fun v => S.f1 (uStar, v) (t.2.1 (uStar, v)) (S.keyAssign (uStar, v) t.1),
       S.g2 uStar (C_u uStar) A_B (fun v => S.f2 (uStar, v.1) (t.2.1 (uStar, v.1)) (S.keyAssign (uStar, v.1) t.1) A_B))
    exact rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
  have hcr1 := rvHc_chain_rule S.dist S.ZSigma_rv
    (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
  have hcr2 := rvHc_chain_rule S.dist
    (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω)) S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub Tset ω))
  have hsw := rvHc_equiv_left S.dist
    (fun ω => (S.ZSigma_rv ω, (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω)))
    (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  have hnn := rvHc_nonneg S.dist S.ZSigma_rv
    (fun ω => ((S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω), (S.W_all ω, S.Z_sub Tset ω)))
  have hZdrop : rvHc S.dist S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub Tset ω)) =
      rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) :=
    rvHc_drop_W_all S S.ZSigma_rv (S.Z_sub Tset) id (fun z i => S.keyAssign i.1 z) rfl rfl
  linarith

/-- Helper: Placement I lower bound on `H(X, Z_F | W_M, Z_T)` AND `∑_{u ∈ B} H(Z_{C'_u} | Z_T)`:
    For standard `B₀ = {u < U₀}`, `C_u = {v < V₀}`, `Tset = {(u, v) | (u < a ∧ v < V₀) ∨ (u = a ∧ v < r)}`:
    1. `H(X, Z_F | W_M, Z_T) ≥ (V + posPart (δ - uEff) / (h - 1)) * L * log₂ q`
    2. If `r = 0`, `H(X, Z_F | W_M, Z_T) ≥ (V + δ / h) * L * log₂ q`
    3. `∑_{u ∈ B₀} H(Z_{C'_u} | Z_T) ≥ (k + δ) * L * log₂ q`. -/
lemma lem_placementI_bounds (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) :
    let B₀ : Finset (Fin U) := Finset.univ.filter fun u : Fin U => u.1 < U₀
    let Av : Finset (Fin V) := Finset.univ.filter fun v : Fin V => v.1 < V₀
    let a := aParam V₀ T
    let r := rParam V₀ T
    let F := decodingSet B₀ (fun _ => Av)
    let Tset : Finset (User U V) :=
      Finset.univ.filter fun i : User U V => (i.1.1 < a ∧ i.2.1 < V₀) ∨ (i.1.1 = a ∧ i.2.1 < r)
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let δ : ℝ := posPart (1 - ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1))
    ((V : ℝ) + posPart (δ - uEff V₀ T S.xRate S.yRate) / ((hParam U₀ V₀ T - 1 : ℕ) : ℝ)) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ∧
    (r = 0 → ((V : ℝ) + δ / (hParam U₀ V₀ T : ℝ)) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))) ∧
    ((kParam U₀ V₀ T : ℝ) + δ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      ∑ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, _, _, _⟩ := admissible_facts hadm
  intro B₀ Av a r F Tset X δ
  have hB₀_card : B₀.card = U₀ := by
    have hbij : B₀ = (Finset.univ : Finset (Fin U₀)).image (fun u : Fin U₀ => ⟨u.1, by omega⟩) := by
      ext ⟨u, hu⟩; simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨u, h⟩, Fin.ext rfl⟩, fun ⟨⟨k, hk⟩, h⟩ => by cases h; exact hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun (a b : Fin U₀) h => Fin.ext (congrArg (fun z : Fin U => z.1) h))]; simp
  have hAv_card : Av.card = V₀ := by
    have hbij : Av = (Finset.univ : Finset (Fin V₀)).image (fun v : Fin V₀ => ⟨v.1, by omega⟩) := by
      ext ⟨v, hv⟩; simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨v, h⟩, Fin.ext rfl⟩, fun ⟨⟨k, hk⟩, h⟩ => by cases h; exact hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun (a b : Fin V₀) h => Fin.ext (congrArg (fun z : Fin V => z.1) h))]; simp
  have hT_sub : Tset ⊆ F := by
    intro ⟨u, v⟩ h
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [F, decodingSet, B₀, Av, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  have hT_card : Tset.card = T := by
    let T1 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 < a ∧ i.2.1 < V₀
    let T2 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 = a ∧ i.2.1 < r
    have hTun : Tset = T1 ∪ T2 := by ext i; simp [Tset, T1, T2]
    have hTdisj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [T1, T2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hT1 : T1.card = a * V₀ := by
      have hbij : T1 = ((Finset.univ : Finset (Fin a × Fin V₀))).image
          (fun p => (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)) := by
        ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(⟨u, h1⟩, ⟨v, h2⟩), rfl⟩,
               fun ⟨⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩, h⟩ => by cases h; exact ⟨hu', hv'⟩⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro p q h; ext
        · exact congrArg (fun z : User U V => z.1.1) h
        · exact congrArg (fun z : User U V => z.2.1) h
    have hT2 : T2.card = r := by
      have hbij : T2 = (Finset.univ : Finset (Fin r)).image (fun v => (⟨a, by omega⟩, ⟨v.1, by omega⟩)) := by
        ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨v, h2⟩, by ext; exact h1.symm; rfl⟩,
               fun ⟨⟨v', hv'⟩, h⟩ => by cases h; exact ⟨rfl, hv'⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (congrArg (fun z : User U V => z.2.1) h))]; simp
    rw [hTun, Finset.card_union_of_disjoint hTdisj, hT1, hT2, hdiv]
  have hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty := fun u => by
    refine ⟨(u, ⟨V₀, by omega⟩), Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨⟨V₀, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩⟩
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  let B_rem : Finset (Fin U) := B₀.filter fun u => a ≤ u.1
  let B_un : Finset (Fin U) := B₀.filter fun u => a < u.1
  have hBrem_card : B_rem.card = hParam U₀ V₀ T := by
    have hbij : B_rem = (Finset.univ : Finset (Fin (hParam U₀ V₀ T))).image
        (fun j => ⟨a + j.1, by unfold hParam at *; omega⟩) := by
      ext ⟨u, hu⟩; simp only [B_rem, B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u - a, by unfold hParam; dsimp [a] at *; omega⟩, by ext; dsimp; omega⟩,
             fun ⟨⟨j, hj⟩, h⟩ => by cases h; exact ⟨by unfold hParam at hj; dsimp [a]; omega, by omega⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg (fun z : Fin U => z.1) h; dsimp at this; omega))]; simp
  have hBun_card : B_un.card = hParam U₀ V₀ T - 1 := by
    have hbij : B_un = (Finset.univ : Finset (Fin (hParam U₀ V₀ T - 1))).image
        (fun j => ⟨a + 1 + j.1, by unfold hParam at *; omega⟩) := by
      ext ⟨u, hu⟩; simp only [B_un, B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u - (a + 1), by unfold hParam; dsimp [a] at *; omega⟩, by ext; dsimp; omega⟩,
             fun ⟨⟨j, hj⟩, h⟩ => by cases h; exact ⟨by unfold hParam at hj; dsimp [a]; omega, by omega⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg (fun z : Fin U => z.1) h; dsimp at this; omega))]; simp
  have hfull : ∀ u ∈ B₀ \ B_rem, ∀ v ∈ Av, (u, v) ∈ Tset := fun u hu v hv => by
    simp only [Finset.mem_sdiff, B_rem, B₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Tset, Av, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    left; exact ⟨by omega, hv⟩
  let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B₀
  have hsum := lem_round2_residual_sum S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card)
    Tset hT_card hne B_rem (Finset.filter_subset _ _) hfull
  -- Pattern P for relay-u bounds
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
      B := B₀, hB := by omega
      C_u := fun _ => Av, hC_sub := fun _ _ => Finset.subset_univ _, hC_card := fun _ _ => by omega
      D := B₀, hD_sub := Finset.Subset.refl _, hD_card := by omega }
  have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
  -- Helper: for any u ∈ B₀, (X1_cluster u, Y2_rv u Av A_B) is deterministic given (X, Z_F, W_M, Z_T)
  have hle_XZF : ∀ u ∈ B₀,
      rvHc S.dist (fun ω => (S.X1_cluster u ω, S.Y2_rv u Av A_B ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ≤
        rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    intro u hu
    let φ : ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) ×
        ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        ((Fin V → S.X1Type) × S.Y2Type) := fun t =>
      (fun v => t.1.1 (u, v),
       S.g2 u Av A_B (fun v =>
         S.f2 (u, v.1) (t.2.1 (u, v.1))
           (t.1.2 ⟨(u, v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, v.2⟩⟩) A_B))
    have hdet : rvHc S.dist (fun ω => (S.X1_cluster u ω, S.Y2_rv u Av A_B ω))
        (fun ω => ((X ω, S.Z_sub F ω), (S.W_all ω, S.Z_sub Tset ω))) = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
    have hc1 := rvHc_chain_rule S.dist (fun ω => (X ω, S.Z_sub F ω))
      (fun ω => (S.X1_cluster u ω, S.Y2_rv u Av A_B ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    have hc2 := rvHc_chain_rule S.dist (fun ω => (S.X1_cluster u ω, S.Y2_rv u Av A_B ω))
      (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    have hsw := rvHc_equiv_left S.dist
      (fun ω => ((X ω, S.Z_sub F ω), (S.X1_cluster u ω, S.Y2_rv u Av A_B ω)))
      (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist (fun ω => (X ω, S.Z_sub F ω))
      (fun ω => ((S.X1_cluster u ω, S.Y2_rv u Av A_B ω), (S.W_all ω, S.Z_sub Tset ω)))
    linarith
  -- Part (1): split off u_a = ⟨a, _⟩ from B_rem
  have hpart1 : ((V : ℝ) + posPart (δ - uEff V₀ T S.xRate S.yRate) / ((hParam U₀ V₀ T - 1 : ℕ) : ℝ)) *
      ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    let u_a : Fin U := ⟨a, by omega⟩
    have hua_mem : u_a ∈ B_rem := by simp [B_rem, B₀, u_a]; omega
    have hBun_eq : B_rem.erase u_a = B_un := by
      ext ⟨u, hu⟩; simp only [Finset.mem_erase, B_rem, B_un, B₀, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_eq, Fin.ext_iff, u_a]; omega
    have hsplit : ∑ u ∈ B_rem, rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) =
        rvHc S.dist (S.Y2_rv u_a Av A_B) (fun ω => (X ω, S.K_T Tset ω)) +
        ∑ u ∈ B_un, rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) := by
      rw [← hBun_eq, ← Finset.add_sum_erase _ _ hua_mem]
    have hua_ub := lem_Y2_ub_min S u_a Av A_B Tset
    have hua_rem : (Av.image (fun v => (u_a, v)) \ Tset).card = V₀ - r := by
      have hbij : (Av.image (fun v => (u_a, v)) \ Tset) =
          (Finset.univ : Finset (Fin (V₀ - r))).image (fun j => (u_a, ⟨r + j.1, by omega⟩)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, Av, Tset,
          Finset.mem_filter, Prod.mk.injEq, u_a]
        constructor
        · rintro ⟨⟨v', hv', rfl, rfl⟩, hnot⟩
          have hvr : ¬ (v'.1 < r) := fun h => hnot (Or.inr ⟨rfl, h⟩)
          refine ⟨⟨v'.1 - r, by omega⟩, rfl, ?_⟩
          ext; dsimp; omega
        · rintro ⟨⟨j, hj⟩, rfl, rfl⟩
          refine ⟨⟨⟨r + j, by omega⟩, by dsimp; omega, rfl, rfl⟩, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact lt_irrefl a h1
          · change r + j < r at h2; omega
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg (fun z : User U V => z.2.1) h; dsimp at this; omega))]; simp
    rw [hua_rem] at hua_ub
    have hsum_un : posPart (δ - uEff V₀ T S.xRate S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        ∑ u ∈ B_un, rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) := by
      unfold posPart uEff
      rw [max_mul_of_nonneg _ _ (le_of_lt S.L_log2_pos), zero_mul]
      refine max_le (Finset.sum_nonneg fun u _ => rvHc_nonneg _ _ _) ?_
      linarith
    have hBun_ne : B_un.Nonempty := Finset.card_pos.mp (by omega)
    have hex : ∃ u ∈ B_un,
        (posPart (δ - uEff V₀ T S.xRate S.yRate) / ((hParam U₀ V₀ T - 1 : ℕ) : ℝ)) *
          ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) := by
      by_contra hno; push Not at hno
      have hlt := Finset.sum_lt_sum_of_nonempty hBun_ne hno
      rw [Finset.sum_const, nsmul_eq_mul, hBun_card] at hlt
      have hh1pos : (0 : ℝ) < ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcancel : ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) *
          ((posPart (δ - uEff V₀ T S.xRate S.yRate) / ((hParam U₀ V₀ T - 1 : ℕ) : ℝ)) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
          posPart (δ - uEff V₀ T S.xRate S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        field_simp [ne_of_gt hh1pos]
      linarith
    obtain ⟨uStar, huStar, hY2_ge⟩ := hex
    have huStar_B : uStar ∈ B₀ := (Finset.mem_filter.mp huStar).1
    have hdisj : Disjoint (cluster uStar) Tset := by
      rw [Finset.disjoint_left]; intro i hi hT'
      rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hT'
      have := (Finset.mem_filter.mp huStar).2; omega
    have hrel := lem_relay_untouched_lb S hadm hval P uStar Tset (by omega) hdisj huStar_B
    rw [hPA] at hrel
    have hle := hle_XZF uStar huStar_B
    linarith
  -- Part (2): when r = 0, ALL h relays in B_rem are disjoint from Tset!
  have hpart2 : r = 0 → ((V : ℝ) + δ / (hParam U₀ V₀ T : ℝ)) *
      ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
    intro hr0
    have hBrem_ne : B_rem.Nonempty := Finset.card_pos.mp (by omega)
    have hex : ∃ u ∈ B_rem,
        (δ / (hParam U₀ V₀ T : ℝ)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) := by
      by_contra hno; push Not at hno
      have hlt := Finset.sum_lt_sum_of_nonempty hBrem_ne hno
      rw [Finset.sum_const, nsmul_eq_mul, hBrem_card] at hlt
      have hhpos : (0 : ℝ) < (hParam U₀ V₀ T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcancel : (hParam U₀ V₀ T : ℝ) * ((δ / (hParam U₀ V₀ T : ℝ)) *
          ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) = δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        field_simp [ne_of_gt hhpos]
      linarith
    obtain ⟨uStar, huStar, hY2_ge⟩ := hex
    have huStar_B : uStar ∈ B₀ := (Finset.mem_filter.mp huStar).1
    have hdisj : Disjoint (cluster uStar) Tset := by
      rw [Finset.disjoint_left]; intro i hi hT'
      rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hT'
      have := (Finset.mem_filter.mp huStar).2; omega
    have hrel := lem_relay_untouched_lb S hadm hval P uStar Tset (by omega) hdisj huStar_B
    rw [hPA] at hrel
    have hle := hle_XZF uStar huStar_B
    linarith
  -- Part (3): ∑_{u ∈ B₀} H(Z_{C'_u} | Z_T) ≥ (k + δ) * L * log₂ q
  have hpart3 : ((kParam U₀ V₀ T : ℝ) + δ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      ∑ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := by
    have hsub_sum : ∑ u ∈ B_rem, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
        ∑ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => rvHc_nonneg _ _ _
    have hterm : ∀ u ∈ B_rem,
        ((Av.image (fun v => (u, v)) \ Tset).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
          rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) ≤
        rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := fun u hu => by
      have h := lem_cluster_key_given_ZT_ge S hadm hval P u (Finset.mem_filter.mp hu).1 Tset (by omega)
      rwa [hPA] at h
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_ge
    -- ∑_{u ∈ B_rem} |C'_u| = |F \ Tset| = U₀ * V₀ - T = kParam
    have hcard_sum : (∑ u ∈ B_rem, ((Av.image (fun v => (u, v)) \ Tset).card : ℝ)) = (kParam U₀ V₀ T : ℝ) := by
      have hnat : ∑ u ∈ B_rem, (Av.image (fun v => (u, v)) \ Tset).card = kParam U₀ V₀ T := by
        have hbi : F \ Tset = B_rem.biUnion (fun u => Av.image (fun v => (u, v)) \ Tset) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_sdiff, F, decodingSet, B₀, Av, Tset, B_rem, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hu, hv⟩, hnot⟩
            refine ⟨u, ⟨hu, by omega⟩, ⟨v, hv, rfl, rfl⟩, hnot⟩
          · rintro ⟨u', ⟨hu', _⟩, ⟨v', hv', rfl, rfl⟩, hnot⟩
            exact ⟨⟨hu', hv'⟩, hnot⟩
        rw [← Finset.card_biUnion]
        · rw [← hbi, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hT_card]
          have hFcard : F.card = U₀ * V₀ := by
            have : F = B₀ ×ˢ Av := by ext ⟨u, v⟩; simp [F, decodingSet]
            rw [this, Finset.card_product, hB₀_card, hAv_card]
          rw [hFcard]; rfl
        · intro u₁ _ u₂ _ hne'
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
          exact hne' (Prod.mk.inj heq).1.symm
      exact_mod_cast hnat
    rw [hcard_sum] at hsum_ge
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Helper: cardinality of `{u : Fin N | lo ≤ u.1 ∧ u.1 < hi}` is `hi - lo`. -/
lemma card_fin_range_filter {N : ℕ} (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ N) :
    (Finset.univ.filter fun u : Fin N => lo ≤ u.1 ∧ u.1 < hi).card = hi - lo := by
  have hbij : (Finset.univ.filter fun u : Fin N => lo ≤ u.1 ∧ u.1 < hi) =
      (Finset.univ : Finset (Fin (hi - lo))).image (fun j => ⟨lo + j.1, by omega⟩) := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u - lo, by omega⟩, Fin.ext (by dsimp; omega)⟩,
           fun ⟨⟨j, hj⟩, h⟩ => by cases h; exact ⟨by omega, by omega⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun (a b : Fin (hi - lo)) h =>
    Fin.ext (by have := congrArg (fun z : Fin N => z.1) h; dsimp at this; omega))]
  rw [Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 800000 in
/-- **Theorem 2, Part 2 (Finite-scheme key bounds with `R_{X_1}` slack)** and **Part 2 on `R_star ∩ {R_{X_1} = 1}` (Eqs. 14–15)**. -/
theorem scheme_cluster_mi_part2 (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) :
    let d : ℝ := (dParam U V : ℝ)
    let k : ℝ := (kParam U₀ V₀ T : ℝ)
    let h : ℝ := (hParam U₀ V₀ T : ℝ)
    let r := rParam V₀ T
    let eps : ℝ := ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1)
    let δ : ℝ := posPart (1 - eps)
    let recI_d : ℝ := max (U : ℝ) (max ((V : ℝ) + (if r = 0 then δ else 0) / h)
      ((V : ℝ) + posPart (δ - uEff V₀ T S.xRate S.yRate) / (h - 1)))
    let recII_d : ℝ := max (U : ℝ) (max ((V : ℝ) + δ / h)
      ((V : ℝ) + posPart (δ - uEff V₀ T S.xRate S.yRate) / (h - 1)))
    let d_eff : ℝ := if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δ / k) else d
    max (1 + δ / k) ((1 + recI_d - eps) / k) ≤ S.R_Z ∧
    max (d_eff + (T : ℝ) * max (1 + δ / k) ((d_eff + 1 - eps) / k)) ((T : ℝ) + recII_d) ≤ S.R_Sigma := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, _, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  intro d k h r eps δ recI_d recII_d d_eff
  have hk_pos : (0 : ℝ) < k := by
    have : 1 ≤ kParam U₀ V₀ T := by rw [← hL0]; omega
    exact Nat.cast_pos.mpr (by omega)
  have hLpos := S.L_log2_pos
  have hh1_eq : ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) = h - 1 := Nat.cast_sub (by omega)
  -- Standard B₀ = {u < U₀}, Av = {v < V₀}, F = B₀ × Av
  let B₀ : Finset (Fin U) := Finset.univ.filter fun u : Fin U => u.1 < U₀
  let Av : Finset (Fin V) := Finset.univ.filter fun v : Fin V => v.1 < V₀
  let F := decodingSet B₀ (fun _ => Av)
  have hB₀_card : B₀.card = U₀ := by
    have hbij : B₀ = (Finset.univ : Finset (Fin U₀)).image (fun u : Fin U₀ => ⟨u.1, by omega⟩) := by
      ext ⟨u, hu⟩; simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨u, h⟩, Fin.ext rfl⟩, fun ⟨⟨j, hj⟩, h⟩ => by cases h; exact hj⟩
    rw [hbij, Finset.card_image_of_injective _ (fun (a b : Fin U₀) h => Fin.ext (congrArg (fun z : Fin U => z.1) h))]; simp
  have hAv_card : Av.card = V₀ := by
    have hbij : Av = (Finset.univ : Finset (Fin V₀)).image (fun v : Fin V₀ => ⟨v.1, by omega⟩) := by
      ext ⟨v, hv⟩; simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨v, h⟩, Fin.ext rfl⟩, fun ⟨⟨j, hj⟩, h⟩ => by cases h; exact hj⟩
    rw [hbij, Finset.card_image_of_injective _ (fun (a b : Fin V₀) h => Fin.ext (congrArg (fun z : Fin V => z.1) h))]; simp
  have hFcard : F.card = U₀ * V₀ := by
    have : F = B₀ ×ˢ Av := by ext ⟨u, v⟩; simp [F, decodingSet]
    rw [this, Finset.card_product, hB₀_card, hAv_card]
  -- Placement I colluder set T1 ⊆ F
  let T1 : Finset (User U V) :=
    Finset.univ.filter fun i : User U V => (i.1.1 < aParam V₀ T ∧ i.2.1 < V₀) ∨ (i.1.1 = aParam V₀ T ∧ i.2.1 < r)
  have hT1_sub : T1 ⊆ F := by
    intro ⟨u, v⟩ h1
    simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [F, decodingSet, B₀, Av, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  have hT1_card : T1.card = T := by
    let A1 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 < aParam V₀ T ∧ i.2.1 < V₀
    let A2 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 = aParam V₀ T ∧ i.2.1 < r
    have hTun : T1 = A1 ∪ A2 := by ext i; simp [T1, A1, A2]
    have hTdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hA1 : A1.card = aParam V₀ T * V₀ := by
      have hbij : A1 = ((Finset.univ : Finset (Fin (aParam V₀ T) × Fin V₀))).image
          (fun p => (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)) := by
        ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(⟨u, h1⟩, ⟨v, h2⟩), rfl⟩,
               fun ⟨⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩, h⟩ => by cases h; exact ⟨hu', hv'⟩⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro p q h; ext
        · exact congrArg (fun z : User U V => z.1.1) h
        · exact congrArg (fun z : User U V => z.2.1) h
    have hA2 : A2.card = r := by
      have hbij : A2 = (Finset.univ : Finset (Fin r)).image (fun v => (⟨aParam V₀ T, by omega⟩, ⟨v.1, by omega⟩)) := by
        ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨v, h2⟩, by ext; exact h1.symm; rfl⟩,
               fun ⟨⟨v', hv'⟩, h⟩ => by cases h; exact ⟨rfl, hv'⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (congrArg (fun z : User U V => z.2.1) h))]; simp
    rw [hTun, Finset.card_union_of_disjoint hTdisj, hA1, hA2, hdiv]
  -- Helper: sum of per-cluster key entropies ≤ k * R_Z * L * log₂ q
  have hsum_le_kRZ : ∀ (Tset : Finset (User U V)), Tset ⊆ F → Tset.card = T →
      ∑ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
        ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
    intro Tset hsub _
    have h1 : ∀ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
        ∑ i ∈ Av.image (fun v => (u, v)) \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := fun u _ =>
      rvHc_restrict_subadd S.dist S.Z_rv (Av.image (fun v => (u, v)) \ Tset) (S.Z_sub Tset)
    have hle := Finset.sum_le_sum h1
    have hbi : F \ Tset = B₀.biUnion (fun u => Av.image (fun v => (u, v)) \ Tset) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_sdiff, F, decodingSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, hnot⟩; exact ⟨u, hu, ⟨v, hv, rfl, rfl⟩, hnot⟩
      · rintro ⟨u', hu', ⟨v', hv', rfl, rfl⟩, hnot⟩; exact ⟨⟨hu', hv'⟩, hnot⟩
    rw [hbi, Finset.sum_biUnion]
    · exact hle
    · intro u₁ _ u₂ _ hne'; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
      exact hne' (Prod.mk.inj heq).1.symm
  -- 1. R_Z lower bound
  have hRZ_lb : max (1 + δ / k) ((1 + recI_d - eps) / k) ≤ S.R_Z := by
    have hpI := lem_placementI_bounds S hadm hval
    have hUV := lem_XZF_lb_U_V S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) T1 hT1_sub (by omega)
    have hrec := lem_recon_strong S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) T1 hT1_sub
    have hcmi := thm_cluster_mi_part1 S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) T1 hT1_sub (by omega)
    rw [hT1_card] at hrec
    have hXZ_recI : recI_d * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub T1 ω)) := by
      dsimp only [recI_d]
      rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), max_mul_of_nonneg _ _ (le_of_lt hLpos)]
      refine max_le hUV.1 (max_le ?_ ?_)
      · by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]; exact hpI.2.1 hr0
        · simp only [hr0, ↓reduceIte, zero_div, add_zero]; exact hUV.2
      · rw [← hh1_eq]; exact hpI.1
    have hsum_ub : ∑ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ T1)) (S.Z_sub T1) ≤
        k * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
      have h1 := hsum_le_kRZ T1 hT1_sub hT1_card
      have h2 : ∑ i ∈ F \ T1, rvHc S.dist (S.Z_rv i) (S.Z_sub T1) ≤
          ((F \ T1).card : ℝ) * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
        calc _ ≤ ∑ _i ∈ F \ T1, S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
              Finset.sum_le_sum fun i _ => S.rvHc_Z_le_R_Z i (S.Z_sub T1)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      have hcard : (F \ T1).card = kParam U₀ V₀ T := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT1_sub, hFcard, hT1_card]; rfl
      rw [hcard] at h2
      linarith
    refine max_le ?_ ?_
    · -- 1 + δ / k ≤ S.R_Z
      have : (k + δ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          k * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by linarith [hpI.2.2]
      have hkd : k + δ ≤ k * S.R_Z := by nlinarith
      rw [show 1 + δ / k = (k + δ) / k by field_simp [ne_of_gt hk_pos], div_le_iff₀ hk_pos]; linarith
    · -- (1 + recI_d - eps) / k ≤ S.R_Z
      have : (1 + recI_d - eps) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          k * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by linarith
      rw [div_le_iff₀ hk_pos]; nlinarith
  -- 2. R_Sigma lower bound: both branches
  have hRS_branch2 : (T : ℝ) + recII_d ≤ S.R_Sigma := by
    -- Placement I gives H(Z_Σ | Z_{T1}) ≥ max(U, V + posPart(δ - uEff)/(h - 1)) * L log₂ q
    -- Placement II gives H(Z_Σ | Z_{T2}) ≥ (V + δ / h) * L log₂ q
    -- Adding H(Z_T) ≥ T * L log₂ q in each case gives R_Sigma ≥ T + recII_d!
    have hZ_ge_XZ : ∀ (Tset : Finset (User U V)), Tset ⊆ F →
        rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ≤
          rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) := by
      intro Tset _
      let φ : S.ZSigmaType × ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
          ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) := fun t =>
        (fun i => S.f1 i (t.2.1 i) (S.keyAssign i t.1), fun i => S.keyAssign i.1 t.1)
      have hdet : rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω))
          (fun ω => (S.ZSigma_rv ω, (S.W_all ω, S.Z_sub Tset ω))) = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
      have hc1 := rvHc_chain_rule S.dist S.ZSigma_rv
        (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
      have hc2 := rvHc_chain_rule S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω))
        S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub Tset ω))
      have hsw := rvHc_equiv_left S.dist
        (fun ω => (S.ZSigma_rv ω, ((fun i => S.X1_rv i ω), S.Z_sub F ω)))
        (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist S.ZSigma_rv
        (fun ω => (((fun i => S.X1_rv i ω), S.Z_sub F ω), (S.W_all ω, S.Z_sub Tset ω)))
      have hdrop : rvHc S.dist S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub Tset ω)) =
          rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) :=
        rvHc_drop_W_all S S.ZSigma_rv (S.Z_sub Tset) id (fun z i => S.keyAssign i.1 z) rfl rfl
      linarith
    -- Helper: H(Z_Σ) = H(Z_T) + H(Z_Σ | Z_T)
    have hZ_split : ∀ (Tset : Finset (User U V)),
        rvH S.dist S.ZSigma_rv = rvH S.dist (S.Z_sub Tset) + rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) := by
      intro Tset
      have hdet : rvHc S.dist (S.Z_sub Tset) S.ZSigma_rv = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ (fun z i => S.keyAssign i.1 z) fun _ => rfl
      unfold rvHc at hdet ⊢
      have hsw := rvH_pair_comm S.dist S.ZSigma_rv (S.Z_sub Tset)
      linarith
    have hRS_eq : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
    have hT1_ent := lem_ZT_ge_card_L S hadm hval T1 (by omega)
    rw [hT1_card] at hT1_ent
    have hpI := lem_placementI_bounds S hadm hval
    have hUV := lem_XZF_lb_U_V S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) T1 hT1_sub (by omega)
    have hZ1 := hZ_ge_XZ T1 hT1_sub
    -- Placement II: put the r remainder colluders in outside relay u₀ = ⟨U₀, by omega⟩ ∉ B₀!
    let u₀ : Fin U := ⟨U₀, by omega⟩
    let T2 : Finset (User U V) :=
      Finset.univ.filter fun i : User U V => (i.1.1 < aParam V₀ T ∧ i.2.1 < V₀) ∨ (i.1.1 = U₀ ∧ i.2.1 < r)
    have hT2_card : T2.card = T := by
      let A1 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 < aParam V₀ T ∧ i.2.1 < V₀
      let A2 : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1.1 = U₀ ∧ i.2.1 < r
      have hTun : T2 = A1 ∪ A2 := by
        ext i; simp only [T2, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hTdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hA1 : A1.card = aParam V₀ T * V₀ := by
        have hbij : A1 = ((Finset.univ : Finset (Fin (aParam V₀ T) × Fin V₀))).image
            (fun p => (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)) := by
          ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
          simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨h1, h2⟩ => ⟨(⟨u, h1⟩, ⟨v, h2⟩), rfl⟩,
                 fun ⟨⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩, h⟩ => by cases h; exact ⟨hu', hv'⟩⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro p q h; ext
          · exact congrArg (fun z : User U V => z.1.1) h
          · exact congrArg (fun z : User U V => z.2.1) h
      have hA2 : A2.card = r := by
        have hbij : A2 = (Finset.univ : Finset (Fin r)).image (fun v => (u₀, ⟨v.1, by omega⟩)) := by
          ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
          simp only [A2, u₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨v, h2⟩, by ext; exact h1.symm; rfl⟩,
                 fun ⟨⟨v', hv'⟩, h⟩ => by cases h; exact ⟨rfl, hv'⟩⟩
        rw [hbij, Finset.card_image_of_injective _ (fun (a b : Fin r) h => Fin.ext (congrArg (fun z : User U V => z.2.1) h))]
        rw [Finset.card_univ, Fintype.card_fin]
      exact calc T2.card = (A1 ∪ A2).card := congrArg Finset.card hTun
        _ = A1.card + A2.card := Finset.card_union_of_disjoint hTdisj
        _ = aParam V₀ T * V₀ + r := by rw [hA1, hA2]
        _ = T := hdiv
    have hT2_ent := lem_ZT_ge_card_L S hadm hval T2 (by omega)
    rw [hT2_card] at hT2_ent
    let B_un2 : Finset (Fin U) := B₀.filter fun u => aParam V₀ T ≤ u.1
    have hBun2_card : B_un2.card = hParam U₀ V₀ T := by
      have heq : B_un2 = Finset.univ.filter fun u : Fin U => aParam V₀ T ≤ u.1 ∧ u.1 < U₀ := by
        ext u; simp only [B_un2, B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
      rw [heq, card_fin_range_filter (aParam V₀ T) U₀ (by omega) (by omega)]; rfl
    have hZ2 := lem_ZSigma_lb_placementII S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card)
      T2 hT2_card
      (fun u => ⟨(u, ⟨V₀, by omega⟩), Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨⟨V₀, by omega⟩, Finset.mem_univ _, rfl⟩, by
          simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩⟩)
      B_un2 (Finset.filter_subset _ _) hBun2_card
      (fun u hu => by
        rw [Finset.disjoint_left]; intro i hi hT'
        rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
        simp only [T2, B_un2, B₀, Finset.mem_filter, Finset.mem_univ, true_and] at hT' hu; omega)
      (fun u hu v hv => by
        simp only [Finset.mem_sdiff, B_un2, B₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [T2, Av, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        left; exact ⟨by omega, hv⟩)
    -- Combine all 3 branches of recII_d!
    have hrecII_le : ((T : ℝ) + recII_d) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      dsimp only [recII_d]
      dsimp only at hUV hpI hZ2
      rw [add_mul, max_mul_of_nonneg _ _ (le_of_lt hLpos), max_mul_of_nonneg _ _ (le_of_lt hLpos)]
      have h1 : (T : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
          (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        linarith [hZ_split T1, hUV.1]
      have h2 : (T : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
          ((V : ℝ) + δ / h) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        linarith [hZ_split T2, hZ2]
      have h3 : (T : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
          ((V : ℝ) + posPart (δ - uEff V₀ T S.xRate S.yRate) / (h - 1)) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        rw [← hh1_eq]; linarith [hZ_split T1, hpI.1]
      have hm : max ((U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)))
          (max (((V : ℝ) + δ / h) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)))
               (((V : ℝ) + posPart (δ - uEff V₀ T S.xRate S.yRate) / (h - 1)) *
                  ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)))) ≤
          S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) -
            (T : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      linarith
    nlinarith
  -- Greedy chaining branch for R_Sigma
  have hRS_branch1 : d_eff + (T : ℝ) * max (1 + δ / k) ((d_eff + 1 - eps) / k) ≤ S.R_Sigma := by
    -- Helper: for ANY T-subset Tset ⊆ F:
    -- (a) H(X, Z_F | W_M, Z_{Tset}) ≥ d_eff * L * log₂ q
    -- (b) ∑_{i ∈ F \ Tset} H(Z_i | Z_{Tset}) ≥ max(k + δ, d_eff + 1 - eps) * L * log₂ q
    have hT_any : ∀ (Tset : Finset (User U V)), Tset ⊆ F → Tset.card = T →
        d_eff * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ∧
        max (k + δ) (d_eff + 1 - eps) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
      intro Tset hsub hcard
      have hUV := lem_XZF_lb_U_V S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) Tset hsub (by omega)
      have hrec := lem_recon_strong S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) Tset hsub
      have hcmi := thm_cluster_mi_part1 S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) Tset hsub (by omega)
      rw [hcard] at hrec
      have hsum_le := hsum_le_kRZ Tset hsub hcard
      -- Lower bound on H(X, Z_F | W_M, Z_Tset) by d_eff
      have hd_lb : d_eff * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
        dsimp only [d_eff]
        split_ifs with hV1
        · -- V₀ = 1: every T-subset of F has a = T, r = 0, h = U₀ - T = k!
          rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]
          refine max_le hUV.1 ?_
          let B_un : Finset (Fin U) := B₀.filter fun u => ∀ v ∈ Av, (u, v) ∉ Tset
          have hAv1 : Av.card = 1 := by omega
          have hBun_card : B_un.card = kParam U₀ V₀ T := by
            have hbi : F \ Tset = B_un.biUnion (fun u => Av.image (fun v => (u, v))) := by
              ext ⟨u, v⟩
              simp only [Finset.mem_sdiff, F, decodingSet, B_un, Finset.mem_biUnion,
                Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨hu, hv⟩, hnot⟩
                refine ⟨u, ⟨hu, fun v' hv' => ?_⟩, v, hv, rfl, rfl⟩
                have : v' = v := (Finset.card_le_one (s := Av)).mp (by omega) v' hv' v hv
                rwa [this]
              · rintro ⟨u', ⟨hu', hall⟩, v', hv', rfl, rfl⟩
                exact ⟨⟨hu', hv'⟩, hall v' hv'⟩
            have hcard1 : (F \ Tset).card = B_un.card := by
              rw [hbi, Finset.card_biUnion]
              · simp [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hAv1]
              · intro u₁ _ u₂ _ hne'; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro x hx1 hx2
                rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
                exact hne' (Prod.mk.inj heq).1.symm
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hFcard, hcard] at hcard1
            exact hcard1.symm
          have hfull : ∀ u ∈ B₀ \ B_un, ∀ v ∈ Av, (u, v) ∈ Tset := fun u hu v hv => by
            simp only [Finset.mem_sdiff, B_un, Finset.mem_filter, not_and, not_forall,
              Classical.not_not] at hu
            obtain ⟨v', hv', hmem⟩ := hu.2 hu.1
            have : v = v' := (Finset.card_le_one (s := Av)).mp (by omega) v hv v' hv'
            rwa [this]
          have hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty := fun u =>
            ⟨(u, ⟨V₀, by omega⟩), Finset.mem_sdiff.mpr
              ⟨Finset.mem_image.mpr ⟨⟨V₀, by omega⟩, Finset.mem_univ _, rfl⟩,
               fun hmem => by have := (Finset.mem_filter.mp (hsub hmem)).2.2; simp [Av] at this⟩⟩
          let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
          let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B₀
          have hsum := lem_round2_residual_sum S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card)
            Tset hcard hne B_un (Finset.filter_subset _ _) hfull
          have hBun_ne : B_un.Nonempty := Finset.card_pos.mp (by rw [hBun_card, ← hL0]; omega)
          have hex : ∃ u ∈ B_un, (δ / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
              rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) := by
            by_contra hno; push Not at hno
            have hlt := Finset.sum_lt_sum_of_nonempty hBun_ne hno
            rw [Finset.sum_const, nsmul_eq_mul, hBun_card] at hlt
            have hcancel : k * ((δ / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
                δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by field_simp [ne_of_gt hk_pos]
            linarith
          obtain ⟨uStar, huStar, hY2_ge⟩ := hex
          have huStar_B : uStar ∈ B₀ := (Finset.mem_filter.mp huStar).1
          have hdisj : Disjoint (cluster uStar) Tset := by
            rw [Finset.disjoint_left]; intro i hi hT'
            rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
            exact (Finset.mem_filter.mp huStar).2 v (Finset.mem_filter.mp (hsub hT')).2.2 hT'
          let P : AdmissiblePattern U U₀ V V₀ :=
            { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
              B := B₀, hB := by omega
              C_u := fun _ => Av, hC_sub := fun _ _ => Finset.subset_univ _, hC_card := fun _ _ => by omega
              D := B₀, hD_sub := Finset.Subset.refl _, hD_card := by omega }
          have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
          have hrel := lem_relay_untouched_lb S hadm hval P uStar Tset (by omega) hdisj huStar_B
          rw [hPA] at hrel
          -- (X1_cluster uStar, Y2_{uStar}) is deterministic given (X, Z_F, W_M, Z_T)
          let φ : ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) ×
              ((User U V → Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
              ((Fin V → S.X1Type) × S.Y2Type) := fun t =>
            (fun v => t.1.1 (uStar, v),
             S.g2 uStar Av A_B (fun v =>
               S.f2 (uStar, v.1) (t.2.1 (uStar, v.1))
                 (t.1.2 ⟨(uStar, v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huStar_B, v.2⟩⟩) A_B))
          have hdet : rvHc S.dist (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω))
              (fun ω => ((X ω, S.Z_sub F ω), (S.W_all ω, S.Z_sub Tset ω))) = 0 :=
            rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
          have hc1 := rvHc_chain_rule S.dist (fun ω => (X ω, S.Z_sub F ω))
            (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
          have hc2 := rvHc_chain_rule S.dist (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω))
            (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
          have hsw := rvHc_equiv_left S.dist
            (fun ω => ((X ω, S.Z_sub F ω), (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω)))
            (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub Tset ω))
          dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
          have hnn := rvHc_nonneg S.dist (fun ω => (X ω, S.Z_sub F ω))
            (fun ω => ((S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω), (S.W_all ω, S.Z_sub Tset ω)))
          linarith
        · -- General V₀: d = max(U, V)
          dsimp only [d, dParam]; push_cast
          rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]
          exact max_le hUV.1 hUV.2
      -- Lower bound on ∑_{i ∈ F \ Tset} H(Z_i | Z_{Tset}) by max(k + δ, d_eff + 1 - eps)
      refine ⟨hd_lb, ?_⟩
      rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]
      refine max_le ?_ (by linarith)
      -- k + δ branch: via lem_cluster_key_given_ZT_ge summed over B_rem = {u ∈ B₀ | ∃ v ∈ Av, (u, v) ∉ Tset}
      let B_rem : Finset (Fin U) := B₀.filter fun u => ∃ v ∈ Av, (u, v) ∉ Tset
      have hfull : ∀ u ∈ B₀ \ B_rem, ∀ v ∈ Av, (u, v) ∈ Tset := fun u hu v hv => by
        simp only [Finset.mem_sdiff, B_rem, Finset.mem_filter, not_and, not_exists,
          Classical.not_not] at hu
        exact hu.2 hu.1 v hv
      have hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty := fun u =>
        ⟨(u, ⟨V₀, by omega⟩), Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨⟨V₀, by omega⟩, Finset.mem_univ _, rfl⟩,
           fun hmem => by have := (Finset.mem_filter.mp (hsub hmem)).2.2; simp [Av] at this⟩⟩
      let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
      let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B₀
      have hsum := lem_round2_residual_sum S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card)
        Tset hcard hne B_rem (Finset.filter_subset _ _) hfull
      let P : AdmissiblePattern U U₀ V V₀ :=
        { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
          B := B₀, hB := by omega
          C_u := fun _ => Av, hC_sub := fun _ _ => Finset.subset_univ _, hC_card := fun _ _ => by omega
          D := B₀, hD_sub := Finset.Subset.refl _, hD_card := by omega }
      have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
      have hterm : ∀ u ∈ B_rem,
          ((Av.image (fun v => (u, v)) \ Tset).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
            rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T Tset ω)) ≤
          rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := fun u hu => by
        have h := lem_cluster_key_given_ZT_ge S hadm hval P u (Finset.mem_filter.mp hu).1 Tset (by omega)
        rwa [hPA] at h
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_ge
      have hcard_sum : (∑ u ∈ B_rem, ((Av.image (fun v => (u, v)) \ Tset).card : ℝ)) = k := by
        have hnat : ∑ u ∈ B_rem, (Av.image (fun v => (u, v)) \ Tset).card = kParam U₀ V₀ T := by
          have hbi : F \ Tset = B_rem.biUnion (fun u => Av.image (fun v => (u, v)) \ Tset) := by
            ext ⟨u, v⟩
            simp only [Finset.mem_sdiff, F, decodingSet, B_rem, Finset.mem_biUnion,
              Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hu, hv⟩, hnot⟩; exact ⟨u, ⟨hu, ⟨v, hv, hnot⟩⟩, ⟨v, hv, rfl, rfl⟩, hnot⟩
            · rintro ⟨u', ⟨hu', _⟩, ⟨v', hv', rfl, rfl⟩, hnot⟩; exact ⟨⟨hu', hv'⟩, hnot⟩
          rw [← Finset.card_biUnion]
          · rw [← hbi, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hFcard, hcard]; rfl
          · intro u₁ _ u₂ _ hne'; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
            exact hne' (Prod.mk.inj heq).1.symm
        rw [← Nat.cast_sum, hnat]
      rw [hcard_sum] at hsum_ge
      have hsub_sum : ∑ u ∈ B_rem, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
          ∑ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => rvHc_nonneg _ _ _
      linarith
    -- Greedy induction on m ≤ T: build J ⊆ F of size m with H(Z_J) ≥ m * max(1 + δ/k, (d_eff + 1 - eps)/k) * L log₂ q
    have hgreedy : ∀ m ≤ T, ∃ J : Finset (User U V), J ⊆ F ∧ J.card = m ∧
        (m : ℝ) * max (1 + δ / k) ((d_eff + 1 - eps) / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvH S.dist (S.Z_sub J) := by
      intro m hm
      induction m with
      | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp [rvH_nonneg]⟩
      | succ m ih =>
        obtain ⟨J, hJF, hJcard, hJH⟩ := ih (by omega)
        -- Extend J to a T-subset Tset ⊆ F
        have hrem_ge : T - m ≤ (F \ J).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJF, hFcard, hJcard]
          have : (U₀ - 1) * V₀ ≤ U₀ * V₀ := Nat.mul_le_mul_right V₀ (by omega)
          omega
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem_ge
        let Tset := J ∪ E
        have hJE_disj : Disjoint J E :=
          Finset.disjoint_left.mpr fun x hxJ hxE => (Finset.mem_sdiff.mp (hEsub hxE)).2 hxJ
        have hTsub : Tset ⊆ F := Finset.union_subset hJF (hEsub.trans Finset.sdiff_subset)
        have hTcard : Tset.card = T := by rw [Finset.card_union_of_disjoint hJE_disj, hJcard, hEcard]; omega
        have hsum_lb := (hT_any Tset hTsub hTcard).2
        have hFT_card : (F \ Tset).card = kParam U₀ V₀ T := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hFcard, hTcard]; rfl
        have hFT_ne : (F \ Tset).Nonempty := Finset.card_pos.mp (by rw [hFT_card, ← hL0]; omega)
        -- Averaging picks tStar ∈ F \ Tset with H(Z_{tStar} | Z_{Tset}) ≥ max(1 + δ/k, (d_eff + 1 - eps)/k) * L log₂ q
        have hmax_eq : max (1 + δ / k) ((d_eff + 1 - eps) / k) = max (k + δ) (d_eff + 1 - eps) / k := by
          rw [show 1 + δ / k = (k + δ) / k by field_simp [ne_of_gt hk_pos]]
          exact le_antisymm
            (max_le (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hk_pos))
              (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hk_pos)))
            ((div_le_iff₀ hk_pos).mpr (max_le
              ((div_le_iff₀ hk_pos).mp (le_max_left _ _))
              ((div_le_iff₀ hk_pos).mp (le_max_right _ _))))
        have hex : ∃ t ∈ F \ Tset,
            max (1 + δ / k) ((d_eff + 1 - eps) / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
              rvHc S.dist (S.Z_rv t) (S.Z_sub Tset) := by
          by_contra hno; push Not at hno
          have hlt := Finset.sum_lt_sum_of_nonempty hFT_ne hno
          rw [Finset.sum_const, nsmul_eq_mul, hFT_card, hmax_eq] at hlt
          have hcancel : k * ((max (k + δ) (d_eff + 1 - eps) / k) *
              ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
              max (k + δ) (d_eff + 1 - eps) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
            field_simp [ne_of_gt hk_pos]
          linarith
        obtain ⟨tStar, htStar, ht_lb⟩ := hex
        have htF : tStar ∈ F := (Finset.mem_sdiff.mp htStar).1
        have ht_notT : tStar ∉ Tset := (Finset.mem_sdiff.mp htStar).2
        have ht_notJ : tStar ∉ J := fun h => ht_notT (Finset.mem_union_left E h)
        -- Conditioning reduces entropy: H(Z_{tStar} | Z_J) ≥ H(Z_{tStar} | Z_{Tset})
        have hcond : rvHc S.dist (S.Z_rv tStar) (S.Z_sub Tset) ≤ rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
          let projJ : (∀ i : Tset, S.ZType i.1) → (∀ i : J, S.ZType i.1) :=
            fun z i => z ⟨i.1, Finset.mem_union_left E i.2⟩
          exact rvHc_cond_comp_le S.dist (S.Z_rv tStar) (S.Z_sub Tset) projJ
        -- H(Z_{insert tStar J}) = H(Z_J) + H(Z_{tStar} | Z_J)
        have hcr : rvH S.dist (S.Z_sub (insert tStar J)) =
            rvH S.dist (S.Z_sub J) + rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
          let e : (∀ j : (insert tStar J : Finset (User U V)), S.ZType j.1) ≃
              (S.ZType tStar × (∀ j : J, S.ZType j.1)) :=
            { toFun := fun f => (f ⟨tStar, Finset.mem_insert_self tStar J⟩,
                fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
              invFun := fun p ⟨j, hj⟩ =>
                if h : j = tStar then h ▸ p.1
                else p.2 ⟨j, (Finset.mem_insert.mp hj).resolve_left h⟩
              left_inv := fun f => by
                funext ⟨j, hj⟩; dsimp only; split_ifs with h
                · subst h; rfl
                · rfl
              right_inv := fun ⟨z1, z2⟩ => by
                refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
                have hne : j ≠ tStar := fun h => ht_notJ (h ▸ hj)
                simp [hne] }
          have he := rvH_equiv S.dist (S.Z_sub (insert tStar J)) e
          have hfn_e : (fun ω => e (S.Z_sub (insert tStar J) ω)) = (fun ω => (S.Z_rv tStar ω, S.Z_sub J ω)) := rfl
          rw [hfn_e] at he
          unfold rvHc; linarith
        refine ⟨insert tStar J, Finset.insert_subset htF hJF, by rw [Finset.card_insert_of_notMem ht_notJ, hJcard], ?_⟩
        push_cast; linarith
    obtain ⟨JT, hJTF, hJTcard, hJTH⟩ := hgreedy T le_rfl
    have hd_JT := (hT_any JT hJTF hJTcard).1
    -- H(Z_Σ | Z_{JT}) ≥ H(X, Z_F | W_M, Z_{JT}) ≥ d_eff * L * log₂ q
    have hZ_ge : d_eff * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist S.ZSigma_rv (S.Z_sub JT) := by
      let φ : S.ZSigmaType × ((User U V → Fin S.L → S.Fq) × (∀ i : JT, S.ZType i.1)) →
          ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) := fun t =>
        (fun i => S.f1 i (t.2.1 i) (S.keyAssign i t.1), fun i => S.keyAssign i.1 t.1)
      have hdet : rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω))
          (fun ω => (S.ZSigma_rv ω, (S.W_all ω, S.Z_sub JT ω))) = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
      have hc1 := rvHc_chain_rule S.dist S.ZSigma_rv
        (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub JT ω))
      have hc2 := rvHc_chain_rule S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω))
        S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub JT ω))
      have hsw := rvHc_equiv_left S.dist
        (fun ω => (S.ZSigma_rv ω, ((fun i => S.X1_rv i ω), S.Z_sub F ω)))
        (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub JT ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist S.ZSigma_rv
        (fun ω => (((fun i => S.X1_rv i ω), S.Z_sub F ω), (S.W_all ω, S.Z_sub JT ω)))
      have hdrop : rvHc S.dist S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub JT ω)) =
          rvHc S.dist S.ZSigma_rv (S.Z_sub JT) :=
        rvHc_drop_W_all S S.ZSigma_rv (S.Z_sub JT) id (fun z i => S.keyAssign i.1 z) rfl rfl
      linarith
    have hZ_split : rvH S.dist S.ZSigma_rv = rvH S.dist (S.Z_sub JT) + rvHc S.dist S.ZSigma_rv (S.Z_sub JT) := by
      have hdet : rvHc S.dist (S.Z_sub JT) S.ZSigma_rv = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ (fun z i => S.keyAssign i.1 z) fun _ => rfl
      unfold rvHc at hdet ⊢
      have hsw := rvH_pair_comm S.dist S.ZSigma_rv (S.Z_sub JT)
      linarith
    have hRS_eq : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
    nlinarith
  exact ⟨hRZ_lb, max_le hRS_branch1 hRS_branch2⟩

/-- **Theorem 2, Part 2 on `R_star ∩ {R_{X_1} = 1}` (Eqs. 14–15)**:
    Every `p ∈ R_star U U₀ V V₀ T` with `p 0 = 1` satisfies Eqs. (14) and (15)
    (with the `V₀ = 1` upgrade `d → max(U, V + 1/k)`). -/
theorem thm_cluster_mi_part2 (hadm : Admissible U U₀ V V₀ T)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ T) (hRX : p 0 = 1) :
    let k : ℝ := (kParam U₀ V₀ T : ℝ)
    let d_eff : ℝ := if V₀ = 1 then max (U : ℝ) ((V : ℝ) + 1 / k) else (dParam U V : ℝ)
    max (1 + 1 / k) ((1 + recI U U₀ V V₀ T (p 2) (p 3)) / k) ≤ p 4 ∧
    max (d_eff + (T : ℝ) * max (1 + 1 / k) ((d_eff + 1) / k))
        ((T : ℝ) + recII U U₀ V V₀ T (p 2) (p 3)) ≤ p 5 := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨_, _, _, hh, _, hL0, _, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  intro k d_eff
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by rw [← hL0]; omega)
  have hh_pos : (0 : ℝ) < (hParam U₀ V₀ T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh1_pos : (0 : ℝ) < (hParam U₀ V₀ T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (hParam U₀ V₀ T : ℝ) := by exact_mod_cast hh
    linarith
  -- Define continuous monotone slack functions on Fin 6 → ℝ
  let epsFn : (Fin 6 → ℝ) → ℝ := fun q => ((U * V - T : ℕ) : ℝ) * (q 0 - 1)
  let δFn : (Fin 6 → ℝ) → ℝ := fun q => posPart (1 - epsFn q)
  let recIFn : (Fin 6 → ℝ) → ℝ := fun q =>
    max (U : ℝ) (max ((V : ℝ) + (if rParam V₀ T = 0 then δFn q else 0) / (hParam U₀ V₀ T : ℝ))
      ((V : ℝ) + posPart (δFn q - uEff V₀ T (q 2) (q 3)) / ((hParam U₀ V₀ T : ℝ) - 1)))
  let recIIFn : (Fin 6 → ℝ) → ℝ := fun q =>
    max (U : ℝ) (max ((V : ℝ) + δFn q / (hParam U₀ V₀ T : ℝ))
      ((V : ℝ) + posPart (δFn q - uEff V₀ T (q 2) (q 3)) / ((hParam U₀ V₀ T : ℝ) - 1)))
  let deffFn : (Fin 6 → ℝ) → ℝ := fun q =>
    if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q / k) else (dParam U V : ℝ)
  have hcont_eps : Continuous epsFn := continuous_const.mul ((continuous_apply 0).sub continuous_const)
  have hcont_δ : Continuous δFn := continuous_const.max (continuous_const.sub hcont_eps)
  have hcont_u : Continuous (fun q : Fin 6 → ℝ => uEff V₀ T (q 2) (q 3)) :=
    (continuous_apply 3).min (continuous_const.mul (continuous_apply 2))
  have hcont_recI : Continuous recIFn := by
    dsimp [recIFn]; refine continuous_const.max (Continuous.max ?_ ?_)
    · by_cases hr0 : rParam V₀ T = 0
      · simp only [hr0, ↓reduceIte]; exact continuous_const.add (hcont_δ.div_const _)
      · simp only [hr0, ↓reduceIte]; exact continuous_const
    · exact continuous_const.add ((continuous_const.max (hcont_δ.sub hcont_u)).div_const _)
  have hcont_recII : Continuous recIIFn :=
    continuous_const.max ((continuous_const.add (hcont_δ.div_const _)).max
      (continuous_const.add ((continuous_const.max (hcont_δ.sub hcont_u)).div_const _)))
  have hcont_deff : Continuous deffFn := by
    change Continuous (fun q => if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q / k) else (dParam U V : ℝ))
    by_cases hV1 : V₀ = 1
    · simp only [hV1, ↓reduceIte]; exact continuous_const.max (continuous_const.add (hcont_δ.div_const _))
    · simp only [hV1, ↓reduceIte]; exact continuous_const
  -- Anti-monotonicity of δFn, recIFn, recIIFn, deffFn (non-increasing in q)
  have hmono_eps : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → epsFn q' ≤ epsFn q := fun q' q h =>
    mul_le_mul_of_nonneg_left (by linarith [h 0]) (Nat.cast_nonneg _)
  have hanti_δ : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → δFn q ≤ δFn q' := fun q' q h =>
    max_le_max_left 0 (by linarith [hmono_eps q' q h])
  have hmono_u : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → uEff V₀ T (q' 2) (q' 3) ≤ uEff V₀ T (q 2) (q 3) :=
    fun q' q h => min_le_min (h 3) (mul_le_mul_of_nonneg_left (h 2) (Nat.cast_nonneg _))
  have hanti_recI : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → recIFn q ≤ recIFn q' := fun q' q h => by
    dsimp [recIFn]; refine max_le_max_left _ (max_le_max ?_ ?_)
    · by_cases hr0 : rParam V₀ T = 0
      · simp only [hr0, ↓reduceIte]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (hanti_δ q' q h) (le_of_lt hh_pos))
      · simp only [hr0, ↓reduceIte]; exact le_rfl
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (max_le_max_left 0 (by linarith [hanti_δ q' q h, hmono_u q' q h])) (le_of_lt hh1_pos))
  have hanti_recII : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → recIIFn q ≤ recIIFn q' := fun q' q h =>
    max_le_max_left _ (max_le_max
      (add_le_add le_rfl (div_le_div_of_nonneg_right (hanti_δ q' q h) (le_of_lt hh_pos)))
      (add_le_add le_rfl (div_le_div_of_nonneg_right
        (max_le_max_left 0 (by linarith [hanti_δ q' q h, hmono_u q' q h])) (le_of_lt hh1_pos))))
  have hanti_deff : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → deffFn q ≤ deffFn q' := fun q' q h => by
    change (if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q / k) else (dParam U V : ℝ)) ≤
      (if V₀ = 1 then max (U : ℝ) ((V : ℝ) + δFn q' / k) else (dParam U V : ℝ))
    by_cases hV1 : V₀ = 1
    · simp only [hV1, ↓reduceIte]
      exact max_le_max_left _ (add_le_add le_rfl (div_le_div_of_nonneg_right (hanti_δ q' q h) (le_of_lt hk_pos)))
    · simp only [hV1, ↓reduceIte]; exact le_rfl
  -- Lift both bounds to R_star via R_star_of_continuous_monotone!
  have h1 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 4 - max (1 + δFn q / k) ((1 + recIFn q - epsFn q) / k))
    ((continuous_apply 4).sub ((continuous_const.add (hcont_δ.div_const _)).max
      (((continuous_const.add hcont_recI).sub hcont_eps).div_const _)))
    (fun q' q h => by
      have hm1 : 1 + δFn q / k ≤ 1 + δFn q' / k :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (hanti_δ q' q h) (le_of_lt hk_pos))
      have hm2 : (1 + recIFn q - epsFn q) / k ≤ (1 + recIFn q' - epsFn q') / k :=
        div_le_div_of_nonneg_right (by linarith [hanti_recI q' q h, hmono_eps q' q h]) (le_of_lt hk_pos)
      linarith [h 4, max_le_max hm1 hm2])
    (by
      rintro _ ⟨S, hval, rfl⟩
      have hs := (scheme_cluster_mi_part2 S hadm hval).1
      dsimp [Scheme.rateTuple, epsFn, δFn, recIFn] at hs ⊢; linarith) p hp
  have h2 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 5 - max (deffFn q + (T : ℝ) * max (1 + δFn q / k) ((deffFn q + 1 - epsFn q) / k))
      ((T : ℝ) + recIIFn q))
    ((continuous_apply 5).sub ((hcont_deff.add (continuous_const.mul
      ((continuous_const.add (hcont_δ.div_const _)).max
        (((hcont_deff.add continuous_const).sub hcont_eps).div_const _)))).max
      (continuous_const.add hcont_recII)))
    (fun q' q h => by
      have hm1 : 1 + δFn q / k ≤ 1 + δFn q' / k :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (hanti_δ q' q h) (le_of_lt hk_pos))
      have hm2 : (deffFn q + 1 - epsFn q) / k ≤ (deffFn q' + 1 - epsFn q') / k :=
        div_le_div_of_nonneg_right (by linarith [hanti_deff q' q h, hmono_eps q' q h]) (le_of_lt hk_pos)
      have hm3 : deffFn q + (T : ℝ) * max (1 + δFn q / k) ((deffFn q + 1 - epsFn q) / k) ≤
          deffFn q' + (T : ℝ) * max (1 + δFn q' / k) ((deffFn q' + 1 - epsFn q') / k) :=
        add_le_add (hanti_deff q' q h) (mul_le_mul_of_nonneg_left (max_le_max hm1 hm2) (Nat.cast_nonneg _))
      have hm4 : (T : ℝ) + recIIFn q ≤ (T : ℝ) + recIIFn q' := add_le_add le_rfl (hanti_recII q' q h)
      linarith [h 5, max_le_max hm3 hm4])
    (by
      rintro _ ⟨S, hval, rfl⟩
      have hs := (scheme_cluster_mi_part2 S hadm hval).2
      dsimp [Scheme.rateTuple, epsFn, δFn, recIIFn, deffFn] at hs ⊢; linarith) p hp
  -- Specialize at p 0 = 1 (epsFn p = 0, δFn p = 1)
  have heps0 : epsFn p = 0 := by simp [epsFn, hRX]
  have hδ1 : δFn p = 1 := by simp [δFn, heps0, posPart]
  have hrecI_eq : recIFn p = recI U U₀ V V₀ T (p 2) (p 3) := by
    simp only [recIFn, recI, hδ1]
  have hrecII_eq : recIIFn p = recII U U₀ V V₀ T (p 2) (p 3) := by
    simp only [recIIFn, recII, hδ1]
  have hdeff_eq : deffFn p = d_eff := by simp only [deffFn, d_eff, hδ1]
  rw [heps0, hδ1, hrecI_eq, sub_zero] at h1
  rw [heps0, hδ1, hrecII_eq, hdeff_eq, sub_zero] at h2
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2, Part 3a (Realized excess source-key rate at `T = 1`, Eq. 16)**:
    For `T = 1`, every realized limit point `p ∈ R_real_cl U U₀ V V₀ 1` with `p 0 = 1` satisfies
    `p 5 - p 4 ≥ recII U U₀ V V₀ 1 (p 2) (p 3)`. -/
theorem thm_cluster_mi_part3_real_cl (hadm : Admissible U U₀ V V₀ 1)
    (p : Fin 6 → ℝ) (hp : p ∈ R_real_cl U U₀ V V₀ 1) (hRX : p 0 = 1) :
    recII U U₀ V V₀ 1 (p 2) (p 3) ≤ p 5 - p 4 := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, _, _, _⟩ := admissible_facts hadm
  -- First prove on any valid scheme S with T = 1:
  -- S.R_Sigma - S.R_Z ≥ max(U, V + δ / h, V + posPart(δ - uEff) / (h - 1))
  have hscheme : ∀ (S : Scheme U U₀ V V₀ 1), S.IsValid →
      let δ := posPart (1 - ((U * V - 1 : ℕ) : ℝ) * (S.R_X1 - 1))
      max (U : ℝ) (max ((V : ℝ) + δ / (hParam U₀ V₀ 1 : ℝ))
        ((V : ℝ) + posPart (δ - uEff V₀ 1 S.xRate S.yRate) / ((hParam U₀ V₀ 1 : ℝ) - 1))) ≤
        S.R_Sigma - S.R_Z := by
    intro S hval δ
    have hLpos := S.L_log2_pos
    have hneU : (Finset.univ : Finset (User U V)).Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    obtain ⟨tStar, _, htStar_max⟩ := Finset.exists_mem_eq_sup' hneU (fun i => rvH S.dist (S.Z_rv i))
    have htStar_ent : rvH S.dist (S.Z_rv tStar) = S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.R_Z; rw [dite_eq_left hneU, div_mul_cancel₀ _ (ne_of_gt hLpos), htStar_max]
    -- H(Z_Σ) = H(Z_{tStar}) + H(Z_Σ | Z_{tStar}), so (R_Σ - R_Z) * L log₂ q = H(Z_Σ | Z_{tStar})
    have hdiff_eq : rvHc S.dist S.ZSigma_rv (S.Z_sub {tStar}) =
        (S.R_Sigma - S.R_Z) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      have hdet : rvHc S.dist (S.Z_sub {tStar}) S.ZSigma_rv = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ (fun z i => S.keyAssign i.1 z) fun _ => rfl
      have hZ1 : rvH S.dist (S.Z_sub {tStar}) = rvH S.dist (S.Z_rv tStar) := by
        let e1 : (∀ i : ({tStar} : Finset (User U V)), S.ZType i.1) ≃ S.ZType tStar :=
          { toFun := fun f => f ⟨tStar, Finset.mem_singleton_self tStar⟩
            invFun := fun z ⟨i, hi⟩ => (Finset.mem_singleton.mp hi) ▸ z
            left_inv := fun f => by funext ⟨i, hi⟩; have := Finset.mem_singleton.mp hi; subst this; rfl
            right_inv := fun _ => rfl }
        exact (rvH_equiv S.dist (S.Z_sub {tStar}) e1).symm
      have hRS : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
      unfold rvHc at hdet ⊢
      have hsw := rvH_pair_comm S.dist S.ZSigma_rv (S.Z_sub {tStar})
      linarith
    have hne : ∀ u : Fin U, (cluster u \ {tStar}).Nonempty := fun u => by
      have hlt : ({tStar} : Finset (User U V)).card < (cluster (V := V) u).card := by
        rw [Finset.card_singleton]; unfold cluster
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.sdiff_nonempty.mpr (fun hsub => by have := Finset.card_le_card hsub; omega)
    -- (1) ≥ U * L log₂ q via lem_round1_UL_bounds
    have hU_lb : (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist S.ZSigma_rv (S.Z_sub {tStar}) :=
      (S.lem_round1_UL_bounds hadm hval (fun _ => Finset.univ) (fun _ => by simp; omega)
        {tStar} (by simp) hne).2.2
    -- (2) ≥ (V + δ / h) * L log₂ q: pick B of size U₀ avoiding tStar.1 (if V₀ ≥ 2, so r = 1, a = 0, h = U₀)
    --     or including tStar.1 with C_{tStar.1} = {tStar.2} (if V₀ = 1, so r = 0, a = 1, h = U₀ - 1)!
    have hV_h_lb : ((V : ℝ) + δ / (hParam U₀ V₀ 1 : ℝ)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist S.ZSigma_rv (S.Z_sub {tStar}) := by
      by_cases hV1 : V₀ = 1
      · -- V₀ = 1: a = 1, r = 0, h = U₀ - 1. Pick B of size U₀ containing tStar.1, C_{tStar.1} = {tStar.2}!
        have hrem : U₀ - 1 ≤ (Finset.univ.erase tStar.1 : Finset (Fin U)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨B_un, hBun_sub_er, hBun_card⟩ := Finset.exists_subset_card_eq hrem
        have ht1_not : tStar.1 ∉ B_un := fun h => (Finset.mem_erase.mp (hBun_sub_er h)).1 rfl
        let B := insert tStar.1 B_un
        have hBcard : B.card = U₀ := by rw [Finset.card_insert_of_notMem ht1_not, hBun_card]; omega
        have hh_eq : hParam U₀ V₀ 1 = U₀ - 1 := by unfold hParam aParam; rw [hV1]
        exact lem_ZSigma_lb_placementII S hadm hval B hBcard
          (fun u => if u = tStar.1 then {tStar.2} else {⟨0, by omega⟩})
          (fun u _ => by split_ifs <;> simp [hV1])
          {tStar} (Finset.card_singleton tStar) hne B_un (Finset.subset_insert _ _) (by omega)
          (fun u hu => by
            rw [Finset.disjoint_left]; intro i hi hmem
            rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
            have := Finset.mem_singleton.mp hmem; cases this; exact ht1_not hu)
          (fun u hu v hv => by
            have hu_eq : u = tStar.1 := by
              have h1 := (Finset.mem_sdiff.mp hu).1; have h2 := (Finset.mem_sdiff.mp hu).2
              exact (Finset.mem_insert.mp h1).resolve_right h2
            subst hu_eq; simp only [↓reduceIte, Finset.mem_singleton] at hv; rw [hv]; exact Finset.mem_singleton_self _)
      · -- V₀ ≥ 2: a = 0, r = 1, h = U₀. Pick B of size U₀ NOT containing tStar.1!
        have hrem : U₀ ≤ (Finset.univ.erase tStar.1 : Finset (Fin U)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨B, hB_sub_er, hBcard⟩ := Finset.exists_subset_card_eq hrem
        have ht1_not : tStar.1 ∉ B := fun h => (Finset.mem_erase.mp (hB_sub_er h)).1 rfl
        have hh_eq : hParam U₀ V₀ 1 = U₀ := by
          unfold hParam aParam; rw [Nat.div_eq_of_lt (by omega)]; simp
        have hV_ge : V₀ ≤ (Finset.univ : Finset (Fin V)).card := by simp; omega
        obtain ⟨Av, _, hAv_card⟩ := Finset.exists_subset_card_eq hV_ge
        exact lem_ZSigma_lb_placementII S hadm hval B hBcard (fun _ => Av) (fun _ _ => hAv_card)
          {tStar} (Finset.card_singleton tStar) hne B (Finset.Subset.refl _) (by omega)
          (fun u hu => by
            rw [Finset.disjoint_left]; intro i hi hmem
            rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
            have := Finset.mem_singleton.mp hmem; cases this; exact ht1_not hu)
          (fun u hu => by simp at hu)
    -- (3) ≥ (V + posPart(δ - uEff) / (h - 1)) * L log₂ q:
    --     If V₀ = 1 (r = 0, a = 1, h = U₀ - 1): since uEff ≤ 1 and h = U₀ - 1 ≥ 2, we do direct Placement I or
    --     note that for V₀ = 1, uEff = min(y, x), and we pick B of size U₀ containing tStar.1, etc.
    --     Actually for ANY V₀ ≥ 1: pick B of size U₀ containing tStar.1, C_{tStar.1} containing tStar.2 of size V₀!
    have hV_h1_lb : ((V : ℝ) + posPart (δ - uEff V₀ 1 S.xRate S.yRate) / ((hParam U₀ V₀ 1 : ℝ) - 1)) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist S.ZSigma_rv (S.Z_sub {tStar}) := by
      by_cases hV1 : V₀ = 1
      · -- V₀ = 1: a = 1, r = 0, h = U₀ - 1 ≥ 2, uEff = min(y, x) ≥ 1 / k... wait:
        -- Pick B_un of size h - 1 = U₀ - 2, plus one untouched relay u_a, plus tStar.1 (total U₀)!
        -- Then Y2_{tStar.1} is deterministic given K_{tStar}, leaving h relays; bounding one of them by uEff = min(y, x)
        -- leaves h - 1 untouched relays!
        have hrem : U₀ - 1 ≤ (Finset.univ.erase tStar.1 : Finset (Fin U)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨B_rem, hBrem_er, hBrem_card⟩ := Finset.exists_subset_card_eq hrem
        have ht1_not : tStar.1 ∉ B_rem := fun h => (Finset.mem_erase.mp (hBrem_er h)).1 rfl
        let B := insert tStar.1 B_rem
        have hBcard : B.card = U₀ := by rw [Finset.card_insert_of_notMem ht1_not, hBrem_card]; omega
        have hh_eq : hParam U₀ V₀ 1 = U₀ - 1 := by unfold hParam aParam; rw [hV1]
        have hBrem_ne : B_rem.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u_a, hua_mem⟩ := hBrem_ne
        let B_un := B_rem.erase u_a
        have hBun_card : B_un.card = hParam U₀ V₀ 1 - 1 := by rw [Finset.card_erase_of_mem hua_mem, hBrem_card, hh_eq]
        let C_u : Fin U → Finset (Fin V) := fun u => if u = tStar.1 then {tStar.2} else {⟨0, by omega⟩}
        let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
        let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B
        have hsum := lem_round2_residual_sum S hadm hval B hBcard C_u
          (fun u _ => by dsimp [C_u]; split_ifs <;> simp [hV1])
          {tStar} (Finset.card_singleton tStar) hne B_rem (Finset.subset_insert _ _)
          (fun u hu v hv => by
            have hu_eq : u = tStar.1 := (Finset.mem_insert.mp (Finset.mem_sdiff.mp hu).1).resolve_right (Finset.mem_sdiff.mp hu).2
            subst hu_eq; simp only [C_u, ↓reduceIte, Finset.mem_singleton] at hv; rw [hv]; exact Finset.mem_singleton_self _)
        have hsplit : ∑ u ∈ B_rem, rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T {tStar} ω)) =
            rvHc S.dist (S.Y2_rv u_a (C_u u_a) A_B) (fun ω => (X ω, S.K_T {tStar} ω)) +
            ∑ u ∈ B_un, rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T {tStar} ω)) :=
          (Finset.add_sum_erase _ _ hua_mem).symm
        have hua_ub := lem_Y2_ub_min S u_a (C_u u_a) A_B {tStar}
        have hua_rem : ((C_u u_a).image (fun v => (u_a, v)) \ {tStar}).card = V₀ - rParam V₀ 1 := by
          have hua_ne : u_a ≠ tStar.1 := fun h => ht1_not (h ▸ hua_mem)
          have hdisj : Disjoint ((C_u u_a).image (fun v => (u_a, v))) {tStar} := by
            rw [Finset.disjoint_left]; intro i hi hmem
            rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
            have := Finset.mem_singleton.mp hmem; cases this; exact hua_ne rfl
          rw [Finset.sdiff_eq_self_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          simp [C_u, hua_ne, hV1, rParam]
        rw [hua_rem] at hua_ub
        have hsum_un : posPart (δ - uEff V₀ 1 S.xRate S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            ∑ u ∈ B_un, rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T {tStar} ω)) := by
          unfold posPart uEff
          rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), zero_mul]
          refine max_le (Finset.sum_nonneg fun _ _ => rvHc_nonneg _ _ _) (by linarith)
        have hBun_ne : B_un.Nonempty := Finset.card_pos.mp (by omega)
        have hh1_eq : ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) = (hParam U₀ V₀ 1 : ℝ) - 1 := Nat.cast_sub (by omega)
        have hex : ∃ u ∈ B_un,
            (posPart (δ - uEff V₀ 1 S.xRate S.yRate) / ((hParam U₀ V₀ 1 : ℝ) - 1)) *
              ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
              rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T {tStar} ω)) := by
          by_contra hno; push Not at hno
          have hlt := Finset.sum_lt_sum_of_nonempty hBun_ne hno
          rw [Finset.sum_const, nsmul_eq_mul, hBun_card, hh1_eq] at hlt
          have hh1pos : (0 : ℝ) < (hParam U₀ V₀ 1 : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (hParam U₀ V₀ 1 : ℝ) := by exact_mod_cast hh
            linarith
          have hcancel : ((hParam U₀ V₀ 1 : ℝ) - 1) *
              ((posPart (δ - uEff V₀ 1 S.xRate S.yRate) / ((hParam U₀ V₀ 1 : ℝ) - 1)) *
                ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
              posPart (δ - uEff V₀ 1 S.xRate S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
            field_simp [ne_of_gt hh1pos]
          linarith
        obtain ⟨uStar, huStar, hY2_ge⟩ := hex
        have huStar_B : uStar ∈ B := Finset.mem_insert_of_mem (Finset.mem_erase.mp huStar).2
        have hdisj : Disjoint (cluster uStar) {tStar} := by
          rw [Finset.disjoint_left]; intro i hi hmem
          rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
          have := Finset.mem_singleton.mp hmem; cases this
          exact ht1_not (Finset.mem_erase.mp huStar).2
        let P : AdmissiblePattern U U₀ V V₀ :=
          { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
            B := B, hB := by omega
            C_u := C_u, hC_sub := fun _ _ => Finset.subset_univ _
            hC_card := fun u _ => by dsimp [C_u]; split_ifs <;> simp [hV1]
            D := B, hD_sub := Finset.Subset.refl _, hD_card := by omega }
        have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
        have hrel := lem_relay_untouched_lb S hadm hval P uStar {tStar} (by simp) hdisj huStar_B
        rw [hPA] at hrel
        -- H(X1_cluster uStar, Y2_{uStar} | W_M, Z_{tStar}) ≤ H(Z_Σ | Z_{tStar})
        have hdet : rvHc S.dist (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω))
            (fun ω => (S.ZSigma_rv ω, (S.W_all ω, S.Z_sub {tStar} ω))) = 0 := by
          let φ : S.ZSigmaType × ((User U V → Fin S.L → S.Fq) × (∀ i : ({tStar} : Finset (User U V)), S.ZType i.1)) →
              ((Fin V → S.X1Type) × S.Y2Type) := fun t =>
            (fun v => S.f1 (uStar, v) (t.2.1 (uStar, v)) (S.keyAssign (uStar, v) t.1),
             S.g2 uStar (C_u uStar) A_B (fun v => S.f2 (uStar, v.1) (t.2.1 (uStar, v.1)) (S.keyAssign (uStar, v.1) t.1) A_B))
          exact rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
        have hc1 := rvHc_chain_rule S.dist S.ZSigma_rv
          (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω)) (fun ω => (S.W_all ω, S.Z_sub {tStar} ω))
        have hc2 := rvHc_chain_rule S.dist
          (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω)) S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub {tStar} ω))
        have hsw := rvHc_equiv_left S.dist
          (fun ω => (S.ZSigma_rv ω, (S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω)))
          (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub {tStar} ω))
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        have hnn := rvHc_nonneg S.dist S.ZSigma_rv
          (fun ω => ((S.X1_cluster uStar ω, S.Y2_rv uStar (C_u uStar) A_B ω), (S.W_all ω, S.Z_sub {tStar} ω)))
        have hZdrop : rvHc S.dist S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub {tStar} ω)) =
            rvHc S.dist S.ZSigma_rv (S.Z_sub {tStar}) :=
          rvHc_drop_W_all S S.ZSigma_rv (S.Z_sub {tStar}) id (fun z i => S.keyAssign i.1 z) rfl rfl
        linarith
      · -- V₀ ≥ 2: a = 0, r = 1, h = U₀. Pick B_un of size U₀ - 1 avoiding tStar.1, B = insert tStar.1 B_un,
        -- C_{tStar.1} of size V₀ containing tStar.2!
        have hrem : U₀ - 1 ≤ (Finset.univ.erase tStar.1 : Finset (Fin U)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨B_un, hBun_er, hBun_card⟩ := Finset.exists_subset_card_eq hrem
        have ht1_not : tStar.1 ∉ B_un := fun h => (Finset.mem_erase.mp (hBun_er h)).1 rfl
        let B := insert tStar.1 B_un
        have hBcard : B.card = U₀ := by rw [Finset.card_insert_of_notMem ht1_not, hBun_card]; omega
        have hh_eq : hParam U₀ V₀ 1 = U₀ := by
          unfold hParam aParam; rw [Nat.div_eq_of_lt (by omega)]; simp
        have hr_eq : rParam V₀ 1 = 1 := Nat.mod_eq_of_lt (by omega)
        have hV_rem : V₀ - 1 ≤ (Finset.univ.erase tStar.2 : Finset (Fin V)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨Av', hAv'_er, hAv'_card⟩ := Finset.exists_subset_card_eq hV_rem
        have ht2_not : tStar.2 ∉ Av' := fun h => (Finset.mem_erase.mp (hAv'_er h)).1 rfl
        let Av := insert tStar.2 Av'
        have hAv_card : Av.card = V₀ := by rw [Finset.card_insert_of_notMem ht2_not, hAv'_card]; omega
        let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
        let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B
        have hsum := lem_round2_residual_sum S hadm hval B hBcard (fun _ => Av) (fun _ _ => hAv_card)
          {tStar} (Finset.card_singleton tStar) hne B (Finset.Subset.refl _) (fun u hu => by simp at hu)
        have hsplit : ∑ u ∈ B, rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T {tStar} ω)) =
            rvHc S.dist (S.Y2_rv tStar.1 Av A_B) (fun ω => (X ω, S.K_T {tStar} ω)) +
            ∑ u ∈ B_un, rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T {tStar} ω)) :=
          Finset.sum_insert ht1_not
        have hua_ub := lem_Y2_ub_min S tStar.1 Av A_B {tStar}
        have hua_rem : (Av.image (fun v => (tStar.1, v)) \ {tStar}).card = V₀ - rParam V₀ 1 := by
          have hmem : tStar ∈ Av.image (fun v => (tStar.1, v)) :=
            Finset.mem_image.mpr ⟨tStar.2, Finset.mem_insert_self _ _, rfl⟩
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          omega
        rw [hua_rem] at hua_ub
        have hsum_un : posPart (δ - uEff V₀ 1 S.xRate S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            ∑ u ∈ B_un, rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T {tStar} ω)) := by
          unfold posPart uEff
          rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), zero_mul]
          refine max_le (Finset.sum_nonneg fun _ _ => rvHc_nonneg _ _ _) (by linarith)
        have hBun_ne : B_un.Nonempty := Finset.card_pos.mp (by omega)
        have hh1_eq : ((hParam U₀ V₀ 1 - 1 : ℕ) : ℝ) = (hParam U₀ V₀ 1 : ℝ) - 1 := Nat.cast_sub (by omega)
        have hBun_card' : (B_un.card : ℝ) = (hParam U₀ V₀ 1 : ℝ) - 1 := by
          rw [← hh1_eq, hBun_card, hh_eq]
        have hex : ∃ u ∈ B_un,
            (posPart (δ - uEff V₀ 1 S.xRate S.yRate) / ((hParam U₀ V₀ 1 : ℝ) - 1)) *
              ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
              rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => (X ω, S.K_T {tStar} ω)) := by
          by_contra hno; push Not at hno
          have hlt := Finset.sum_lt_sum_of_nonempty hBun_ne hno
          rw [Finset.sum_const, nsmul_eq_mul, hBun_card'] at hlt
          have hh1pos : (0 : ℝ) < (hParam U₀ V₀ 1 : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (hParam U₀ V₀ 1 : ℝ) := by exact_mod_cast hh
            linarith
          have hcancel : ((hParam U₀ V₀ 1 : ℝ) - 1) *
              ((posPart (δ - uEff V₀ 1 S.xRate S.yRate) / ((hParam U₀ V₀ 1 : ℝ) - 1)) *
                ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
              posPart (δ - uEff V₀ 1 S.xRate S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
            field_simp [ne_of_gt hh1pos]
          linarith
        obtain ⟨uStar, huStar, hY2_ge⟩ := hex
        have huStar_B : uStar ∈ B := Finset.mem_insert_of_mem huStar
        have hdisj : Disjoint (cluster uStar) {tStar} := by
          rw [Finset.disjoint_left]; intro i hi hmem
          rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
          have := Finset.mem_singleton.mp hmem; cases this; exact ht1_not huStar
        let P : AdmissiblePattern U U₀ V V₀ :=
          { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
            B := B, hB := by omega
            C_u := fun _ => Av, hC_sub := fun _ _ => Finset.subset_univ _, hC_card := fun _ _ => by omega
            D := B, hD_sub := Finset.Subset.refl _, hD_card := by omega }
        have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
        have hrel := lem_relay_untouched_lb S hadm hval P uStar {tStar} (by simp) hdisj huStar_B
        rw [hPA] at hrel
        have hdet : rvHc S.dist (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω))
            (fun ω => (S.ZSigma_rv ω, (S.W_all ω, S.Z_sub {tStar} ω))) = 0 := by
          let φ : S.ZSigmaType × ((User U V → Fin S.L → S.Fq) × (∀ i : ({tStar} : Finset (User U V)), S.ZType i.1)) →
              ((Fin V → S.X1Type) × S.Y2Type) := fun t =>
            (fun v => S.f1 (uStar, v) (t.2.1 (uStar, v)) (S.keyAssign (uStar, v) t.1),
             S.g2 uStar Av A_B (fun v => S.f2 (uStar, v.1) (t.2.1 (uStar, v.1)) (S.keyAssign (uStar, v.1) t.1) A_B))
          exact rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
        have hc1 := rvHc_chain_rule S.dist S.ZSigma_rv
          (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω)) (fun ω => (S.W_all ω, S.Z_sub {tStar} ω))
        have hc2 := rvHc_chain_rule S.dist
          (fun ω => (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω)) S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub {tStar} ω))
        have hsw := rvHc_equiv_left S.dist
          (fun ω => (S.ZSigma_rv ω, (S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω)))
          (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub {tStar} ω))
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        have hnn := rvHc_nonneg S.dist S.ZSigma_rv
          (fun ω => ((S.X1_cluster uStar ω, S.Y2_rv uStar Av A_B ω), (S.W_all ω, S.Z_sub {tStar} ω)))
        have hZdrop : rvHc S.dist S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub {tStar} ω)) =
            rvHc S.dist S.ZSigma_rv (S.Z_sub {tStar}) :=
          rvHc_drop_W_all S S.ZSigma_rv (S.Z_sub {tStar}) id (fun z i => S.keyAssign i.1 z) rfl rfl
        linarith
    have hall : max (U : ℝ) (max ((V : ℝ) + δ / (hParam U₀ V₀ 1 : ℝ))
        ((V : ℝ) + posPart (δ - uEff V₀ 1 S.xRate S.yRate) / ((hParam U₀ V₀ 1 : ℝ) - 1))) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        (S.R_Sigma - S.R_Z) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), max_mul_of_nonneg _ _ (le_of_lt hLpos)]
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    nlinarith
  -- Extend from R_real to R_real_cl by continuity, then specialize at p 0 = 1!
  let δFn : (Fin 6 → ℝ) → ℝ := fun q => posPart (1 - ((U * V - 1 : ℕ) : ℝ) * (q 0 - 1))
  let F : (Fin 6 → ℝ) → ℝ := fun q =>
    (q 5 - q 4) - max (U : ℝ) (max ((V : ℝ) + δFn q / (hParam U₀ V₀ 1 : ℝ))
      ((V : ℝ) + posPart (δFn q - uEff V₀ 1 (q 2) (q 3)) / ((hParam U₀ V₀ 1 : ℝ) - 1)))
  have hcont_δ : Continuous δFn :=
    continuous_const.max (continuous_const.sub (continuous_const.mul ((continuous_apply 0).sub continuous_const)))
  have hcont_u : Continuous (fun q : Fin 6 → ℝ => uEff V₀ 1 (q 2) (q 3)) :=
    (continuous_apply 3).min (continuous_const.mul (continuous_apply 2))
  have hcont : Continuous F := by
    unfold F δFn posPart uEff
    fun_prop
  have hsub : R_real U U₀ V V₀ 1 ⊆ { q | 0 ≤ F q } := by
    rintro _ ⟨S, hval, rfl⟩
    have := hscheme S hval
    change 0 ≤ F S.rateTuple
    dsimp only [F, δFn, Scheme.rateTuple] at this ⊢; linarith
  have hcl := closure_minimal hsub (isClosed_Ici.preimage hcont) hp
  have hδ1 : δFn p = 1 := by simp [δFn, hRX, posPart]
  change 0 ≤ F p at hcl
  dsimp only [F] at hcl
  rw [hδ1] at hcl
  unfold recII; linarith

/-- Helper: every coordinate of `S.rateTuple` is nonnegative. -/
lemma Scheme.rateTuple_nonneg (S : Scheme U U₀ V V₀ T) (i : Fin 6) : 0 ≤ S.rateTuple i := by
  have hLpos := S.L_log2_pos
  have hlog_nn : ∀ (α : Type) [Fintype α] [Nonempty α], 0 ≤ log2 (Fintype.card α : ℝ) := fun α _ _ => by
    unfold log2; exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
      (le_of_lt (Real.log_pos (by norm_num)))
  fin_cases i
  · change 0 ≤ S.R_X1; unfold Scheme.R_X1; exact div_nonneg (hlog_nn S.X1Type) (le_of_lt hLpos)
  · change 0 ≤ S.R_Y1; unfold Scheme.R_Y1; exact div_nonneg (hlog_nn S.Y1Type) (le_of_lt hLpos)
  · change 0 ≤ S.xRate; unfold Scheme.xRate; exact div_nonneg (hlog_nn S.X2Type) (le_of_lt hLpos)
  · change 0 ≤ S.yRate; unfold Scheme.yRate; exact div_nonneg (hlog_nn S.Y2Type) (le_of_lt hLpos)
  · change 0 ≤ S.R_Z; unfold Scheme.R_Z; split
    · next hne =>
      refine div_nonneg ?_ (le_of_lt hLpos)
      obtain ⟨i₀, hi₀⟩ := hne
      exact le_trans (rvH_nonneg S.dist (S.Z_rv i₀)) (Finset.le_sup' (fun j => rvH S.dist (S.Z_rv j)) hi₀)
    · exact le_rfl
  · change 0 ≤ S.R_Sigma; unfold Scheme.R_Sigma; exact div_nonneg (rvH_nonneg S.dist S.ZSigma_rv) (le_of_lt hLpos)

/-- **Theorem 2, Part 3b (Compactness/subsequence deduction on `R_star` at `T = 1`)**:
    For ANY lower bound `R_Z_lb : ℝ → ℝ → ℝ` valid throughout `R_star ∩ {R_{X_1} = 1}`,
    every `p ∈ R_star U U₀ V V₀ 1` with `p 0 = 1` obeys
    `p 5 ≥ R_Z_lb (p 2) (p 3) + recII U U₀ V V₀ 1 (p 2) (p 3)`. -/
theorem thm_cluster_mi_part3_R_star (hadm : Admissible U U₀ V V₀ 1)
    (R_Z_lb : ℝ → ℝ → ℝ)
    (hRZ_valid : ∀ q ∈ R_star U U₀ V V₀ 1, q 0 = 1 → R_Z_lb (q 2) (q 3) ≤ q 4)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ 1) (hRX : p 0 = 1) :
    R_Z_lb (p 2) (p 3) + recII U U₀ V V₀ 1 (p 2) (p 3) ≤ p 5 := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨_, _, _, hh, _, _, _, _, _⟩ := admissible_facts hadm
  -- Since p ∈ closure {q | ∃ r ∈ R_real, r ≤ q}, pick sequence q_n → p with r_n ∈ R_real, r_n ≤ q_n
  rw [R_star, Metric.mem_closure_iff] at hp
  have hseq : ∀ n : ℕ, ∃ r ∈ R_real U U₀ V V₀ 1, ∃ q : Fin 6 → ℝ,
      (∀ i, r i ≤ q i) ∧ dist p q < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨q, ⟨r, hr, hle⟩, hdist⟩ := hp (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨r, hr, q, hle, hdist⟩
  choose r hr q hle hdist using hseq
  -- Every r n has nonnegative entries (rates of a valid Scheme are ≥ 0) and ≤ p i + 1
  have hr_nonneg : ∀ n i, 0 ≤ r n i := by
    intro n i
    rcases hr n with ⟨S, _, heq⟩
    rw [← heq]
    exact S.rateTuple_nonneg i
  have hr_ub : ∀ n i, r n i ≤ p i + 1 := by
    intro n i
    have h1 : dist (p i) (q n i) < 1 / ((n : ℝ) + 1) :=
      lt_of_le_of_lt (dist_le_pi_dist p (q n) i) (hdist n)
    rw [Real.dist_eq] at h1
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith [(abs_lt.mp h1).1, hle n i]
  -- r n lies in compact box K = Set.univ.pi (fun i => Set.Icc 0 (p i + 1))
  let K : Set (Fin 6 → ℝ) := Set.univ.pi fun i => Set.Icc 0 (p i + 1)
  have hK_compact : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
  have hr_in_K : ∀ n, r n ∈ K := fun n i _ => ⟨hr_nonneg n i, hr_ub n i⟩
  obtain ⟨rStar, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hr_in_K
  -- rStar ∈ R_real_cl
  have hrStar_cl : rStar ∈ R_real_cl U U₀ V V₀ 1 :=
    mem_closure_of_tendsto hφ_tendsto (Filter.Eventually.of_forall fun k => hr (φ k))
  -- q (φ k) → p, so rStar ≤ p componentwise
  have hq_tendsto : Filter.Tendsto (fun k => q (φ k)) Filter.atTop (nhds p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_comm]
    have hle_φ : N ≤ φ k := le_trans hk (StrictMono.id_le hφ_mono k)
    have h1 : 1 / ((φ k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hε).mp hN
      have h3 : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hle_φ
      nlinarith
    exact lt_trans (hdist (φ k)) h1
  have hrStar_le_p : ∀ i, rStar i ≤ p i := by
    intro i
    exact le_of_tendsto_of_tendsto
      ((continuous_apply i).continuousAt.tendsto.comp hφ_tendsto)
      ((continuous_apply i).continuousAt.tendsto.comp hq_tendsto)
      (Filter.Eventually.of_forall fun k => hle (φ k) i)
  -- rStar 0 = 1 since r (φ k) 0 ≥ 1 and rStar 0 ≤ p 0 = 1
  have hrStar_0 : rStar 0 = 1 := by
    have hge1 : 1 ≤ rStar 0 := ge_of_tendsto
      ((continuous_apply 0).continuousAt.tendsto.comp hφ_tendsto)
      (Filter.Eventually.of_forall fun k => by
        dsimp only [Function.comp_apply]
        rcases hr (φ k) with ⟨S, hval, heq⟩
        rw [← heq]; exact (scheme_comm_cuts S hadm hval).1)
    linarith [hrStar_le_p 0]
  -- Apply Part 3a to rStar
  have hexcess := thm_cluster_mi_part3_real_cl hadm rStar hrStar_cl hrStar_0
  -- Construct pTilde := Function.update p 4 (rStar 4) ∈ R_star (since rStar ∈ R_real_cl and rStar ≤ pTilde!)
  let pTilde : Fin 6 → ℝ := Function.update p 4 (rStar 4)
  have hpTilde_star : pTilde ∈ R_star U U₀ V V₀ 1 := by
    rw [R_star, Metric.mem_closure_iff]
    intro ε hε
    rw [R_real_cl, Metric.mem_closure_iff] at hrStar_cl
    obtain ⟨r0, hr0, hdist0⟩ := hrStar_cl ε hε
    let q0 : Fin 6 → ℝ := fun i => pTilde i + (r0 i - rStar i)
    refine ⟨q0, ⟨r0, hr0, fun i => ?_⟩, ?_⟩
    · have hle_i : rStar i ≤ pTilde i := by
        dsimp [pTilde]; by_cases hi : i = 4
        · subst hi; simp
        · simp [hi, hrStar_le_p i]
      dsimp [q0]; linarith
    · rw [dist_pi_lt_iff hε]; intro i
      have h1 : dist (pTilde i) (q0 i) = dist (rStar i) (r0 i) := by
        dsimp [q0]; rw [Real.dist_eq, Real.dist_eq]; ring_nf
      rw [h1]
      exact lt_of_le_of_lt (dist_le_pi_dist rStar r0 i) hdist0
  have hpTilde_0 : pTilde 0 = 1 := by simp [pTilde, hRX]
  have hrStar_4_lb : R_Z_lb (p 2) (p 3) ≤ rStar 4 := by
    have h := hRZ_valid pTilde hpTilde_star hpTilde_0
    simpa [pTilde] using h
  -- recII is non-increasing in (x, y)
  have hrecII_anti : recII U U₀ V V₀ 1 (p 2) (p 3) ≤ recII U U₀ V V₀ 1 (rStar 2) (rStar 3) := by
    unfold recII
    have hh1_pos : (0 : ℝ) < (hParam U₀ V₀ 1 : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (hParam U₀ V₀ 1 : ℝ) := by exact_mod_cast hh
      linarith
    have hu_le : uEff V₀ 1 (rStar 2) (rStar 3) ≤ uEff V₀ 1 (p 2) (p 3) :=
      min_le_min (hrStar_le_p 3) (mul_le_mul_of_nonneg_left (hrStar_le_p 2) (Nat.cast_nonneg _))
    exact max_le_max_left _ (max_le_max_left _ (add_le_add le_rfl
      (div_le_div_of_nonneg_right (max_le_max_left 0 (by linarith)) (le_of_lt hh1_pos))))
  linarith [hrStar_le_p 5]

/-- **Theorem 2, Part 3c (`recII` at vertex `b = 0` for `T = 1`, Eq. 17)**:
    `recII(1 / (U₀ V₀ - 1), V₀ / (U₀ V₀ - 1)) = max(U, V + V₀ / (U₀ V₀ - 1))`. -/
lemma recII_at_b0_T1 (hadm : Admissible U U₀ V V₀ 1) :
    recII U U₀ V V₀ 1 (1 / ((U₀ * V₀ - 1 : ℕ) : ℝ)) ((V₀ : ℝ) / ((U₀ * V₀ - 1 : ℕ) : ℝ)) =
    max (U : ℝ) ((V : ℝ) + (V₀ : ℝ) / ((U₀ * V₀ - 1 : ℕ) : ℝ)) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, _, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  unfold recII uEff posPart; dsimp only
  set k : ℕ := U₀ * V₀ - 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by
      have : 1 ≤ (U₀ - 1) * V₀ := Nat.mul_pos (by omega) (by omega)
      have : (U₀ - 1) * V₀ ≤ U₀ * V₀ := Nat.mul_le_mul_right V₀ (by omega)
      omega
    exact Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < (hParam U₀ V₀ 1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh1_pos : (0 : ℝ) < (hParam U₀ V₀ 1 : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (hParam U₀ V₀ 1 : ℝ) := by exact_mod_cast hh
    linarith
  have hmin_eq : min ((V₀ : ℝ) / (k : ℝ)) (((V₀ - rParam V₀ 1 : ℕ) : ℝ) * (1 / (k : ℝ))) =
      ((V₀ - rParam V₀ 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [mul_one_div, min_eq_right]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (le_of_lt hk_pos)
  rw [hmin_eq]
  -- (k : ℝ) = h * V₀ - r
  have hk_eq : (k : ℝ) = (hParam U₀ V₀ 1 : ℝ) * (V₀ : ℝ) - (rParam V₀ 1 : ℝ) := by
    have hk_nat : k + 1 = U₀ * V₀ := Nat.sub_add_cancel (by
      have : 1 ≤ (U₀ - 1) * V₀ := Nat.mul_pos (by omega) (by omega)
      have : (U₀ - 1) * V₀ ≤ U₀ * V₀ := Nat.mul_le_mul_right V₀ (by omega)
      omega)
    have hh_nat : hParam U₀ V₀ 1 + aParam V₀ 1 = U₀ := Nat.sub_add_cancel (by omega)
    have h1 : (k : ℝ) + 1 = (U₀ : ℝ) * (V₀ : ℝ) := by exact_mod_cast hk_nat
    have h2 : (hParam U₀ V₀ 1 : ℝ) + (aParam V₀ 1 : ℝ) = (U₀ : ℝ) := by exact_mod_cast hh_nat
    have h3 : (aParam V₀ 1 : ℝ) * (V₀ : ℝ) + (rParam V₀ 1 : ℝ) = 1 := by exact_mod_cast hdiv
    nlinarith
  have hVr_eq : ((V₀ - rParam V₀ 1 : ℕ) : ℝ) = (V₀ : ℝ) - (rParam V₀ 1 : ℝ) := Nat.cast_sub (le_of_lt hr)
  have hsub_eq : 1 - ((V₀ - rParam V₀ 1 : ℕ) : ℝ) / (k : ℝ) =
      ((hParam U₀ V₀ 1 : ℝ) - 1) * (V₀ : ℝ) / (k : ℝ) := by
    rw [hVr_eq]; field_simp [ne_of_gt hk_pos]; linarith
  rw [hsub_eq]
  have hnonneg : 0 ≤ ((hParam U₀ V₀ 1 : ℝ) - 1) * (V₀ : ℝ) / (k : ℝ) := by positivity
  rw [max_eq_right hnonneg]
  have hdiv_eq : ((hParam U₀ V₀ 1 : ℝ) - 1) * (V₀ : ℝ) / (k : ℝ) / ((hParam U₀ V₀ 1 : ℝ) - 1) =
      (V₀ : ℝ) / (k : ℝ) := by
    field_simp [ne_of_gt hh1_pos, ne_of_gt hk_pos]
  rw [hdiv_eq]
  -- Also 1 / h ≤ V₀ / k since k = h * V₀ - r ≤ h * V₀!
  have hle : 1 / (hParam U₀ V₀ 1 : ℝ) ≤ (V₀ : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ hh_pos hk_pos]
    linarith [Nat.cast_nonneg (α := ℝ) (rParam V₀ 1)]
  rw [max_eq_right (add_le_add le_rfl hle)]

end Theorem2Part2And3

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
