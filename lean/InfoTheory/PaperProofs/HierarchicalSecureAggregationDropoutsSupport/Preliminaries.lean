import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Model

/-!
# Feasibility Threshold (Proposition 1) and Round-1 Basics (Lemma 1)

Formalizes:
- Uniform-input and linear-sum entropy lemmas on `S.dist = Uniform(W_M) × P_Z(Z_Σ)`
- Coordinate-wise independence lifting (`rvIc_zero_of_coord_indep`)
- **Proposition 1** (`prop_feasibility`): no valid scheme exists if `U₀ = 1` or `T ≥ (U₀ - 1) * V₀`
- **Lemma 1** (`lem_round1_basics`):
  1. Local-sum and single-user injectivity, `R_{X_1} ≥ 1`, `R_{Y_1} ≥ 1`
  2. Delayed-packet Round-1 server privacy (7) and `UL` entropy lower bounds (8)
  3. Round-1 residual uncertainty (9)
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

namespace Scheme

variable {U U₀ V V₀ T : ℕ} (S : Scheme U U₀ V V₀ T)

/-- Restriction of inputs `W` to a user subset `A`. -/
def W_sub (A : Finset (User U V)) (ω : S.Ω) : ∀ _ : A, Fin S.L → S.Fq :=
  fun i => ω.1 i.1

/-- Restriction of keys `Z` to a user subset `A`. -/
def Z_sub (A : Finset (User U V)) (ω : S.Ω) : ∀ i : A, S.ZType i.1 :=
  fun i => S.Z_rv i.1 ω

/-- Helper: `log₂ |Fin L → Fq| = L * log₂ |Fq|`. -/
lemma log2_card_vec :
    log2 (Fintype.card (Fin S.L → S.Fq) : ℝ) = (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  unfold log2
  have hq : (0 : ℝ) < (Fintype.card S.Fq : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  push_cast
  rw [Real.log_pow, mul_div_assoc]

/-- Helper: `log₂ |∀ _ : A, Fin L → Fq| = |A| * L * log₂ |Fq|`. -/
lemma log2_card_sub (A : Finset (User U V)) :
    log2 (Fintype.card (∀ _ : A, Fin S.L → S.Fq) : ℝ) =
      (A.card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  rw [Fintype.card_fun, Fintype.card_coe]
  unfold log2
  have hq : (0 : ℝ) < (Fintype.card (Fin S.L → S.Fq) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  push_cast
  rw [Real.log_pow, mul_div_assoc]
  congr 1
  exact S.log2_card_vec

/-- Entropy of `W_A` given `(W_B, Z_Σ)` equals `|A \ B| * L * log₂ |Fq|`. -/
lemma rvHc_W_sub_given_W_ZSigma (A B : Finset (User U V)) :
    rvHc S.dist (S.W_sub A) (fun ω => (S.W_sub B ω, S.ZSigma_rv ω)) =
      ((A \ B).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  -- Use independence of W from Z_Σ and uniform distribution of W on User U V → Fin L → Fq
  have h1 : rvH S.dist (fun ω => (S.W_sub A ω, (S.W_sub B ω, S.ZSigma_rv ω))) =
      rvH (ProbDist.uniform : ProbDist (User U V → Fin S.L → S.Fq))
        (fun w => (fun (i : (A ∪ B : Finset (User U V))) => w i.1)) +
      rvH S.P_Z id := by
    let e : ((∀ _ : A, Fin S.L → S.Fq) × ((∀ _ : B, Fin S.L → S.Fq) × S.ZSigmaType)) ≃
        ((∀ _ : A, Fin S.L → S.Fq) × (∀ _ : B, Fin S.L → S.Fq)) × S.ZSigmaType :=
      (Equiv.prodAssoc _ _ _).symm
    have hsw : rvH S.dist (fun ω => (S.W_sub A ω, (S.W_sub B ω, S.ZSigma_rv ω))) =
        rvH S.dist (fun ω => ((S.W_sub A ω, S.W_sub B ω), S.ZSigma_rv ω)) :=
      (rvH_equiv S.dist _ e).symm
    rw [hsw]
    unfold rvH dist W_sub ZSigma_rv
    have hmp := map_prod_pair (ProbDist.uniform : ProbDist (User U V → Fin S.L → S.Fq)) S.P_Z
      (fun w => (fun (i : A) => w i.1, fun (i : B) => w i.1)) id
    dsimp only [id] at hmp
    rw [hmp, shannonEntropy_prod]
    congr 1
    let P_W : ProbDist (User U V → Fin S.L → S.Fq) := ProbDist.uniform
    have hle1 : rvH P_W (fun w => (fun (i : A) => w i.1, fun (i : B) => w i.1)) ≤
        rvH P_W (fun w (i : (A ∪ B : Finset (User U V))) => w i.1) := by
      let φ : (∀ _ : (A ∪ B : Finset (User U V)), Fin S.L → S.Fq) →
          (∀ _ : A, Fin S.L → S.Fq) × (∀ _ : B, Fin S.L → S.Fq) :=
        fun f => (fun i => f ⟨i.1, Finset.mem_union_left B i.2⟩,
                  fun i => f ⟨i.1, Finset.mem_union_right A i.2⟩)
      exact rvH_comp_le P_W (fun w (i : (A ∪ B : Finset (User U V))) => w i.1) φ
    have hle2 : rvH P_W (fun w (i : (A ∪ B : Finset (User U V))) => w i.1) ≤
        rvH P_W (fun w => (fun (i : A) => w i.1, fun (i : B) => w i.1)) := by
      let ψ : (∀ _ : A, Fin S.L → S.Fq) × (∀ _ : B, Fin S.L → S.Fq) →
          (∀ _ : (A ∪ B : Finset (User U V)), Fin S.L → S.Fq) :=
        fun p i => if h : i.1 ∈ A then p.1 ⟨i.1, h⟩
          else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
      have hcongr : ∀ w : User U V → Fin S.L → S.Fq,
          (fun (i : (A ∪ B : Finset (User U V))) => w i.1) =
            ψ (fun (i : A) => w i.1, fun (i : B) => w i.1) := by
        intro w; funext i; simp only [ψ]; split_ifs <;> rfl
      rw [rvH_congr hcongr]
      exact rvH_comp_le P_W (fun w => (fun (i : A) => w i.1, fun (i : B) => w i.1)) ψ
    exact le_antisymm hle1 hle2
  have h2 : rvH S.dist (fun ω => (S.W_sub B ω, S.ZSigma_rv ω)) =
      rvH (ProbDist.uniform : ProbDist (User U V → Fin S.L → S.Fq))
        (fun w (i : B) => w i.1) + rvH S.P_Z id := by
    unfold rvH dist W_sub ZSigma_rv
    have hmp := map_prod_pair (ProbDist.uniform : ProbDist (User U V → Fin S.L → S.Fq)) S.P_Z
      (fun w (i : B) => w i.1) id
    dsimp only [id] at hmp
    rw [hmp, shannonEntropy_prod]
  -- Now compute uniform pushforward entropy for any subset C : Finset (User U V)
  have hunif : ∀ C : Finset (User U V),
      rvH (ProbDist.uniform : ProbDist (User U V → Fin S.L → S.Fq))
        (fun w (i : C) => w i.1) =
        (C.card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    intro C
    let e : (User U V → Fin S.L → S.Fq) ≃
        (∀ _ : C, Fin S.L → S.Fq) × (∀ _ : (Finset.univ \ C : Finset (User U V)), Fin S.L → S.Fq) :=
      { toFun := fun w => (fun i => w i.1, fun i => w i.1)
        invFun := fun p i => if h : i ∈ C then p.1 ⟨i, h⟩
          else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        left_inv := fun w => by funext i; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨p1, p2⟩ => by
          refine Prod.ext (by funext ⟨i, hi⟩; simp [hi]) (by
            funext ⟨i, hi⟩
            have hni : i ∉ C := (Finset.mem_sdiff.mp hi).2
            simp [hni]) }
    have hfib : ∀ a : (∀ _ : C, Fin S.L → S.Fq),
        (Finset.univ.filter (fun w : User U V → Fin S.L → S.Fq =>
          (fun (i : C) => w i.1) = a)).card =
          Fintype.card (∀ _ : (Finset.univ \ C : Finset (User U V)), Fin S.L → S.Fq) := by
      intro a
      refine Finset.card_bij (fun w _ => fun (i : (Finset.univ \ C : Finset (User U V))) => w i.1)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        funext i
        by_cases hi : i ∈ C
        · exact congrFun (h1.trans h2.symm) ⟨i, hi⟩
        · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      · intro b _
        refine ⟨e.symm (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext ⟨i, hi⟩; simp [e, hi]
        · funext ⟨i, hi⟩
          have hni : i ∉ C := (Finset.mem_sdiff.mp hi).2
          simp [e, hni]
    have hmap := uniform_map_of_const_fiber (f := fun (w : User U V → Fin S.L → S.Fq) (i : C) => w i.1)
      (Fintype.card (∀ _ : (Finset.univ \ C : Finset (User U V)), Fin S.L → S.Fq)) hfib
    unfold rvH
    rw [hmap]
    have hu := rvH_uniform (α := ∀ _ : C, Fin S.L → S.Fq)
    unfold rvH at hu
    have hid : shannonEntropy ((ProbDist.uniform : ProbDist (∀ _ : C, Fin S.L → S.Fq)).map id) =
        shannonEntropy (ProbDist.uniform : ProbDist (∀ _ : C, Fin S.L → S.Fq)) :=
      shannonEntropy_map_equiv (Equiv.refl _) _
    rw [hid] at hu
    rw [hu, S.log2_card_sub C]
  unfold rvHc
  rw [h1, h2, hunif (A ∪ B), hunif B]
  have hcard : ((A ∪ B).card : ℝ) - (B.card : ℝ) = ((A \ B).card : ℝ) := by
    have hnat' : (A ∪ B) \ B = A \ B := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hnat2 : (A \ B).card + B.card = (A ∪ B).card := by
      rw [← hnat']; exact Finset.card_sdiff_add_card_eq_card Finset.subset_union_right
    have hR : ((A \ B).card : ℝ) + (B.card : ℝ) = ((A ∪ B).card : ℝ) := by exact_mod_cast hnat2
    linarith
  rw [add_sub_add_right_eq_sub, ← sub_mul, hcard]

/-- Entropy of `S_A = ∑_{i ∈ A} W_i` given `(W_B, Z_Σ)` equals `L * log₂ |Fq|` whenever `A \ B ≠ ∅`. -/
lemma rvHc_sumSet_given_W_ZSigma (A B : Finset (User U V)) (hne : (A \ B).Nonempty) :
    rvHc S.dist (S.sumSet A) (fun ω => (S.W_sub B ω, S.ZSigma_rv ω)) =
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀A : i₀ ∈ A := (Finset.mem_sdiff.mp hi₀).1
  have hi₀B : i₀ ∉ B := (Finset.mem_sdiff.mp hi₀).2
  -- Upper bound: ≤ log₂ |Fin L → Fq| = L * log₂ |Fq|
  have hub : rvHc S.dist (S.sumSet A) (fun ω => (S.W_sub B ω, S.ZSigma_rv ω)) ≤
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    rw [← S.log2_card_vec]
    exact rvHc_le_log2_card _ _ _
  -- Lower bound: conditioning further on W_{A.erase i₀} makes S_A equivalent to W_{i₀}
  have hlb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
      rvHc S.dist (S.sumSet A) (fun ω => (S.W_sub B ω, S.ZSigma_rv ω)) := by
    have h1 : rvHc S.dist (S.sumSet A)
        (fun ω => (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω)) ≤
        rvHc S.dist (S.sumSet A) (fun ω => (S.W_sub B ω, S.ZSigma_rv ω)) := by
      let φ : ((∀ _ : (B ∪ A.erase i₀ : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType) →
          ((∀ _ : B, Fin S.L → S.Fq) × S.ZSigmaType) :=
        fun t => (fun j => t.1 ⟨j.1, Finset.mem_union_left _ j.2⟩, t.2)
      exact rvHc_cond_comp_le S.dist (S.sumSet A) _ φ
    -- Given (W_{B ∪ A.erase i₀}, Z_Σ), S_A determines W_{i₀} and vice versa!
    have h2 : rvHc S.dist (S.W_sub {i₀})
        (fun ω => (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω)) ≤
        rvHc S.dist (S.sumSet A)
          (fun ω => (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω)) := by
      let φ : (Fin S.L → S.Fq) ×
          ((∀ _ : (B ∪ A.erase i₀ : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType) →
          (∀ _ : ({i₀} : Finset (User U V)), Fin S.L → S.Fq) :=
        fun t _ l => t.1 l - ∑ j : (A.erase i₀ : Finset (User U V)),
          t.2.1 ⟨j.1, Finset.mem_union_right B j.2⟩ l
      have hφ : ∀ ω : S.Ω, S.W_sub {i₀} ω =
          φ (S.sumSet A ω, (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω)) := by
        intro ω; funext ⟨j, hj⟩ l
        have hji : j = i₀ := Finset.mem_singleton.mp hj
        subst hji
        simp only [φ, W_sub, sumSet]
        rw [Finset.sum_coe_sort (A.erase j) (fun k => ω.1 k l)]
        rw [← Finset.add_sum_erase A (fun k => ω.1 k l) hi₀A]
        ring
      have hz := rvHc_eq_zero_of_det S.dist (S.W_sub {i₀})
        (fun ω => (S.sumSet A ω, (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω))) φ hφ
      have hcr1 := rvHc_chain_rule S.dist (S.sumSet A) (S.W_sub {i₀})
        (fun ω => (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω))
      have hcr2 := rvHc_chain_rule S.dist (S.W_sub {i₀}) (S.sumSet A)
        (fun ω => (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω))
      have hsw := rvHc_equiv_left S.dist
        (fun ω => (S.sumSet A ω, S.W_sub {i₀} ω)) (Equiv.prodComm _ _)
        (fun ω => (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist (S.sumSet A)
        (fun ω => (S.W_sub {i₀} ω, (S.W_sub (B ∪ A.erase i₀) ω, S.ZSigma_rv ω)))
      linarith
    have h3 := S.rvHc_W_sub_given_W_ZSigma {i₀} (B ∪ A.erase i₀)
    have hcard : ({i₀} \ (B ∪ A.erase i₀) : Finset (User U V)).card = 1 := by
      have hni : i₀ ∉ B ∪ A.erase i₀ := by simp [hi₀B]
      rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hni),
        Finset.card_singleton]
    rw [hcard, Nat.cast_one, one_mul] at h3
    linarith
  exact le_antisymm hub hlb

/-- Same entropy `L * log₂ |Fq|` for `S_A` given `K_T` whenever `A \ Tset ≠ ∅`. -/
lemma rvHc_sumSet_given_K_T (A Tset : Finset (User U V)) (hne : (A \ Tset).Nonempty) :
    rvHc S.dist (S.sumSet A) (S.K_T Tset) =
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
  have hub : rvHc S.dist (S.sumSet A) (S.K_T Tset) ≤ (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    rw [← S.log2_card_vec]
    exact rvHc_le_log2_card _ _ _
  have hlb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤ rvHc S.dist (S.sumSet A) (S.K_T Tset) := by
    rw [← S.rvHc_sumSet_given_W_ZSigma A Tset hne]
    let φ : ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
      fun t => (t.1, fun i => S.keyAssign i.1 t.2)
    exact rvHc_cond_comp_le S.dist (S.sumSet A) _ φ
  exact le_antisymm hub hlb

/-- **Proposition 1 (Feasibility Threshold)**:
    No valid scheme exists if `U₀ = 1` or if `T ≥ (U₀ - 1) * V₀`
    (assuming `1 ≤ U₀ ≤ U` and `1 ≤ V₀ ≤ V`). -/
theorem prop_feasibility {U U₀ V V₀ T : ℕ}
    (hU0 : 1 ≤ U₀) (hUU0 : U₀ ≤ U) (hV0 : 1 ≤ V₀) (hVV0 : V₀ ≤ V)
    (hfail : U₀ = 1 ∨ (U₀ - 1) * V₀ ≤ T) :
    ¬ ∃ S : Scheme U U₀ V V₀ T, S.IsValid := by
  rintro ⟨S, hval⟩
  have hTge : (U₀ - 1) * V₀ ≤ T := by
    rcases hfail with rfl | h
    · simp
    · exact h
  -- Pick B = D of size U₀ containing relay 0, and A_u = C_u of size V₀ for every relay u
  let u0 : Fin U := ⟨0, by omega⟩
  obtain ⟨B, _, hBcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin U)))
    (n := U₀) (by simp [hUU0])
  -- Ensure u0 ∈ B (or just pick any u0 ∈ B!)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u1, hu1B⟩ := hBne
  obtain ⟨A0, _, hA0card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin V)))
    (n := V₀) (by simp [hVV0])
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := fun _ => A0
      hA := fun _ => by omega
      B := B
      hB := by omega
      C_u := fun _ => A0
      hC_sub := fun _ _ => Finset.Subset.refl _
      hC_card := fun _ _ => by omega
      D := B
      hD_sub := Finset.Subset.refl _
      hD_card := by omega }
  -- Set Tset = ⋃_{u ∈ B.erase u1} ({u} × A0)
  let Tset : Finset (User U V) := Finset.univ.filter (fun i => i.1 ∈ B.erase u1 ∧ i.2 ∈ A0)
  have hTcard : Tset.card = (U₀ - 1) * V₀ := by
    have heq : Tset = (B.erase u1) ×ˢ A0 := by
      ext ⟨u, v⟩; simp [Tset]
    rw [heq, Finset.card_product, Finset.card_erase_of_mem hu1B, hBcard, hA0card]
  have hTle : Tset.card ≤ T := by omega
  let A1 : Finset (User U V) := Finset.univ.filter (fun i => i.1 = u1 ∧ i.2 ∈ A0)
  -- Check that A_set = A1 ∪ Tset (disjoint)
  have hdisj : Disjoint A1 Tset := by
    rw [Finset.disjoint_left]
    intro i hi1 hiT
    have h1 := (Finset.mem_filter.mp hi1).2.1
    have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hiT).2.1).1
    exact h2 h1
  have hunion : P.A_set = A1 ∪ Tset := by
    ext ⟨u, v⟩
    simp only [AdmissiblePattern.A_set, A1, Tset, P, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_erase]
    by_cases hu : u = u1
    · subst hu; simp [hu1B]
    · simp [hu]
  -- (Y1_B P, Y2_D P) is deterministic given ((X1_cluster u1, X2_cluster u1 P.A_set), K_T Tset)
  have hdet_Y : rvHc S.dist (fun ω => (S.Y1_B P ω, S.Y2_D P ω))
      (fun ω => ((S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω), S.K_T Tset ω)) = 0 := by
    let φ : ((Fin V → S.X1Type) ×
        (∀ _ : (Finset.univ.filter fun v : Fin V => (u1, v) ∈ P.A_set), S.X2Type)) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        (∀ _ : P.B, S.Y1Type) × (∀ _ : P.D, S.Y2Type) := fun t =>
      (fun u => if hu : u.1 = u1 then
          S.g1 u.1 (P.A_u u.1) (fun v => t.1.1 v.1)
        else
          S.g1 u.1 (P.A_u u.1) (fun v =>
            have hmem : (u.1, v.1) ∈ Tset := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hu, u.2⟩, v.2⟩
            S.f1 (u.1, v.1) (t.2.1 ⟨(u.1, v.1), hmem⟩) (t.2.2 ⟨(u.1, v.1), hmem⟩)),
       fun u => if hu : u.1 = u1 then
          S.g2 u.1 (P.C_u u.1) P.A_set (fun v =>
            have hmem : (u1, v.1) ∈ P.A_set := by
              simp [AdmissiblePattern.A_set, P, hu1B, v.2]
            t.1.2 ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
        else
          S.g2 u.1 (P.C_u u.1) P.A_set (fun v =>
            have hmem : (u.1, v.1) ∈ Tset := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hu, u.2⟩, v.2⟩
            S.f2 (u.1, v.1) (t.2.1 ⟨(u.1, v.1), hmem⟩) (t.2.2 ⟨(u.1, v.1), hmem⟩) P.A_set))
    refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
    · dsimp only [φ, Y1_B, Y1_rv, X1_cluster, K_T, Z_rv]
      split_ifs with hu
      · subst hu; rfl
      · rfl
    · dsimp only [φ, Y2_D, Y2_rv, X2_cluster, K_T, Z_rv]
      split_ifs with hu
      · subst hu; rfl
      · rfl
  -- By decodability, H(S_A | X1_u1, X2_u1, K_T) = 0
  have hdecA : rvHc S.dist (S.sumSet P.A_set)
      (fun ω => ((S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω), S.K_T Tset ω)) = 0 := by
    have hdec := hval.dec P
    have h1 : rvHc S.dist (S.sumSet P.A_set)
        (fun ω => ((S.Y1_B P ω, S.Y2_D P ω),
          ((S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω), S.K_T Tset ω))) = 0 := by
      have hle := rvHc_cond_comp_le S.dist (S.sumSet P.A_set)
        (fun ω => ((S.Y1_B P ω, S.Y2_D P ω),
          ((S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω), S.K_T Tset ω))) Prod.fst
      linarith [rvHc_nonneg S.dist (S.sumSet P.A_set)
        (fun ω => ((S.Y1_B P ω, S.Y2_D P ω),
          ((S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω), S.K_T Tset ω)))]
    exact rvHc_zero_of_trans S.dist _ _ _ h1 hdet_Y
  -- S_{A1} = S_A - ∑_{i ∈ Tset} W_i is deterministic given (S_A, K_T), so H(S_{A1} | X1_u1, X2_u1, K_T) = 0
  have hdet_A1 : rvHc S.dist (S.sumSet A1)
      (fun ω => ((S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω), S.K_T Tset ω)) = 0 := by
    let ψ : (Fin S.L → S.Fq) ×
        (((Fin V → S.X1Type) ×
          (∀ _ : (Finset.univ.filter fun v : Fin V => (u1, v) ∈ P.A_set), S.X2Type)) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        (Fin S.L → S.Fq) :=
      fun t l => t.1 l - ∑ i : Tset, t.2.2.1 i l
    have hψ : ∀ ω, S.sumSet A1 ω = ψ (S.sumSet P.A_set ω,
        ((S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω), S.K_T Tset ω)) := by
      intro ω; funext l
      simp only [ψ, sumSet, K_T]
      rw [hunion, Finset.sum_union hdisj, Finset.sum_coe_sort Tset (fun i => ω.1 i l)]
      ring
    exact rvHc_zero_of_trans S.dist _ _ _ (rvHc_eq_zero_of_det S.dist _ _ ψ hψ) hdecA
  -- By relay-u1 privacy, I(S_{A1}; (X1_u1, X2_u1) | K_T) = 0
  have hpriv := hval.rel_priv P u1 Tset hTle
  have hmi0 : rvIc S.dist (S.sumSet A1)
      (fun ω => (S.X1_cluster u1 ω, S.X2_cluster u1 P.A_set ω)) (S.K_T Tset) = 0 :=
    rvIc_zero_of_comp_left S.dist S.W_all (fun w l => ∑ i ∈ A1, w i l) _ _ hpriv
  have hH0 : rvHc S.dist (S.sumSet A1) (S.K_T Tset) = 0 := by
    rw [← rvHc_eq_of_rvIc_zero S.dist _ _ _ hmi0]
    exact hdet_A1
  -- Contradiction: A1 \ Tset is nonempty so H(S_{A1} | K_T) = L * log₂ |Fq| > 0
  have hA0ne : A0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v1, hv1⟩ := hA0ne
  have hne : (A1 \ Tset).Nonempty := by
    refine ⟨(u1, v1), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hv1⟩
    · intro hmem; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).2.1).1 rfl
  have hpos := S.rvHc_sumSet_given_K_T A1 Tset hne
  linarith [S.L_log2_pos]

/-- Helper: independence of `W_{M \ A}` from `(W_A, Z_Σ)` allows dropping `W_{M \ A}` when
    computing conditional entropy of any function of `(W_A, Z_Σ)`. -/
lemma rvHc_drop_indep_W {α β : Type*} [Fintype α] [Fintype β]
    (A : Finset (User U V)) (f : (∀ _ : A, Fin S.L → S.Fq) × S.ZSigmaType → α)
    (g : (∀ _ : A, Fin S.L → S.Fq) × S.ZSigmaType → β) :
    rvHc S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => (S.W_sub (Finset.univ \ A) ω, g (S.W_sub A ω, S.ZSigma_rv ω))) =
    rvHc S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => g (S.W_sub A ω, S.ZSigma_rv ω)) := by
  -- Show I(W_{M \ A}; (W_A, Z_Σ)) = 0, then apply data processing to (f, g)
  have hmi0 : rvIc S.dist (S.W_sub (Finset.univ \ A))
      (fun ω => (S.W_sub A ω, S.ZSigma_rv ω)) (fun _ => ()) = 0 := by
    rw [rvIc_eq_sub]
    have h1 : rvHc S.dist (S.W_sub (Finset.univ \ A)) (fun _ => ()) =
        ((Finset.univ \ A).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      have hle1 := S.rvHc_W_sub_given_W_ZSigma (Finset.univ \ A) ∅
      simp only [Finset.sdiff_empty] at hle1
      -- H(W_{M\A} | ()) ≥ H(W_{M\A} | W_∅, Z_Σ) = |M\A| * L * log2 q ≥ H(W_{M\A} | ())
      have hge : rvHc S.dist (S.W_sub (Finset.univ \ A))
          (fun ω => (S.W_sub ∅ ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (S.W_sub (Finset.univ \ A)) (fun _ => ()) :=
        rvHc_cond_comp_le S.dist _ _ (fun _ => ())
      have hub : rvHc S.dist (S.W_sub (Finset.univ \ A)) (fun _ => ()) ≤
          ((Finset.univ \ A).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        rw [← S.log2_card_sub (Finset.univ \ A)]
        exact rvHc_le_log2_card _ _ _
      linarith
    have h2 : rvHc S.dist (S.W_sub (Finset.univ \ A))
        (fun ω => ((S.W_sub A ω, S.ZSigma_rv ω), ())) =
        ((Finset.univ \ A).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      have heq : rvHc S.dist (S.W_sub (Finset.univ \ A))
          (fun ω => ((S.W_sub A ω, S.ZSigma_rv ω), ())) =
          rvHc S.dist (S.W_sub (Finset.univ \ A)) (fun ω => (S.W_sub A ω, S.ZSigma_rv ω)) :=
        rvHc_cond_equiv S.dist _ (fun ω => (S.W_sub A ω, S.ZSigma_rv ω)) (Equiv.prodPUnit _).symm
      rw [heq, S.rvHc_W_sub_given_W_ZSigma]
      have hs : (Finset.univ \ A) \ A = Finset.univ \ A := by ext x; simp
      rw [hs]
    linarith
  -- By data processing: I(W_{M\A}; (f, g) | ()) = 0, so I(W_{M\A}; f | g) = 0
  have hmi_fg : rvIc S.dist (S.W_sub (Finset.univ \ A))
      (fun ω => (g (S.W_sub A ω, S.ZSigma_rv ω), f (S.W_sub A ω, S.ZSigma_rv ω))) (fun _ => ()) = 0 :=
    rvIc_zero_of_comp_right S.dist _ _ (fun t => (g t, f t)) _ hmi0
  rw [rvIc_chain_rule] at hmi_fg
  have hnn1 := rvIc_nonneg S.dist (S.W_sub (Finset.univ \ A))
    (fun ω => g (S.W_sub A ω, S.ZSigma_rv ω)) (fun _ => ())
  have hnn2 := rvIc_nonneg S.dist (S.W_sub (Finset.univ \ A))
    (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
    (fun ω => (g (S.W_sub A ω, S.ZSigma_rv ω), ()))
  have hmi_f : rvIc S.dist (S.W_sub (Finset.univ \ A))
      (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => (g (S.W_sub A ω, S.ZSigma_rv ω), ())) = 0 := by linarith
  have hmi_f' : rvIc S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (S.W_sub (Finset.univ \ A))
      (fun ω => g (S.W_sub A ω, S.ZSigma_rv ω)) = 0 := by
    rw [rvIc_symm] at hmi_f
    rw [rvIc_eq_sub] at hmi_f ⊢
    have ha := rvHc_cond_equiv S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => g (S.W_sub A ω, S.ZSigma_rv ω)) (Equiv.prodPUnit _).symm
    let e : ((∀ _ : (Finset.univ \ A : Finset (User U V)), Fin S.L → S.Fq) × β) ≃
        ((∀ _ : (Finset.univ \ A : Finset (User U V)), Fin S.L → S.Fq) × (β × Unit)) :=
      (Equiv.refl _).prodCongr (Equiv.prodPUnit β).symm
    have hb := rvHc_cond_equiv S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => (S.W_sub (Finset.univ \ A) ω, g (S.W_sub A ω, S.ZSigma_rv ω))) e
    change rvHc S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => (g (S.W_sub A ω, S.ZSigma_rv ω), ())) =
      rvHc S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => g (S.W_sub A ω, S.ZSigma_rv ω)) at ha
    change rvHc S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => (S.W_sub (Finset.univ \ A) ω, (g (S.W_sub A ω, S.ZSigma_rv ω), ()))) =
      rvHc S.dist (fun ω => f (S.W_sub A ω, S.ZSigma_rv ω))
      (fun ω => (S.W_sub (Finset.univ \ A) ω, g (S.W_sub A ω, S.ZSigma_rv ω))) at hb
    linarith
  exact rvHc_eq_of_rvIc_zero S.dist _ _ _ hmi_f'

/-- **Lemma 1, Part 1a (Local-sum injectivity)**:
    For every relay `u` and arrival set `A_u ⊆ Fin V` (`|A_u| ≥ V₀`),
    `H(S_{A_u} | Z_Σ, Y_u^{(1)}(A_u)) = 0`. -/
theorem lem_round1_local_sum_inj (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (u : Fin U) (A_u : Finset (Fin V)) (hAu : V₀ ≤ A_u.card) :
    rvHc S.dist (S.sumSet (A_u.image (fun v => (u, v))))
      (fun ω => (S.ZSigma_rv ω, S.Y1_rv u A_u ω)) = 0 := by
  rcases hadm with ⟨hU0, hUU0, hV0, hVV0, _⟩
  -- Pick D ⊆ Finset.univ.erase u of size U₀ (possible since U₀ < U)
  have herase : U₀ ≤ (Finset.univ.erase u : Finset (Fin U)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq herase
  have huD : u ∉ D := fun h => (Finset.mem_erase.mp (hDsub h)).1 rfl
  let A_arr : Fin U → Finset (Fin V) := fun w => if w = u then A_u else Finset.univ
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := A_arr
      hA := fun w => by
        dsimp only [A_arr]; split_ifs
        · exact hAu
        · simp; omega
      B := Finset.univ
      hB := by simp; omega
      C_u := A_arr
      hC_sub := fun _ _ => Finset.Subset.refl _
      hC_card := fun w _ => by
        dsimp only [A_arr]; split_ifs
        · exact hAu
        · simp; omega
      D := D
      hD_sub := Finset.subset_univ _
      hD_card := by omega }
  let Au_set : Finset (User U V) := A_u.image (fun v => (u, v))
  have hsubA : Au_set ⊆ P.A_set := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [P, A_arr, hv]⟩
  -- Given (W_{M \ Au_set}, (Z_Σ, Y_u^{(1)}(A_u))), we deterministically compute (Y1_B P, Y2_D P)
  have hdet_Y : rvHc S.dist (fun ω => (S.Y1_B P ω, S.Y2_D P ω))
      (fun ω => (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω))) = 0 := by
    let φ : (∀ _ : (Finset.univ \ Au_set : Finset (User U V)), Fin S.L → S.Fq) ×
        (S.ZSigmaType × S.Y1Type) →
        (∀ _ : P.B, S.Y1Type) × (∀ _ : P.D, S.Y2Type) := fun t =>
      (fun w => if hw : w.1 = u then t.2.2
        else S.g1 w.1 (P.A_u w.1) (fun v =>
          have hmem : (w.1, v.1) ∈ Finset.univ \ Au_set := by
            rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun h => ?_⟩
            rcases Finset.mem_image.mp h with ⟨v', _, hpair⟩
            exact hw (Prod.mk.inj hpair).1.symm
          S.f1 (w.1, v.1) (t.1 ⟨(w.1, v.1), hmem⟩) (S.keyAssign (w.1, v.1) t.2.1)),
       fun w => S.g2 w.1 (P.C_u w.1) P.A_set (fun v =>
          have hwne : w.1 ≠ u := fun h => huD (h ▸ w.2)
          have hmem : (w.1, v.1) ∈ Finset.univ \ Au_set := by
            rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun h => ?_⟩
            rcases Finset.mem_image.mp h with ⟨v', _, hpair⟩
            exact hwne (Prod.mk.inj hpair).1.symm
          S.f2 (w.1, v.1) (t.1 ⟨(w.1, v.1), hmem⟩) (S.keyAssign (w.1, v.1) t.2.1) P.A_set))
    refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · cases w with | mk w_val hw_mem =>
      dsimp only [φ, Y1_B, W_sub, ZSigma_rv, Z_rv]
      split_ifs with hw
      · subst hw
        change S.Y1_rv w_val (if w_val = w_val then A_u else Finset.univ) ω = S.Y1_rv w_val A_u ω
        rw [ite_eq_left rfl]
      · rfl
    · rfl
  -- By decodability, H(S_A | W_{M \ Au_set}, Z_Σ, Y_u) = 0
  have hdecA : rvHc S.dist (S.sumSet P.A_set)
      (fun ω => (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω))) = 0 := by
    have hdec := hval.dec P
    have h1 : rvHc S.dist (S.sumSet P.A_set)
        (fun ω => ((S.Y1_B P ω, S.Y2_D P ω),
          (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω)))) = 0 := by
      have hle := rvHc_cond_comp_le S.dist (S.sumSet P.A_set)
        (fun ω => ((S.Y1_B P ω, S.Y2_D P ω),
          (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω)))) Prod.fst
      linarith [rvHc_nonneg S.dist (S.sumSet P.A_set)
        (fun ω => ((S.Y1_B P ω, S.Y2_D P ω),
          (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω))))]
    exact rvHc_zero_of_trans S.dist _ _ _ h1 hdet_Y
  -- Subtract W_{A \ Au_set} to get H(S_{Au_set} | W_{M \ Au_set}, Z_Σ, Y_u) = 0
  have hdet_Au : rvHc S.dist (S.sumSet Au_set)
      (fun ω => (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω))) = 0 := by
    let ψ : (Fin S.L → S.Fq) ×
        ((∀ _ : (Finset.univ \ Au_set : Finset (User U V)), Fin S.L → S.Fq) ×
          (S.ZSigmaType × S.Y1Type)) → (Fin S.L → S.Fq) :=
      fun t l => t.1 l - ∑ i : (P.A_set \ Au_set : Finset (User U V)),
        t.2.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ l
    have hψ : ∀ ω, S.sumSet Au_set ω = ψ (S.sumSet P.A_set ω,
        (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω))) := by
      intro ω; funext l
      simp only [ψ, sumSet, W_sub]
      rw [Finset.sum_coe_sort (P.A_set \ Au_set) (fun i => ω.1 i l)]
      have hunion : Au_set ∪ (P.A_set \ Au_set) = P.A_set := Finset.union_sdiff_of_subset hsubA
      have hdisj : Disjoint Au_set (P.A_set \ Au_set) := disjoint_sdiff_self_right
      have hsum_split : ∑ i ∈ P.A_set, ω.1 i l =
          ∑ i ∈ Au_set, ω.1 i l + ∑ i ∈ P.A_set \ Au_set, ω.1 i l := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsum_split, add_sub_cancel_right]
    exact rvHc_zero_of_trans S.dist _ _ _ (rvHc_eq_zero_of_det S.dist _ _ ψ hψ) hdecA
  -- Drop W_{M \ Au_set} by independence from (W_{Au_set}, Z_Σ)
  let fAu : (∀ _ : Au_set, Fin S.L → S.Fq) × S.ZSigmaType → (Fin S.L → S.Fq) :=
    fun t l => ∑ i : Au_set, t.1 i l
  let gAu : (∀ _ : Au_set, Fin S.L → S.Fq) × S.ZSigmaType → S.ZSigmaType × S.Y1Type :=
    fun t => (t.2, S.g1 u A_u (fun v =>
      have hmem : (u, v.1) ∈ Au_set := Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩
      S.f1 (u, v.1) (t.1 ⟨(u, v.1), hmem⟩) (S.keyAssign (u, v.1) t.2)))
  have hdrop := S.rvHc_drop_indep_W Au_set fAu gAu
  have hf_eq : (fun ω => fAu (S.W_sub Au_set ω, S.ZSigma_rv ω)) = S.sumSet Au_set := by
    funext ω l; simp only [fAu, W_sub, sumSet]; exact Finset.sum_coe_sort Au_set (fun i => ω.1 i l)
  rw [hf_eq] at hdrop
  change rvHc S.dist (S.sumSet Au_set)
      (fun ω => (S.W_sub (Finset.univ \ Au_set) ω, (S.ZSigma_rv ω, S.Y1_rv u A_u ω))) =
    rvHc S.dist (S.sumSet Au_set) (fun ω => (S.ZSigma_rv ω, S.Y1_rv u A_u ω)) at hdrop
  linarith

/-- Helper for Lemma 1, Part 1b: `H(W_i | Z_Σ, X_i^{(1)}) = 0`. -/
lemma lem_round1_single_user_inj_ZSigma (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (i : User U V) :
    rvHc S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, S.X1_rv i ω)) = 0 := by
  have ⟨hU0, hUU0, hV0, hVV0, _⟩ := hadm
  have hloc := S.lem_round1_local_sum_inj hadm hval i.1 Finset.univ (by simp; omega)
  let M_u : Finset (User U V) := (Finset.univ : Finset (Fin V)).image (fun v => (i.1, v))
  have hiM : i ∈ M_u := Finset.mem_image.mpr ⟨i.2, Finset.mem_univ _, rfl⟩
  have hdet_Y : rvHc S.dist (fun ω => (S.ZSigma_rv ω, S.Y1_rv i.1 Finset.univ ω))
      (fun ω => (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω))) = 0 := by
    let φ : (∀ _ : (Finset.univ \ {i} : Finset (User U V)), Fin S.L → S.Fq) ×
        (S.ZSigmaType × S.X1Type) → S.ZSigmaType × S.Y1Type := fun t =>
      (t.2.1, S.g1 i.1 Finset.univ (fun v =>
        if hv : v.1 = i.2 then t.2.2
        else
          have hmem : (i.1, v.1) ∈ Finset.univ \ {i} := by
            rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun h => ?_⟩
            exact hv (Prod.mk.inj (Finset.mem_singleton.mp h)).2
          S.f1 (i.1, v.1) (t.1 ⟨(i.1, v.1), hmem⟩) (S.keyAssign (i.1, v.1) t.2.1)))
    refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
    refine Prod.ext rfl ?_
    dsimp only [φ, Y1_rv, W_sub, ZSigma_rv, X1_rv, Z_rv]
    congr 1; funext v
    split_ifs with hv
    · cases i; dsimp only at hv; subst hv; rfl
    · rfl
  have hdecM : rvHc S.dist (S.sumSet M_u)
      (fun ω => (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω))) = 0 := by
    have h1 : rvHc S.dist (S.sumSet M_u)
        (fun ω => ((S.ZSigma_rv ω, S.Y1_rv i.1 Finset.univ ω),
          (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω)))) = 0 := by
      have hle := rvHc_cond_comp_le S.dist (S.sumSet M_u)
        (fun ω => ((S.ZSigma_rv ω, S.Y1_rv i.1 Finset.univ ω),
          (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω)))) Prod.fst
      linarith [rvHc_nonneg S.dist (S.sumSet M_u)
        (fun ω => ((S.ZSigma_rv ω, S.Y1_rv i.1 Finset.univ ω),
          (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω))))]
    exact rvHc_zero_of_trans S.dist _ _ _ h1 hdet_Y
  have hdet_Wi : rvHc S.dist (S.W_rv i)
      (fun ω => (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω))) = 0 := by
    let ψ : (Fin S.L → S.Fq) ×
        ((∀ _ : (Finset.univ \ {i} : Finset (User U V)), Fin S.L → S.Fq) ×
          (S.ZSigmaType × S.X1Type)) → (Fin S.L → S.Fq) :=
      fun t l => t.1 l - ∑ j : (M_u.erase i : Finset (User U V)),
        t.2.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_erase.mp j.2).1 (Finset.mem_singleton.mp h)⟩⟩ l
    have hψ : ∀ ω, S.W_rv i ω = ψ (S.sumSet M_u ω,
        (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω))) := by
      intro ω; funext l
      simp only [ψ, W_rv, sumSet, W_sub]
      rw [Finset.sum_coe_sort (M_u.erase i) (fun j => ω.1 j l)]
      rw [← Finset.add_sum_erase M_u (fun j => ω.1 j l) hiM]
      ring
    exact rvHc_zero_of_trans S.dist _ _ _ (rvHc_eq_zero_of_det S.dist _ _ ψ hψ) hdecM
  let fi : (∀ _ : ({i} : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType → (Fin S.L → S.Fq) :=
    fun t => t.1 ⟨i, Finset.mem_singleton_self i⟩
  let gi : (∀ _ : ({i} : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType → S.ZSigmaType × S.X1Type :=
    fun t => (t.2, S.f1 i (t.1 ⟨i, Finset.mem_singleton_self i⟩) (S.keyAssign i t.2))
  have hdrop := S.rvHc_drop_indep_W {i} fi gi
  have hfi : (fun ω => fi (S.W_sub {i} ω, S.ZSigma_rv ω)) = S.W_rv i := rfl
  have hgi : (fun ω => gi (S.W_sub {i} ω, S.ZSigma_rv ω)) =
      fun ω => (S.ZSigma_rv ω, S.X1_rv i ω) := rfl
  have hgi2 : (fun ω => (S.W_sub (Finset.univ \ {i}) ω, gi (S.W_sub {i} ω, S.ZSigma_rv ω))) =
      fun ω => (S.W_sub (Finset.univ \ {i}) ω, (S.ZSigma_rv ω, S.X1_rv i ω)) := rfl
  rw [hfi, hgi, hgi2] at hdrop
  linarith

/-- Helper: `I(W_i; Z_Σ | Z_i) = 0` because `W_i` is independent of `Z_Σ` and `Z_i = keyAssign i Z_Σ`. -/
lemma rvIc_W_ZSigma_given_Z (i : User U V) :
    rvIc S.dist (S.W_rv i) S.ZSigma_rv (S.Z_rv i) = 0 := by
  rw [rvIc_eq_sub]
  have h1 : rvHc S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, S.Z_rv i ω)) =
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    have heq := rvHc_det_drop S.dist (S.W_rv i) (S.Z_rv i) S.ZSigma_rv (S.keyAssign i) (fun _ => rfl)
    have hsw := rvHc_cond_equiv S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, S.Z_rv i ω)) (Equiv.prodComm _ _)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have h2 := S.rvHc_sumSet_given_W_ZSigma {i} ∅ (by simp)
    have hs : S.sumSet {i} = S.W_rv i := by funext ω l; simp [sumSet, W_rv]
    rw [hs] at h2
    have h3 : rvHc S.dist (S.W_rv i) (fun ω => (S.W_sub ∅ ω, S.ZSigma_rv ω)) =
        rvHc S.dist (S.W_rv i) S.ZSigma_rv := by
      have h0 := rvHc_eq_zero_of_det S.dist (S.W_sub ∅) S.ZSigma_rv
        (fun _ j => absurd j.2 (Finset.notMem_empty _))
        (fun _ => funext fun j => absurd j.2 (Finset.notMem_empty _))
      exact rvHc_zero_drop_cond S.dist (S.W_rv i) (S.W_sub ∅) S.ZSigma_rv h0
    linarith
  have hle : rvHc S.dist (S.W_rv i) (S.Z_rv i) ≤ (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    rw [← S.log2_card_vec]; exact rvHc_le_log2_card _ _ _
  have hge := rvHc_conditioning_reduces S.dist (S.W_rv i) S.ZSigma_rv (S.Z_rv i)
  linarith

/-- **Lemma 1, Part 1b (Single-user injectivity and first-round rate floors)**:
    For every user `i`, `H(W_i | Z_i, X_i^{(1)}) = 0`, and `1 ≤ R_{X_1}`, `1 ≤ R_{Y_1}`. -/
theorem lem_round1_single_user_inj (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (i : User U V) :
    rvHc S.dist (S.W_rv i) (fun ω => (S.Z_rv i ω, S.X1_rv i ω)) = 0 := by
  have hWi_ZSigma := S.lem_round1_single_user_inj_ZSigma hadm hval i
  have hmi_ind := S.rvIc_W_ZSigma_given_Z i
  -- Since X_i^{(1)} is a function of (W_i, Z_i), I((W_i, X_i^{(1)}); Z_Σ | Z_i) = I(W_i; Z_Σ | Z_i) = 0
  have hmi_WX : rvIc S.dist (fun ω => (S.X1_rv i ω, S.W_rv i ω)) S.ZSigma_rv (S.Z_rv i) = 0 := by
    rw [rvIc_eq_sub]
    have ha : rvHc S.dist (fun ω => (S.X1_rv i ω, S.W_rv i ω)) (S.Z_rv i) =
        rvHc S.dist (S.W_rv i) (S.Z_rv i) := by
      have h1 := rvHc_equiv_left S.dist (fun ω => (S.X1_rv i ω, S.W_rv i ω)) (Equiv.prodComm _ _) (S.Z_rv i)
      dsimp only [Equiv.prodComm_apply, Prod.swap] at h1
      rw [← h1, rvHc_chain_rule]
      have h0 := rvHc_eq_zero_of_det S.dist (S.X1_rv i) (fun ω => (S.W_rv i ω, S.Z_rv i ω))
        (fun t => S.f1 i t.1 t.2) (fun _ => rfl)
      linarith
    have hb : rvHc S.dist (fun ω => (S.X1_rv i ω, S.W_rv i ω)) (fun ω => (S.ZSigma_rv ω, S.Z_rv i ω)) =
        rvHc S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, S.Z_rv i ω)) := by
      have h1 := rvHc_equiv_left S.dist (fun ω => (S.X1_rv i ω, S.W_rv i ω)) (Equiv.prodComm _ _)
        (fun ω => (S.ZSigma_rv ω, S.Z_rv i ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at h1
      rw [← h1, rvHc_chain_rule]
      have h0 := rvHc_eq_zero_of_det S.dist (S.X1_rv i)
        (fun ω => (S.W_rv i ω, (S.ZSigma_rv ω, S.Z_rv i ω)))
        (fun t => S.f1 i t.1 t.2.2) (fun _ => rfl)
      linarith
    rw [rvIc_eq_sub] at hmi_ind
    linarith
  rw [rvIc_symm, rvIc_chain_rule] at hmi_WX
  have hnn1 := rvIc_nonneg S.dist S.ZSigma_rv (S.X1_rv i) (S.Z_rv i)
  have hnn2 := rvIc_nonneg S.dist S.ZSigma_rv (S.W_rv i) (fun ω => (S.X1_rv i ω, S.Z_rv i ω))
  have hmi_cond : rvIc S.dist (S.W_rv i) S.ZSigma_rv (fun ω => (S.X1_rv i ω, S.Z_rv i ω)) = 0 := by
    rw [rvIc_symm]; linarith
  have heq := rvHc_eq_of_rvIc_zero S.dist _ _ _ hmi_cond
  have hsw1 := rvHc_cond_equiv S.dist (S.W_rv i)
    (fun ω => (S.X1_rv i ω, S.Z_rv i ω)) (Equiv.prodComm _ _)
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw1
  have hle : rvHc S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, (S.X1_rv i ω, S.Z_rv i ω))) ≤
      rvHc S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, S.X1_rv i ω)) := by
    let φ : S.ZSigmaType × (S.X1Type × S.ZType i) → S.ZSigmaType × S.X1Type := fun t => (t.1, t.2.1)
    exact rvHc_cond_comp_le S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, (S.X1_rv i ω, S.Z_rv i ω))) φ
  have hnn3 := rvHc_nonneg S.dist (S.W_rv i) (fun ω => (S.ZSigma_rv ω, (S.X1_rv i ω, S.Z_rv i ω)))
  linarith

theorem lem_round1_rates_ge_one (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid) :
    1 ≤ S.R_X1 ∧ 1 ≤ S.R_Y1 := by
  have ⟨hU0, hUU0, hV0, hVV0, _⟩ := hadm
  let u0 : Fin U := ⟨0, by omega⟩
  let v0 : Fin V := ⟨0, by omega⟩
  let i0 : User U V := (u0, v0)
  constructor
  · have hinj := S.lem_round1_single_user_inj hadm hval i0
    have hsw_c := rvHc_cond_equiv S.dist (S.W_rv i0)
      (fun ω => (S.X1_rv i0 ω, S.Z_rv i0 ω)) (Equiv.prodComm _ _)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw_c
    have hcr1 := rvHc_chain_rule S.dist (S.X1_rv i0) (S.W_rv i0) (S.Z_rv i0)
    have hcr2 := rvHc_chain_rule S.dist (S.W_rv i0) (S.X1_rv i0) (S.Z_rv i0)
    have hsw := rvHc_equiv_left S.dist (fun ω => (S.X1_rv i0 ω, S.W_rv i0 ω))
      (Equiv.prodComm _ _) (S.Z_rv i0)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hdet := rvHc_eq_zero_of_det S.dist (S.X1_rv i0) (fun ω => (S.W_rv i0 ω, S.Z_rv i0 ω))
      (fun t => S.f1 i0 t.1 t.2) (fun _ => rfl)
    have hW : rvHc S.dist (S.W_rv i0) (S.Z_rv i0) = (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
      have hub : rvHc S.dist (S.W_rv i0) (S.Z_rv i0) ≤ (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
        rw [← S.log2_card_vec]; exact rvHc_le_log2_card _ _ _
      have hlb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤ rvHc S.dist (S.W_rv i0) (S.Z_rv i0) := by
        have h1 := S.rvHc_sumSet_given_W_ZSigma {i0} ∅ (by simp)
        have hs : S.sumSet {i0} = S.W_rv i0 := by funext ω l; simp [sumSet, W_rv]
        rw [hs] at h1
        have h2 := rvHc_cond_comp_le S.dist (S.W_rv i0)
          (fun ω => (S.W_sub ∅ ω, S.ZSigma_rv ω)) (fun t => S.keyAssign i0 t.2)
        change rvHc S.dist (S.W_rv i0) (fun ω => (S.W_sub ∅ ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (S.W_rv i0) (S.Z_rv i0) at h2
        linarith
      exact le_antisymm hub hlb
    have hle_card := rvHc_le_log2_card S.dist (S.X1_rv i0) (S.Z_rv i0)
    unfold R_X1
    rw [one_le_div S.L_log2_pos]
    linarith
  · have hinj := S.lem_round1_local_sum_inj hadm hval u0 Finset.univ (by simp; omega)
    let M0 : Finset (User U V) := (Finset.univ : Finset (Fin V)).image (fun v => (u0, v))
    have hcr1 := rvHc_chain_rule S.dist (S.Y1_rv u0 Finset.univ) (S.sumSet M0) S.ZSigma_rv
    have hcr2 := rvHc_chain_rule S.dist (S.sumSet M0) (S.Y1_rv u0 Finset.univ) S.ZSigma_rv
    have hsw := rvHc_equiv_left S.dist (fun ω => (S.Y1_rv u0 Finset.univ ω, S.sumSet M0 ω))
      (Equiv.prodComm _ _) S.ZSigma_rv
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hsw_c := rvHc_cond_equiv S.dist (S.sumSet M0)
      (fun ω => (S.Y1_rv u0 Finset.univ ω, S.ZSigma_rv ω)) (Equiv.prodComm _ _)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw_c
    have hnn := rvHc_nonneg S.dist (S.Y1_rv u0 Finset.univ) (fun ω => (S.sumSet M0 ω, S.ZSigma_rv ω))
    have hS : rvHc S.dist (S.sumSet M0) S.ZSigma_rv = (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
      have h1 := S.rvHc_sumSet_given_W_ZSigma M0 ∅ (by
        refine ⟨(u0, v0), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v0, Finset.mem_univ _, rfl⟩,
          Finset.notMem_empty _⟩⟩)
      have h0 := rvHc_eq_zero_of_det S.dist (S.W_sub ∅) S.ZSigma_rv
        (fun _ j => absurd j.2 (Finset.notMem_empty _))
        (fun _ => funext fun j => absurd j.2 (Finset.notMem_empty _))
      have hd := rvHc_zero_drop_cond S.dist (S.sumSet M0) (S.W_sub ∅) S.ZSigma_rv h0
      linarith
    have hle_card := rvHc_le_log2_card S.dist (S.Y1_rv u0 Finset.univ) S.ZSigma_rv
    unfold R_Y1
    rw [one_le_div S.L_log2_pos]
    linarith

/-- Helper: joint probability `P(W = w, Z_T = z_T)` under `S.dist` is independent of `w`. -/
lemma dist_pmf_W_ZT_indep (Tset : Finset (User U V))
    (w₁ w₂ : User U V → Fin S.L → S.Fq) (zT : ∀ i : Tset, S.ZType i.1) :
    (S.dist.map (fun ω => (ω.1, S.Z_sub Tset ω))).pmf (w₁, zT) =
      (S.dist.map (fun ω => (ω.1, S.Z_sub Tset ω))).pmf (w₂, zT) := by
  classical
  have h1 : ∀ w, (S.dist.map (fun ω => (ω.1, S.Z_sub Tset ω))).pmf (w, zT) =
      ((1 : ℝ) / (Fintype.card (User U V → Fin S.L → S.Fq) : ℝ)) *
        (S.P_Z.map (fun z (i : Tset) => S.keyAssign i.1 z)).pmf zT := by
    intro w
    have hmp := map_prod_pair (ProbDist.uniform : ProbDist (User U V → Fin S.L → S.Fq)) S.P_Z
      id (fun z (i : Tset) => S.keyAssign i.1 z)
    dsimp only [id] at hmp
    change (S.dist.map (fun ω => (ω.1, (fun (i : Tset) => S.keyAssign i.1 ω.2)))).pmf (w, zT) = _
    unfold dist
    rw [hmp]
    simp only [ProbDist.prod]
    congr 1
    simp [ProbDist.map, ProbDist.uniform]
  rw [h1 w₁, h1 w₂]

/-- **Coordinate-wise independence lifting**:
    If `Y` is conditionally independent of each `W_i` (`i ∉ Tset`) given `(W_{M \ {i}}, Z_{Tset})`,
    then `I(W_{M \ Tset}; Y | K_{Tset}) = 0`. -/
lemma rvIc_zero_of_coord_indep {α : Type*} [Fintype α]
    (Tset : Finset (User U V)) (Y : S.Ω → α)
    (hcoord : ∀ i : User U V, i ∉ Tset →
      rvIc S.dist (S.W_rv i) Y
        (fun ω => (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω)) = 0) :
    rvIc S.dist (S.W_sub (Finset.univ \ Tset)) Y (S.K_T Tset) = 0 := by
  classical
  -- Step 1: P(W = w, Y = y, Z_T = z_T) is invariant under updating any coordinate i ∉ Tset
  have hstep : ∀ (i : User U V), i ∉ Tset →
      ∀ (w : User U V → Fin S.L → S.Fq) (v : Fin S.L → S.Fq) (y : α) (zT : ∀ j : Tset, S.ZType j.1),
      (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (w, y, zT) =
      (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (Function.update w i v, y, zT) := by
    intro i hi w v y zT
    let Pi := S.dist.map (fun ω => (S.W_rv i ω, Y ω, (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω)))
    have hci : Pi = condIndepDist Pi := by
      have h0 := hcoord i hi
      rw [rvIc_eq_condMutualInfo, condMutualInfo_eq_zero_iff] at h0
      exact h0
    let w_rest : ∀ _ : (Finset.univ.erase i : Finset (User U V)), Fin S.L → S.Fq :=
      fun j => w j.1
    have hpmf_eq : ∀ (u : Fin S.L → S.Fq),
        (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (Function.update w i u, y, zT) =
          Pi.pmf (u, y, (w_rest, zT)) := by
      intro u
      simp only [Pi, ProbDist.map]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (ω.1, Y ω, S.Z_sub Tset ω) = (Function.update w i u, y, zT) ↔
          (S.W_rv i ω, Y ω, (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω)) = (u, y, (w_rest, zT)) := by
        simp only [Prod.mk.injEq, W_rv, W_sub]
        constructor
        · rintro ⟨hw, hy, hz⟩
          refine ⟨by rw [hw]; simp, hy, ?_, hz⟩
          funext ⟨j, hj⟩
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          dsimp only [W_sub]; rw [hw]; simp [Function.update, hji, w_rest]
        · rintro ⟨hu, hy, hrest, hz⟩
          refine ⟨?_, hy, hz⟩
          funext j
          by_cases hji : j = i
          · subst hji; simp [hu]
          · simp only [Function.update, hji, ↓reduceDIte]
            exact congrFun hrest ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
      by_cases h : (ω.1, Y ω, S.Z_sub Tset ω) = (Function.update w i u, y, zT)
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    have hupd_self : Function.update w i (w i) = w := Function.update_eq_self i w
    rw [← hupd_self, hpmf_eq (w i), hupd_self, hpmf_eq v]
    rw [hci]
    -- Both sides of condIndepDist Pi differ only in Pxz.pmf (w i, (w_rest, zT)) vs Pxz.pmf (v, (w_rest, zT))
    simp only [condIndepDist]
    split_ifs with h0
    · rfl
    · congr 2
      -- Show Pxz.pmf (w i, (w_rest, zT)) = Pxz.pmf (v, (w_rest, zT)) using dist_pmf_W_ZT_indep!
      have hxz : ∀ u : Fin S.L → S.Fq,
          (Pi.map fun t => (t.1, t.2.2)).pmf (u, (w_rest, zT)) =
            (S.dist.map (fun ω => (ω.1, S.Z_sub Tset ω))).pmf (Function.update w i u, zT) := by
        intro u
        rw [map_comp_eq]
        simp only [ProbDist.map, Function.comp_def]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hiff : (S.W_rv i ω, (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω)) = (u, (w_rest, zT)) ↔
            (ω.1, S.Z_sub Tset ω) = (Function.update w i u, zT) := by
          simp only [Prod.mk.injEq, W_rv, W_sub]
          constructor
          · rintro ⟨hu, hrest, hz⟩
            refine ⟨?_, hz⟩
            funext j
            by_cases hji : j = i
            · subst hji; simp [hu]
            · simp only [Function.update, hji, ↓reduceDIte]
              exact congrFun hrest ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
          · rintro ⟨hw, hz⟩
            refine ⟨by rw [hw]; simp, ?_, hz⟩
            funext ⟨j, hj⟩
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            dsimp only [W_sub]; rw [hw]; simp [Function.update, hji, w_rest]
        by_cases h : (S.W_rv i ω, (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω)) = (u, (w_rest, zT))
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [hxz (w i), hxz v]
      exact S.dist_pmf_W_ZT_indep Tset _ _ zT
  -- Step 2: By induction on S_diff ⊆ univ \ Tset, P(W = w, Y = y, Z_T = z_T) depends only on (w|_{Tset}, y, z_T)
  have hinv : ∀ (w₁ w₂ : User U V → Fin S.L → S.Fq) (y : α) (zT : ∀ j : Tset, S.ZType j.1),
      (∀ j ∈ Tset, w₁ j = w₂ j) →
      (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (w₁, y, zT) =
      (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (w₂, y, zT) := by
    suffices hind : ∀ (D : Finset (User U V)), D ⊆ Finset.univ \ Tset →
        ∀ (w₁ w₂ : User U V → Fin S.L → S.Fq) (y : α) (zT : ∀ j : Tset, S.ZType j.1),
        (∀ j, j ∉ D → w₁ j = w₂ j) →
        (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (w₁, y, zT) =
        (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (w₂, y, zT) by
      intro w₁ w₂ y zT hagree
      refine hind (Finset.univ \ Tset) (Finset.Subset.refl _) w₁ w₂ y zT fun j hj => ?_
      have hjT : j ∈ Tset := by
        by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
      exact hagree j hjT
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ w₁ w₂ y zT hagree
      have hw : w₁ = w₂ := funext fun j => hagree j (Finset.notMem_empty j)
      rw [hw]
    | insert a D ha ih =>
      intro hsub w₁ w₂ y zT hagree
      have ha_notT : a ∉ Tset := (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self a D))).2
      have hsubD : D ⊆ Finset.univ \ Tset := Finset.Subset.trans (Finset.subset_insert a D) hsub
      rw [hstep a ha_notT w₁ (w₂ a) y zT]
      refine ih hsubD (Function.update w₁ a (w₂ a)) w₂ y zT fun j hj => ?_
      by_cases hja : j = a
      · subst hja; simp
      · simp only [Function.update, hja, ↓reduceDIte]
        exact hagree j (fun hmem => (Finset.mem_insert.mp hmem).elim hja hj)
  -- Step 3: Verify P = condIndepDist P for P = (W_{M \ Tset}, Y, K_{Tset})
  rw [rvIc_eq_condMutualInfo, condMutualInfo_eq_zero_iff]
  let P := S.dist.map (fun ω => (S.W_sub (Finset.univ \ Tset) ω, Y ω, S.K_T Tset ω))
  change P = condIndepDist P
  have hPeq : ∀ x, P.pmf x = (condIndepDist P).pmf x := by
    rintro ⟨w_nc, y, ⟨w_T, zT⟩⟩
    let combine : (∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) →
        (User U V → Fin S.L → S.Fq) := fun wnc j =>
      if hj : j ∈ Tset then w_T ⟨j, hj⟩
      else wnc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hP_val : ∀ wnc, P.pmf (wnc, y, (w_T, zT)) =
        (S.dist.map (fun ω => (ω.1, Y ω, S.Z_sub Tset ω))).pmf (combine wnc, y, zT) := by
      intro wnc
      simp only [P, ProbDist.map]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (S.W_sub (Finset.univ \ Tset) ω, Y ω, S.K_T Tset ω) = (wnc, y, (w_T, zT)) ↔
          (ω.1, Y ω, S.Z_sub Tset ω) = (combine wnc, y, zT) := by
        simp only [Prod.mk.injEq, W_sub, K_T, Z_sub]
        constructor
        · rintro ⟨hnc, hy, hwT, hzT⟩
          refine ⟨?_, hy, hzT⟩
          funext j
          dsimp only [combine]
          split_ifs with hj
          · exact congrFun hwT ⟨j, hj⟩
          · exact congrFun hnc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
        · rintro ⟨hw, hy, hzT⟩
          refine ⟨?_, hy, ?_, hzT⟩
          · funext ⟨j, hj⟩
            have hjnot : j ∉ Tset := (Finset.mem_sdiff.mp hj).2
            dsimp only [W_sub]; rw [hw]; simp [combine, hjnot]
          · funext ⟨j, hj⟩
            dsimp only [K_T]; rw [hw]; simp [combine, hj]
      by_cases h : (S.W_sub (Finset.univ \ Tset) ω, Y ω, S.K_T Tset ω) = (wnc, y, (w_T, zT))
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    have hconst : ∀ wnc, P.pmf (wnc, y, (w_T, zT)) = P.pmf (w_nc, y, (w_T, zT)) := by
      intro wnc
      rw [hP_val wnc, hP_val w_nc]
      refine hinv (combine wnc) (combine w_nc) y zT fun j hj => ?_
      simp [combine, hj]
    let Nnc : ℝ := (Fintype.card (∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) : ℝ)
    have hNnc_pos : 0 < Nnc := Nat.cast_pos.mpr Fintype.card_pos
    have hPyz : (P.map fun t => (t.2.1, t.2.2)).pmf (y, (w_T, zT)) =
        Nnc * P.pmf (w_nc, y, (w_T, zT)) := by
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type]
      trans ∑ wnc, P.pmf (wnc, y, (w_T, zT))
      · refine Finset.sum_congr rfl fun wnc _ => ?_
        rw [Finset.sum_eq_single (y, (w_T, zT))]
        · simp
        · intro ykt _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · calc
          ∑ wnc, P.pmf (wnc, y, (w_T, zT))
            = ∑ _wnc, P.pmf (w_nc, y, (w_T, zT)) := Finset.sum_congr rfl fun wnc _ => hconst wnc
          _ = Nnc * P.pmf (w_nc, y, (w_T, zT)) := by simp [Nnc, Finset.sum_const, nsmul_eq_mul]
    have hPxz_const : ∀ wnc, (P.map fun t => (t.1, t.2.2)).pmf (wnc, (w_T, zT)) =
        (P.map fun t => (t.1, t.2.2)).pmf (w_nc, (w_T, zT)) := by
      intro wnc
      have h1 : ∀ u, (P.map fun t => (t.1, t.2.2)).pmf (u, (w_T, zT)) =
          (S.dist.map (fun ω => (ω.1, S.Z_sub Tset ω))).pmf (combine u, zT) := by
        intro u
        have hcomp : P.map (fun t => (t.1, t.2.2)) =
            S.dist.map (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) :=
          map_comp_eq S.dist (fun ω => (S.W_sub (Finset.univ \ Tset) ω, Y ω, S.K_T Tset ω))
            (fun t => (t.1, t.2.2))
        rw [hcomp]
        simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hiff : (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω) = (u, (w_T, zT)) ↔
            (ω.1, S.Z_sub Tset ω) = (combine u, zT) := by
          simp only [Prod.mk.injEq, W_sub, K_T, Z_sub]
          constructor
          · rintro ⟨hnc, hwT, hzT⟩
            refine ⟨?_, hzT⟩
            funext j; dsimp only [combine]; split_ifs with hj
            · exact congrFun hwT ⟨j, hj⟩
            · exact congrFun hnc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
          · rintro ⟨hw, hzT⟩
            refine ⟨?_, ?_, hzT⟩
            · funext ⟨j, hj⟩; dsimp only [W_sub]; rw [hw]; simp [combine, (Finset.mem_sdiff.mp hj).2]
            · funext ⟨j, hj⟩; dsimp only [K_T]; rw [hw]; simp [combine, hj]
        by_cases h : (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω) = (u, (w_T, zT))
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [h1 wnc, h1 w_nc]
      exact S.dist_pmf_W_ZT_indep Tset (combine wnc) (combine w_nc) zT
    have hPz : (P.map fun t => t.2.2).pmf (w_T, zT) =
        Nnc * (P.map fun t => (t.1, t.2.2)).pmf (w_nc, (w_T, zT)) := by
      have hPz_eq : P.map (fun t => t.2.2) = (P.map fun t => (t.1, t.2.2)).map Prod.snd :=
        (map_comp_eq P (fun t => (t.1, t.2.2)) Prod.snd).symm
      rw [hPz_eq]
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type]
      trans ∑ wnc, (P.map fun t => (t.1, t.2.2)).pmf (wnc, (w_T, zT))
      · refine Finset.sum_congr rfl fun wnc _ => ?_
        rw [Finset.sum_eq_single (w_T, zT)]
        · simp [ProbDist.map]
        · intro kt _ hkt; simp [hkt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · calc
          ∑ wnc, (P.map fun t => (t.1, t.2.2)).pmf (wnc, (w_T, zT))
            = ∑ _wnc, (P.map fun t => (t.1, t.2.2)).pmf (w_nc, (w_T, zT)) :=
              Finset.sum_congr rfl fun wnc _ => hPxz_const wnc
          _ = Nnc * (P.map fun t => (t.1, t.2.2)).pmf (w_nc, (w_T, zT)) := by
              simp [Nnc, Finset.sum_const, nsmul_eq_mul]
    simp only [condIndepDist]
    split_ifs with h0
    · have hPxz0 : (P.map fun t => (t.1, t.2.2)).pmf (w_nc, (w_T, zT)) = 0 := by
        rw [hPz] at h0; exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hNnc_pos)
      have hle : P.pmf (w_nc, y, (w_T, zT)) ≤ (P.map fun t => (t.1, t.2.2)).pmf (w_nc, (w_T, zT)) := by
        simp only [ProbDist.map]
        have := Finset.single_le_sum (f := fun t => if (t.1, t.2.2) = (w_nc, (w_T, zT)) then P.pmf t else 0)
          (fun t _ => by split_ifs; exact P.nonneg t; exact le_rfl)
          (Finset.mem_univ (w_nc, y, (w_T, zT)))
        simpa using this
      linarith [P.nonneg (w_nc, y, (w_T, zT))]
    · rw [hPyz, hPz]
      have hPxz_ne : (P.map fun t => (t.1, t.2.2)).pmf (w_nc, (w_T, zT)) ≠ 0 := by
        intro h; rw [hPz, h, mul_zero] at h0; exact h0 rfl
      field_simp [ne_of_gt hNnc_pos, hPxz_ne]
  cases hP : P with
  | mk pmf1 nn1 sum1 =>
    congr
    funext x
    have hx := hPeq x
    rw [hP] at hx
    exact hx

/-- **Lemma 1, Part 2a (Delayed-packet Round-1 server privacy, Eq. 7)**:
    For any Round-1 arrival tuple `(A_1, ..., A_U)` (`|A_u| ≥ V₀`) and ANY `|Tset| ≤ T`,
    `I(W_{M \ Tset}; Y_vec | K_{Tset}) = 0`. -/
theorem lem_round1_server_privacy (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (A_u : Fin U → Finset (Fin V)) (hAu : ∀ u, V₀ ≤ (A_u u).card)
    (Tset : Finset (User U V)) (hT : Tset.card ≤ T) :
    rvIc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω u => S.Y1_rv u (A_u u) ω) (S.K_T Tset) = 0 := by
  have ⟨hU0, hUU0, hV0, hVV0, _⟩ := hadm
  refine S.rvIc_zero_of_coord_indep Tset (fun ω u => S.Y1_rv u (A_u u) ω) fun i hi => ?_
  -- Pick B' ⊆ Finset.univ.erase i.1 of size U₀ (possible since U₀ < U)
  have herase : U₀ ≤ (Finset.univ.erase i.1 : Finset (Fin U)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i.1), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq herase
  have hi_not_B' : i.1 ∉ B' := fun h => (Finset.mem_erase.mp (hB'sub h)).1 rfl
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := A_u
      hA := hAu
      B := B'
      hB := by omega
      C_u := A_u
      hC_sub := fun _ _ => Finset.Subset.refl _
      hC_card := fun u _ => hAu u
      D := B'
      hD_sub := Finset.Subset.refl _
      hD_card := by omega }
  have hi_not_A : i ∉ P.A_set := fun h => hi_not_B' (Finset.mem_filter.mp h).2.1
  -- Server privacy for (P, Tset): I(W_M; (Y1_all P, Y2_B P) | S_A, K_T) = 0
  have hpriv := hval.srv_priv P Tset hT
  have hdp := rvIc_zero_of_comp_right S.dist S.W_all
    (fun ω => (S.Y1_all P ω, S.Y2_B P ω)) Prod.fst
    (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) hpriv
  -- Since i ∉ P.A_set, S_A and W_{Tset} are deterministic functions of W_{M \ {i}}!
  -- By chain rule on W_M = (W_{M \ {i}}, W_i), I(W_i; Y_vec | W_{M \ {i}}, S_A, K_T) = 0,
  -- and dropping deterministic (S_A, W_{Tset}) gives I(W_i; Y_vec | W_{M \ {i}}, Z_T) = 0!
  let eW : (User U V → Fin S.L → S.Fq) ≃
      (∀ _ : (Finset.univ.erase i : Finset (User U V)), Fin S.L → S.Fq) × (Fin S.L → S.Fq) :=
    { toFun := fun w => (fun j => w j.1, w i)
      invFun := fun p j => if h : j = i then p.2 else p.1 ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩
      left_inv := fun w => by funext j; dsimp only; split_ifs with h; exact congrArg w h.symm; rfl
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext (funext fun ⟨j, hj⟩ => ?_) (by simp)
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji] }
  have hdpW := rvIc_zero_of_comp_left S.dist S.W_all eW
    (fun ω u => S.Y1_rv u (A_u u) ω) (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) hdp
  change rvIc S.dist (fun ω => (S.W_sub (Finset.univ.erase i) ω, S.W_rv i ω))
    (fun ω u => S.Y1_rv u (A_u u) ω) (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) = 0 at hdpW
  rw [rvIc_symm, rvIc_chain_rule] at hdpW
  have hnn1 := rvIc_nonneg S.dist (fun ω u => S.Y1_rv u (A_u u) ω)
    (S.W_sub (Finset.univ.erase i)) (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω))
  have hnn2 := rvIc_nonneg S.dist (fun ω u => S.Y1_rv u (A_u u) ω) (S.W_rv i)
    (fun ω => (S.W_sub (Finset.univ.erase i) ω, (S.sumSet P.A_set ω, S.K_T Tset ω)))
  have hmi0 : rvIc S.dist (S.W_rv i) (fun ω u => S.Y1_rv u (A_u u) ω)
      (fun ω => (S.W_sub (Finset.univ.erase i) ω, (S.sumSet P.A_set ω, S.K_T Tset ω))) = 0 := by
    rw [rvIc_symm]; linarith
  -- Now note (W_{M \ {i}}, (S_A, K_T)) is equivalent to (W_{M \ {i}}, Z_T) since i ∉ P.A_set and i ∉ Tset!
  let φ_det : ((∀ _ : (Finset.univ.erase i : Finset (User U V)), Fin S.L → S.Fq) × (∀ j : Tset, S.ZType j.1)) →
      ((∀ _ : (Finset.univ.erase i : Finset (User U V)), Fin S.L → S.Fq) ×
        ((Fin S.L → S.Fq) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ j : Tset, S.ZType j.1)))) :=
    fun t => (t.1,
      (fun l => ∑ j : P.A_set, t.1 ⟨j.1, Finset.mem_erase.mpr ⟨fun h => hi_not_A (h ▸ j.2), Finset.mem_univ _⟩⟩ l,
       (fun j => t.1 ⟨j.1, Finset.mem_erase.mpr ⟨fun h => hi (h ▸ j.2), Finset.mem_univ _⟩⟩, t.2)))
  let ψ_proj : ((∀ _ : (Finset.univ.erase i : Finset (User U V)), Fin S.L → S.Fq) ×
        ((Fin S.L → S.Fq) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ j : Tset, S.ZType j.1)))) →
      ((∀ _ : (Finset.univ.erase i : Finset (User U V)), Fin S.L → S.Fq) × (∀ j : Tset, S.ZType j.1)) :=
    fun t => (t.1, t.2.2.2)
  have hφ_eq : ∀ ω, (S.W_sub (Finset.univ.erase i) ω, (S.sumSet P.A_set ω, S.K_T Tset ω)) =
      φ_det (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω) := by
    intro ω
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
    funext l; simp only [φ_det, sumSet, W_sub]
    exact (Finset.sum_coe_sort P.A_set (fun j => ω.1 j l)).symm
  have hH1 : rvHc S.dist (S.W_rv i) (fun ω => (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω)) =
      rvHc S.dist (S.W_rv i) (fun ω => (S.W_sub (Finset.univ.erase i) ω, (S.sumSet P.A_set ω, S.K_T Tset ω))) := by
    apply le_antisymm
    · rw [show (fun ω => (S.W_sub (Finset.univ.erase i) ω, (S.sumSet P.A_set ω, S.K_T Tset ω))) =
          fun ω => φ_det (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω) from funext hφ_eq]
      exact rvHc_cond_comp_le S.dist _ _ φ_det
    · exact rvHc_cond_comp_le S.dist _ _ ψ_proj
  have hH2 : rvHc S.dist (S.W_rv i)
      (fun ω => ((fun u => S.Y1_rv u (A_u u) ω), (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω))) =
      rvHc S.dist (S.W_rv i)
      (fun ω => ((fun u => S.Y1_rv u (A_u u) ω), (S.W_sub (Finset.univ.erase i) ω, (S.sumSet P.A_set ω, S.K_T Tset ω)))) := by
    apply le_antisymm
    · have hcongr : (fun ω => ((fun u => S.Y1_rv u (A_u u) ω), (S.W_sub (Finset.univ.erase i) ω, (S.sumSet P.A_set ω, S.K_T Tset ω)))) =
          fun ω => (Prod.map id φ_det) ((fun u => S.Y1_rv u (A_u u) ω), (S.W_sub (Finset.univ.erase i) ω, S.Z_sub Tset ω)) := by
        funext ω; simp [Prod.map, hφ_eq ω]
      rw [hcongr]
      exact rvHc_cond_comp_le S.dist _ _ (Prod.map id φ_det)
    · exact rvHc_cond_comp_le S.dist _ _ (Prod.map id ψ_proj)
  rw [rvIc_eq_sub] at hmi0 ⊢
  linarith

/-- Helper: entropy of the vector of per-cluster local sums `(S_{A_u})_{u ∈ [U]}` given
    `(W_{Tset}, Z_Σ)` equals `U * L * log₂ q` whenever every `A_u \ Tset` is nonempty. -/
lemma rvHc_disjoint_cluster_sums (A_u : Fin U → Finset (Fin V))
    (Tset : Finset (User U V))
    (hne : ∀ u : Fin U, ((A_u u).image (fun v => (u, v)) \ Tset).Nonempty) :
    rvHc S.dist (fun ω (u : Fin U) => S.sumSet ((A_u u).image (fun v => (u, v))) ω)
      (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) =
    (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  let S_vec : S.Ω → (Fin U → Fin S.L → S.Fq) :=
    fun ω u => S.sumSet ((A_u u).image (fun v => (u, v))) ω
  choose i_u hi_u using hne
  have hi_fst : ∀ u, (i_u u).1 = u := fun u => by
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp (hi_u u)).1 with ⟨v, _, hv⟩
    exact (Prod.mk.inj hv.symm).1
  have hi_inj : Function.Injective i_u := fun u₁ u₂ h => by
    rw [← hi_fst u₁, ← hi_fst u₂, h]
  obtain ⟨Iset, hIset_eq⟩ : ∃ I : Finset (User U V), I = Finset.univ.image i_u := ⟨_, rfl⟩
  have hIcard : Iset.card = U := by
    rw [hIset_eq, Finset.card_image_of_injective _ hi_inj, Finset.card_univ, Fintype.card_fin]
  have hIdisj : Disjoint Iset Tset := by
    rw [hIset_eq, Finset.disjoint_left]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact (Finset.mem_sdiff.mp (hi_u u)).2
  obtain ⟨Rest, hRest_eq⟩ : ∃ R : Finset (User U V), R = Finset.univ \ Iset := ⟨_, rfl⟩
  have hTsubR : Tset ⊆ Rest := fun x hx => by
    rw [hRest_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hIdisj hx⟩
  have hlb : (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist S_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) := by
    let proj : ((∀ _ : Rest, Fin S.L → S.Fq) × S.ZSigmaType) →
        ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) :=
      fun t => (fun j => t.1 ⟨j.1, hTsubR j.2⟩, t.2)
    have h1 : rvHc S.dist S_vec (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω)) ≤
        rvHc S.dist S_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) :=
      rvHc_cond_comp_le S.dist S_vec (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω)) proj
    have hker : ∀ (u : Fin U) (k : User U V),
        k ∈ ((A_u u).image (fun v => (u, v))).erase (i_u u) → k ∈ Rest := fun u k hk => by
      rw [hRest_eq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hkI => by
        rw [hIset_eq] at hkI
        rcases Finset.mem_image.mp hkI with ⟨u', _, hu'⟩
        have hku : k.1 = u := by
          rcases Finset.mem_image.mp (Finset.mem_erase.mp hk).2 with ⟨v, _, hv⟩
          exact (Prod.mk.inj hv.symm).1
        have hu_eq : u' = u := by rw [← hi_fst u', hu', hku]
        subst hu_eq
        exact (Finset.mem_erase.mp hk).1 hu'.symm⟩
    let φ : (Fin U → Fin S.L → S.Fq) ×
        ((∀ _ : Rest, Fin S.L → S.Fq) × S.ZSigmaType) →
        (∀ _ : Iset, Fin S.L → S.Fq) := fun t j l =>
      t.1 j.1.1 l - ∑ k ∈ ((A_u j.1.1).image (fun v => (j.1.1, v))).erase j.1,
        if hk : k ∈ Rest then t.2.1 ⟨k, hk⟩ l else 0
    have hdet : rvHc S.dist (S.W_sub Iset)
        (fun ω => (S_vec ω, (S.W_sub Rest ω, S.ZSigma_rv ω))) = 0 := by
      refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
      funext ⟨j, hj⟩ l
      rw [hIset_eq] at hj
      rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
      simp only [φ, W_sub, S_vec, sumSet]
      rw [hi_fst u]
      have hsum : (∑ k ∈ ((A_u u).image (fun v => (u, v))).erase (i_u u),
          if hk : k ∈ Rest then ω.1 k l else 0) =
          ∑ k ∈ ((A_u u).image (fun v => (u, v))).erase (i_u u), ω.1 k l :=
        Finset.sum_congr rfl fun k hk => dite_eq_left (hker u k hk)
      rw [hsum, ← Finset.add_sum_erase ((A_u u).image (fun v => (u, v))) (fun k => ω.1 k l)
        (Finset.mem_sdiff.mp (hi_u u)).1]
      ring
    have hcr1 := rvHc_chain_rule S.dist S_vec (S.W_sub Iset) (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω))
    have hcr2 := rvHc_chain_rule S.dist (S.W_sub Iset) S_vec (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (S_vec ω, S.W_sub Iset ω)) (Equiv.prodComm _ _)
      (fun ω => (S.W_sub Rest ω, S.ZSigma_rv ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist S_vec (fun ω => (S.W_sub Iset ω, (S.W_sub Rest ω, S.ZSigma_rv ω)))
    have hWI := S.rvHc_W_sub_given_W_ZSigma Iset Rest
    have hsdiff : Iset \ Rest = Iset := by ext x; simp [hRest_eq]
    rw [hsdiff, hIcard] at hWI
    linarith
  have hub : rvHc S.dist S_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
      (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    have h1 := rvHc_le_log2_card S.dist S_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hcard : log2 (Fintype.card (Fin U → Fin S.L → S.Fq) : ℝ) =
        (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]
      congr 1; exact S.log2_card_vec
    linarith
  exact le_antisymm hub hlb

/-- **Lemma 1, Part 2b (UL entropy lower bounds, Eq. 8)**:
    If `A_u \ Tset ≠ ∅` for every `u : Fin U`, then
    `H(Y_vec | K_{Tset}) ≥ H(Y_vec | Z_Σ, W_{Tset}) ≥ U * L * log₂ q` and
    `H(Z_Σ | Z_{Tset}) ≥ U * L * log₂ q`. -/
theorem lem_round1_UL_bounds (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (A_u : Fin U → Finset (Fin V)) (hAu : ∀ u, V₀ ≤ (A_u u).card)
    (Tset : Finset (User U V)) (hT : Tset.card ≤ T)
    (hne : ∀ u : Fin U, ((A_u u).image (fun v => (u, v)) \ Tset).Nonempty) :
    let Y_vec : S.Ω → (Fin U → S.Y1Type) := fun ω u => S.Y1_rv u (A_u u) ω
    (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist Y_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ∧
    rvHc S.dist Y_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
      rvHc S.dist Y_vec (S.K_T Tset) ∧
    (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) := by
  intro Y_vec
  -- Step 1: H(Y_vec | W_T, Z_Σ) ≥ H((S_{A_u})_{u ∈ [U]} | W_T, Z_Σ) = U * L * log₂ q
  let S_vec : S.Ω → (Fin U → Fin S.L → S.Fq) := fun ω u => S.sumSet ((A_u u).image (fun v => (u, v))) ω
  have hS_det : rvHc S.dist S_vec (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
    have hsub : rvHc S.dist (restrictRV (fun u ω => S_vec ω u) Finset.univ)
        (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) ≤
        ∑ u : Fin U, rvHc S.dist (fun ω => S_vec ω u)
          (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) :=
      rvHc_restrict_subadd S.dist (fun u ω => S_vec ω u) Finset.univ _
    have heq : rvHc S.dist S_vec (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) =
        rvHc S.dist (restrictRV (fun u ω => S_vec ω u) Finset.univ)
          (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) := by
      let e : (Fin U → Fin S.L → S.Fq) ≃ (∀ _ : (Finset.univ : Finset (Fin U)), Fin S.L → S.Fq) :=
        { toFun := fun f u => f u.1
          invFun := fun g u => g ⟨u, Finset.mem_univ u⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (rvHc_equiv_left S.dist S_vec e _).symm
    have hzero : ∀ u : Fin U, rvHc S.dist (fun ω => S_vec ω u)
        (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
      intro u
      have hinj := S.lem_round1_local_sum_inj hadm hval u (A_u u) (hAu u)
      have hle := rvHc_cond_comp_le S.dist (fun ω => S_vec ω u)
        (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
        (fun t => (t.2.2, t.1 u))
      linarith [rvHc_nonneg S.dist (fun ω => S_vec ω u)
        (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
    have hsum0 : ∑ u : Fin U, rvHc S.dist (fun ω => S_vec ω u)
        (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 :=
      Finset.sum_eq_zero fun u _ => hzero u
    linarith [rvHc_nonneg S.dist S_vec (fun ω => (Y_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
  have hS_ent : rvHc S.dist S_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) =
      (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
    S.rvHc_disjoint_cluster_sums A_u Tset hne
  have hY_ge_UL : (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist Y_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) := by
    have hcr1 := rvHc_chain_rule S.dist Y_vec S_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hcr2 := rvHc_chain_rule S.dist S_vec Y_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (Y_vec ω, S_vec ω)) (Equiv.prodComm _ _)
      (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist Y_vec (fun ω => (S_vec ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
    linarith
  have hY_cond : rvHc S.dist Y_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
      rvHc S.dist Y_vec (S.K_T Tset) := by
    let projKT : ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
      fun t => (t.1, fun i => S.keyAssign i.1 t.2)
    exact rvHc_cond_comp_le S.dist Y_vec (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) projKT
  -- Step 2: H(Z_Σ | Z_T) = H(Z_Σ | W_M, Z_T) ≥ H(Y_vec | W_M, Z_T) = H(Y_vec | K_T) ≥ UL
  have hZ_ge_UL : (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) := by
    have hpriv := S.lem_round1_server_privacy hadm hval A_u hAu Tset hT
    rw [rvIc_symm] at hpriv
    have hY_eq := rvHc_eq_of_rvIc_zero S.dist Y_vec (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset) hpriv
    -- Y_vec is deterministic given (Z_Σ, W_{M \ Tset}, K_T), so H(Y_vec | W_{M \ Tset}, K_T) ≤ H(Z_Σ | W_{M \ Tset}, K_T)
    have hY_le_Z : rvHc S.dist Y_vec (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) ≤
        rvHc S.dist S.ZSigma_rv (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) := by
      let φY : S.ZSigmaType ×
          ((∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          (Fin U → S.Y1Type) := fun t u =>
        S.g1 u (A_u u) (fun v =>
          let w_uv : Fin S.L → S.Fq :=
            if h : (u, v.1) ∈ Tset then t.2.2.1 ⟨(u, v.1), h⟩
            else t.2.1 ⟨(u, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
          S.f1 (u, v.1) w_uv (S.keyAssign (u, v.1) t.1))
      have hdetY : rvHc S.dist Y_vec
          (fun ω => (S.ZSigma_rv ω, (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω))) = 0 := by
        refine rvHc_eq_zero_of_det S.dist _ _ φY fun ω => ?_
        funext u; dsimp only [φY, Y_vec, Y1_rv, X1_rv, Z_rv, W_sub, K_T, ZSigma_rv]
        congr 1; funext v; split_ifs <;> rfl
      have hcr1 := rvHc_chain_rule S.dist S.ZSigma_rv Y_vec
        (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω))
      have hcr2 := rvHc_chain_rule S.dist Y_vec S.ZSigma_rv
        (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (S.ZSigma_rv ω, Y_vec ω)) (Equiv.prodComm _ _)
        (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist S.ZSigma_rv
        (fun ω => (Y_vec ω, (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)))
      linarith
    have hZ_cond : rvHc S.dist S.ZSigma_rv
        (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) ≤
        rvHc S.dist S.ZSigma_rv (S.Z_sub Tset) := by
      let projZ : ((∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          (∀ i : Tset, S.ZType i.1) := fun t => t.2.2
      exact rvHc_cond_comp_le S.dist S.ZSigma_rv
        (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) projZ
    linarith
  exact ⟨hY_ge_UL, hY_cond, hZ_ge_UL⟩

/-- **Lemma 1, Part 3 (Round-1 residual uncertainty, Eq. 9)**:
    For full Round-1 transcripts `X` (`A_u = M_u`), any `|Tset| = T` leaving `M_u \ Tset ≠ ∅`
    for all `u`, and any `B` (`|B| ≥ U₀`),
    `H(S_B | X, K_{Tset}) ≥ posPart (1 - (UV - T)(R_{X_1} - 1)) * L * log₂ q`. -/
theorem lem_round1_residual_uncertainty (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (Tset : Finset (User U V)) (hTcard : Tset.card = T)
    (hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty)
    (B : Finset (Fin U)) (hB : U₀ ≤ B.card) :
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let S_B := S.sumSet (Finset.univ.filter fun i : User U V => i.1 ∈ B)
    posPart (1 - ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1)) *
      ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist S_B (fun ω => (X ω, S.K_T Tset ω)) := by
  have ⟨hU0, hUU0, hV0, hVV0, _⟩ := hadm
  intro X S_B
  let Y : S.Ω → (Fin U → S.Y1Type) := fun ω u => S.Y1_rv u Finset.univ ω
  -- 1. By Part 2, I(S_B; Y | K_T) = 0
  have hpriv := S.lem_round1_server_privacy hadm hval (fun _ => Finset.univ) (fun _ => by simp; omega)
    Tset (by omega)
  have hSB_ind : rvIc S.dist S_B Y (S.K_T Tset) = 0 := by
    let φS : (∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) → (Fin S.L → S.Fq) :=
      fun wnc l => ∑ i : ((Finset.univ.filter fun i : User U V => i.1 ∈ B) \ Tset : Finset (User U V)),
        wnc ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp i.2).2⟩⟩ l
    -- S_B modulo W_{Tset} is a function of W_{M \ Tset}, so I(S_B; Y | K_T) = 0
    have h1 := rvIc_zero_of_comp_left S.dist (S.W_sub (Finset.univ \ Tset)) φS Y (S.K_T Tset) hpriv
    -- Adding W_{B ∩ Tset} (deterministic given K_T) gives S_B!
    have hSB_det : ∀ ω, S_B ω = (fun l => φS (S.W_sub (Finset.univ \ Tset) ω) l +
        ∑ i : ((Finset.univ.filter fun i : User U V => i.1 ∈ B) ∩ Tset : Finset (User U V)),
          (S.K_T Tset ω).1 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l) := by
      intro ω; funext l
      simp only [S_B, sumSet, φS, W_sub, K_T]
      have hdisj : Disjoint ((Finset.univ.filter fun i : User U V => i.1 ∈ B) \ Tset)
          ((Finset.univ.filter fun i : User U V => i.1 ∈ B) ∩ Tset) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [Finset.sum_coe_sort ((Finset.univ.filter fun i : User U V => i.1 ∈ B) \ Tset) (fun i => ω.1 i l),
        Finset.sum_coe_sort ((Finset.univ.filter fun i : User U V => i.1 ∈ B) ∩ Tset) (fun i => ω.1 i l),
        ← Finset.sum_union hdisj, Finset.sdiff_union_inter]
    rw [rvIc_eq_sub] at h1 ⊢
    -- Both H(S_B | K_T) = H(φS(W_{M\T}) | K_T) and H(S_B | Y, K_T) = H(φS(W_{M\T}) | Y, K_T)
    have hH_eq : ∀ {β : Type} [Fintype β] (G : S.Ω → β),
        rvHc S.dist S_B (fun ω => (G ω, S.K_T Tset ω)) =
        rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (fun ω => (G ω, S.K_T Tset ω)) := by
      intro β _ G
      let addT : (Fin S.L → S.Fq) × (β × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          (Fin S.L → S.Fq) := fun t l =>
        t.1 l + ∑ i : ((Finset.univ.filter fun i : User U V => i.1 ∈ B) ∩ Tset : Finset (User U V)),
          t.2.2.1 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l
      let subT : (Fin S.L → S.Fq) × (β × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          (Fin S.L → S.Fq) := fun t l =>
        t.1 l - ∑ i : ((Finset.univ.filter fun i : User U V => i.1 ∈ B) ∩ Tset : Finset (User U V)),
          t.2.2.1 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩ l
      have hd1 : rvHc S.dist S_B
          (fun ω => (φS (S.W_sub (Finset.univ \ Tset) ω), (G ω, S.K_T Tset ω))) = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ addT (fun ω => hSB_det ω)
      have hd2 : rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
          (fun ω => (S_B ω, (G ω, S.K_T Tset ω))) = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ subT (fun ω => by funext l; rw [hSB_det ω]; simp [subT])
      have hcr1 := rvHc_chain_rule S.dist S_B (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
        (fun ω => (G ω, S.K_T Tset ω))
      have hcr2 := rvHc_chain_rule S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) S_B
        (fun ω => (G ω, S.K_T Tset ω))
      have hsw := rvHc_equiv_left S.dist
        (fun ω => (S_B ω, φS (S.W_sub (Finset.univ \ Tset) ω))) (Equiv.prodComm _ _)
        (fun ω => (G ω, S.K_T Tset ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      linarith
    have hA := hH_eq (β := Unit) (fun _ => ())
    have hA1 := rvHc_cond_equiv S.dist S_B (S.K_T Tset) (Equiv.punitProd _).symm
    have hA2 := rvHc_cond_equiv S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω))
      (S.K_T Tset) (Equiv.punitProd _).symm
    change rvHc S.dist S_B (fun ω => ((), S.K_T Tset ω)) = rvHc S.dist S_B (S.K_T Tset) at hA1
    change rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (fun ω => ((), S.K_T Tset ω)) =
      rvHc S.dist (fun ω => φS (S.W_sub (Finset.univ \ Tset) ω)) (S.K_T Tset) at hA2
    have hB_eq := hH_eq Y
    linarith
  -- 2. I(S_B; X | K_T) = I(S_B; X | Y, K_T) ≤ I(Z_Σ; X | W_T, Z_T) ≤ (UV - T)(R_{X_1} - 1) * L * log₂ q
  have hY_det_X : rvHc S.dist Y (fun ω => (X ω, S.K_T Tset ω)) = 0 := by
    let φY : (User U V → S.X1Type) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
        (Fin U → S.Y1Type) := fun t u => S.g1 u Finset.univ (fun v => t.1 (u, v.1))
    exact rvHc_eq_zero_of_det S.dist _ _ φY (fun _ => rfl)
  have hSB_det_YZ : rvHc S.dist S_B (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω))) = 0 := by
    -- S_B = ∑_{u ∈ B} S_{M_u}, and each S_{M_u} is deterministic given (Z_Σ, Y u) by Part 1
    let S_u : Fin U → S.Ω → (Fin S.L → S.Fq) := fun u ω => S.sumSet (cluster u) ω
    have hdet_u : ∀ u : Fin U, rvHc S.dist (S_u u)
        (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω))) = 0 := by
      intro u
      have hinj := S.lem_round1_local_sum_inj hadm hval u Finset.univ (by simp; omega)
      change rvHc S.dist (S_u u) (fun ω => (S.ZSigma_rv ω, S.Y1_rv u Finset.univ ω)) = 0 at hinj
      have hle := rvHc_cond_comp_le S.dist (S_u u)
        (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω))) (fun t => (t.1, t.2.1 u))
      change rvHc S.dist (S_u u) (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω))) ≤
        rvHc S.dist (S_u u) (fun ω => (S.ZSigma_rv ω, S.Y1_rv u Finset.univ ω)) at hle
      linarith [rvHc_nonneg S.dist (S_u u) (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω)))]
    have hsub := rvHc_restrict_subadd S.dist S_u B (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω)))
    have hsum0 : ∑ u ∈ B, rvHc S.dist (S_u u) (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω))) = 0 :=
      Finset.sum_eq_zero fun u _ => hdet_u u
    have hSB_fn : ∀ ω, S_B ω = fun l => ∑ u : B, restrictRV S_u B ω u l := by
      intro ω; funext l
      simp only [S_B, sumSet, restrictRV, S_u, cluster]
      rw [Finset.sum_coe_sort B (fun u => ∑ i ∈ Finset.univ.image (fun v : Fin V => (u, v)), ω.1 i l)]
      have hbi : (Finset.univ.filter fun i : User U V => i.1 ∈ B) =
          B.biUnion (fun u => Finset.univ.image (fun v : Fin V => (u, v))) := by
        ext ⟨u, v⟩; simp
      rw [hbi, Finset.sum_biUnion]
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨v₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    have hle := rvHc_comp_le S.dist (restrictRV S_u B) (fun f l => ∑ u : B, f u l)
      (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω)))
    rw [← funext hSB_fn] at hle
    linarith [rvHc_nonneg S.dist S_B (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω)))]
  -- Bound I(S_B; X | K_T) ≤ I(Z_Σ; X | K_T)
  have hI_le : rvIc S.dist S_B X (S.K_T Tset) ≤ rvIc S.dist S.ZSigma_rv X (S.K_T Tset) := by
    have h1 : rvIc S.dist S_B (fun ω => (Y ω, X ω)) (S.K_T Tset) = rvIc S.dist S_B X (S.K_T Tset) := by
      rw [rvIc_eq_sub, rvIc_eq_sub]
      have hd := rvHc_zero_drop_cond S.dist S_B Y (fun ω => (X ω, S.K_T Tset ω)) hY_det_X
      have hassoc := rvHc_cond_equiv S.dist S_B (fun ω => ((Y ω, X ω), S.K_T Tset ω))
        (Equiv.prodAssoc _ _ _)
      change rvHc S.dist S_B (fun ω => (Y ω, (X ω, S.K_T Tset ω))) =
        rvHc S.dist S_B (fun ω => ((Y ω, X ω), S.K_T Tset ω)) at hassoc
      linarith
    rw [← h1, rvIc_chain_rule, hSB_ind, zero_add]
    have h2 : rvIc S.dist S_B X (fun ω => (Y ω, S.K_T Tset ω)) ≤
        rvIc S.dist S.ZSigma_rv X (fun ω => (Y ω, S.K_T Tset ω)) := by
      have h3 := rvIc_data_proc_left S.dist (fun ω => (S_B ω, S.ZSigma_rv ω)) Prod.fst X
        (fun ω => (Y ω, S.K_T Tset ω))
      have h4 : rvIc S.dist (fun ω => (S_B ω, S.ZSigma_rv ω)) X (fun ω => (Y ω, S.K_T Tset ω)) =
          rvIc S.dist S.ZSigma_rv X (fun ω => (Y ω, S.K_T Tset ω)) := by
        rw [rvIc_symm, rvIc_symm S.dist S.ZSigma_rv X _]
        have heq_sw : rvIc S.dist X (fun ω => (S_B ω, S.ZSigma_rv ω)) (fun ω => (Y ω, S.K_T Tset ω)) =
            rvIc S.dist X (fun ω => (S.ZSigma_rv ω, S_B ω)) (fun ω => (Y ω, S.K_T Tset ω)) := by
          apply le_antisymm
          · exact rvIc_data_proc_right S.dist X (fun ω => (S.ZSigma_rv ω, S_B ω)) Prod.swap _
          · exact rvIc_data_proc_right S.dist X (fun ω => (S_B ω, S.ZSigma_rv ω)) Prod.swap _
        rw [heq_sw, rvIc_chain_rule]
        have h0 : rvIc S.dist X S_B (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω))) = 0 := by
          rw [rvIc_eq_sub_right]
          have hle := rvHc_conditioning_reduces S.dist S_B X (fun ω => (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω)))
          have hnn := rvHc_nonneg S.dist S_B (fun ω => (X ω, (S.ZSigma_rv ω, (Y ω, S.K_T Tset ω))))
          linarith
        linarith
      linarith
    have h3 : rvIc S.dist S.ZSigma_rv X (fun ω => (Y ω, S.K_T Tset ω)) ≤
        rvIc S.dist S.ZSigma_rv X (S.K_T Tset) := by
      have hcr := rvIc_chain_rule S.dist S.ZSigma_rv Y X (S.K_T Tset)
      have hnn := rvIc_nonneg S.dist S.ZSigma_rv Y (S.K_T Tset)
      have hY_drop : rvIc S.dist S.ZSigma_rv (fun ω => (Y ω, X ω)) (S.K_T Tset) =
          rvIc S.dist S.ZSigma_rv X (S.K_T Tset) := by
        rw [rvIc_eq_sub, rvIc_eq_sub]
        have hd := rvHc_zero_drop_cond S.dist S.ZSigma_rv Y (fun ω => (X ω, S.K_T Tset ω)) hY_det_X
        have hassoc := rvHc_cond_equiv S.dist S.ZSigma_rv (fun ω => ((Y ω, X ω), S.K_T Tset ω))
          (Equiv.prodAssoc _ _ _)
        change rvHc S.dist S.ZSigma_rv (fun ω => (Y ω, (X ω, S.K_T Tset ω))) =
          rvHc S.dist S.ZSigma_rv (fun ω => ((Y ω, X ω), S.K_T Tset ω)) at hassoc
        linarith
      linarith
    linarith
  -- 3. Bound I(Z_Σ; X | K_T) = H(X | K_T) - H(X | Z_Σ, W_T) ≤ (UV - T)(R_{X_1} - 1) * L * log₂ q
  have hIX_ub : rvIc S.dist S.ZSigma_rv X (S.K_T Tset) ≤
      ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    rw [rvIc_eq_sub_right]
    -- H(X | K_T) ≤ (UV - T) * log₂ |X1Type|
    have hX_ub : rvHc S.dist X (S.K_T Tset) ≤
        ((U * V - T : ℕ) : ℝ) * (S.R_X1 * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
      have hdetT : rvHc S.dist (restrictRV (fun i ω => X ω i) Tset) (S.K_T Tset) = 0 := by
        let φT : ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) →
            (∀ _ : Tset, S.X1Type) := fun t i => S.f1 i.1 (t.1 i) (t.2 i)
        exact rvHc_eq_zero_of_det S.dist _ _ φT (fun _ => rfl)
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
            funext i; dsimp only [ψ, X, X1_rv, K_T, Z_rv, restrictRV]; split_ifs <;> rfl)
        have hcr1 := rvHc_chain_rule S.dist (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset)) X (S.K_T Tset)
        have hcr2 := rvHc_chain_rule S.dist X (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset)) (S.K_T Tset)
        have hsw := rvHc_equiv_left S.dist
          (fun ω => (X ω, restrictRV (fun i ω => X ω i) (Finset.univ \ Tset) ω))
          (Equiv.prodComm _ _) (S.K_T Tset)
        dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
        have hnn := rvHc_nonneg S.dist (restrictRV (fun i ω => X ω i) (Finset.univ \ Tset))
          (fun ω => (X ω, S.K_T Tset ω))
        linarith
      have hsub := rvHc_restrict_subadd S.dist (fun i ω => X ω i) (Finset.univ \ Tset) (S.K_T Tset)
      have hsum_le : ∑ i ∈ Finset.univ \ Tset, rvHc S.dist (fun ω => X ω i) (S.K_T Tset) ≤
          ((Finset.univ \ Tset).card : ℝ) * log2 (Fintype.card S.X1Type : ℝ) := by
        calc
          _ ≤ ∑ _i ∈ Finset.univ \ Tset, log2 (Fintype.card S.X1Type : ℝ) :=
              Finset.sum_le_sum fun i _ => rvHc_le_log2_card _ _ _
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ \ Tset : Finset (User U V)).card = U * V - T := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hTcard]
      have hRX : log2 (Fintype.card S.X1Type : ℝ) =
          S.R_X1 * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        unfold R_X1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
      rw [hcard, hRX] at hsum_le
      linarith
    -- H(X | Z_Σ, K_T) ≥ H(W_{M \ Tset} | Z_Σ, K_T) = (UV - T) * L * log₂ q by single-user injectivity
    have hX_lb : ((U * V - T : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist X (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω)) := by
      have hdetW : rvHc S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω))) = 0 := by
        have hsub := rvHc_restrict_subadd S.dist S.W_rv (Finset.univ \ Tset)
          (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω)))
        have hsum0 : ∑ i ∈ Finset.univ \ Tset, rvHc S.dist (S.W_rv i)
            (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω))) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hinj := S.lem_round1_single_user_inj_ZSigma hadm hval i
          have hle := rvHc_cond_comp_le S.dist (S.W_rv i)
            (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω))) (fun t => (t.2.1, t.1 i))
          linarith [rvHc_nonneg S.dist (S.W_rv i) (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω)))]
        have heq : rvHc S.dist (S.W_sub (Finset.univ \ Tset))
            (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω))) =
            rvHc S.dist (restrictRV S.W_rv (Finset.univ \ Tset))
            (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω))) := rfl
        linarith [rvHc_nonneg S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (X ω, (S.ZSigma_rv ω, S.K_T Tset ω)))]
      have hcr1 := rvHc_chain_rule S.dist X (S.W_sub (Finset.univ \ Tset))
        (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω))
      have hcr2 := rvHc_chain_rule S.dist (S.W_sub (Finset.univ \ Tset)) X
        (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (X ω, S.W_sub (Finset.univ \ Tset) ω))
        (Equiv.prodComm _ _) (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist X
        (fun ω => (S.W_sub (Finset.univ \ Tset) ω, (S.ZSigma_rv ω, S.K_T Tset ω)))
      have hW_ent : rvHc S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω)) =
          ((U * V - T : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        have h1 := S.rvHc_W_sub_given_W_ZSigma (Finset.univ \ Tset) Tset
        have hs1 : (Finset.univ \ Tset) \ Tset = Finset.univ \ Tset := by ext x; simp
        have hcard : (Finset.univ \ Tset : Finset (User U V)).card = U * V - T := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hTcard]
        rw [hs1, hcard] at h1
        have hle1 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
          (fun t => (t.2, (t.1, fun (i : Tset) => S.keyAssign i.1 t.2)))
        have hle2 := rvHc_cond_comp_le S.dist (S.W_sub (Finset.univ \ Tset))
          (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω)) (fun t => (t.2.1, t.1))
        change rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω)) at hle1
        change rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.ZSigma_rv ω, S.K_T Tset ω)) ≤
          rvHc S.dist (S.W_sub (Finset.univ \ Tset)) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) at hle2
        linarith
      linarith
    linarith [mul_sub ((U * V - T : ℕ) : ℝ) S.R_X1 1]
  -- 4. Combine with H(S_B | K_T) = L * log₂ q!
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀B⟩ := hBne
  obtain ⟨i₀, hi₀⟩ := hne u₀
  have hSB_ne : ((Finset.univ.filter fun i : User U V => i.1 ∈ B) \ Tset).Nonempty := by
    refine ⟨i₀, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (Finset.mem_sdiff.mp hi₀).2⟩⟩
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hi₀).1 with ⟨v, _, rfl⟩
    exact hu₀B
  have hSB_ent := S.rvHc_sumSet_given_K_T (Finset.univ.filter fun i : User U V => i.1 ∈ B) Tset hSB_ne
  rw [rvIc_eq_sub] at hI_le
  have hnn := rvHc_nonneg S.dist S_B (fun ω => (X ω, S.K_T Tset ω))
  unfold posPart
  rw [max_mul_of_nonneg _ _ (le_of_lt S.L_log2_pos), zero_mul]
  exact max_le hnn (by linarith)

end Scheme

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
