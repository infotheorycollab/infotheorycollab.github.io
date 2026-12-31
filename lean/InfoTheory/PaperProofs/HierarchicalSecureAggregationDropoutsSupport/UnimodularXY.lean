import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.ClusterMI
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Unimodular
import Mathlib.Tactic.NormNum.Prime

/-!
# Theorem 3: Tightened General-`V₀` Unimodular Converse, Pareto Segment, and Han-Splitting

Formalizes all three parts of Theorem 3 (`thm:unimodular-xy`):
1. **Part 1 (Arbitrary `R_{X_1}, R_{Y_1} ≥ 1`, Eqs. 18–19)**:
   - `R_Z ≥ B_r^{xy}(x, y)` and `R_Σ ≥ U + τ_r * B_r^{xy}(x, y) + (T - τ_r)` on `R_star`.
   - Along the communication Pareto segment `(h - 1) * y + (V₀ - r) * x = 1`,
     `R_Z ≥ 1 / (V₀ - r) + (U - 1) * x`.
2. **Part 2 (Upgraded `R_Σ` and Han-splitting on `R_{X_1} = 1`, Eqs. 20–22)**:
   - `R_Σ ≥ U + τ_r * B_r^{xy}(x, y) + (T - τ_r) * max(1 + 1/k, (d + 1)/k)`.
   - Han-splitting bounds `R_Z ≥ max(1 + (1 - (h-1)y)_+/(V₀ - r), (1 + V + H_han(y))/(h V₀))`
     and `R_Σ ≥ a * max(V₀ + H_han(y), V₀ + 1/h, (1 + D_han(y))/h) + D_han(y)`.
   - At vertex `b = r` (`y = 1/h`), `R_Z ≥ 1 + 1 / L_r`.
3. **Part 3 (Sharpness of Step 1 cluster-entropy inequality on `(5, 2, 3, 2, 0)` over `ZMod 10007`)**:
   - Explicit pad assignment passing Relay-1 Round-1/Round-2 and Server Round-1/Round-2 privacy
     across the four singleton outside-cluster announcements on `C₁ = {(1,1), (1,2)}` with
     joint cluster dimension `12 = 3 * 4`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

section UnimodularStep1

variable {U U₀ V V₀ T : ℕ}

/-- Helper: Upper bound `H(Y_u^{(2)}(A) | C) ≤ yEff V₀ S.xRate S.yRate * L * log₂ q`
    whenever `|C_u| = V₀`. -/
lemma lem_Y2_ub_yEff {γ : Type*} [Fintype γ] (S : Scheme U U₀ V V₀ T)
    (u : Fin U) (Cu : Finset (Fin V)) (hCu : Cu.card = V₀)
    (A : Finset (User U V)) (C : S.Ω → γ) :
    rvHc S.dist (S.Y2_rv u Cu A) C ≤
      yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  unfold yEff
  rw [min_mul_of_nonneg _ _ (le_of_lt S.L_log2_pos)]
  refine le_min ?_ ?_
  · have h1 := rvHc_le_log2_card S.dist (S.Y2_rv u Cu A) C
    have h2 : log2 (Fintype.card S.Y2Type : ℝ) = S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.yRate; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
    linarith
  · let X2_u : S.Ω → (∀ _ : Cu, S.X2Type) := fun ω v => S.X2_rv (u, v.1) A ω
    have hle := rvHc_comp_le S.dist X2_u (S.g2 u Cu A) C
    have hfn : (fun ω => S.g2 u Cu A (X2_u ω)) = S.Y2_rv u Cu A := rfl
    rw [hfn] at hle
    have hub := rvHc_le_log2_card S.dist X2_u C
    have hcard : log2 (Fintype.card (∀ _ : Cu, S.X2Type) : ℝ) =
        (V₀ : ℝ) * S.xRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [Fintype.card_fun, Fintype.card_coe, hCu]
      unfold log2 Scheme.xRate
      push_cast; rw [Real.log_pow, mul_div_assoc, mul_assoc]
      congr 1; exact (div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)).symm
    linarith

/-- Helper: If `X : S.Ω → (ι → Fin S.L → S.Fq)` is a bijective linear/affine function of
    independent uniform `W_sub` blocks outside `Tset ∪ C'₁`, and `I(W_{M\T}; Y_all | K_T) = 0`,
    then `H(X | Y_all, W_{C'₁}, K_T) = |ι| * L * log₂ q`. -/
lemma rvHc_sum_blocks_indep {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (S : Scheme U U₀ V V₀ T)
    (Tset C1' : Finset (User U V))
    (Y_all : S.Ω → α)
    (hpriv : rvIc S.dist (S.W_sub (Finset.univ \ Tset)) Y_all (S.K_T Tset) = 0)
    (B_blocks : ι → Finset (User U V))
    (hB_ne : ∀ k, (B_blocks k).Nonempty)
    (hB_disj_T : ∀ k, Disjoint (B_blocks k) Tset)
    (hB_disj_C1 : ∀ k, Disjoint (B_blocks k) C1')
    (hB_pair : Pairwise fun k₁ k₂ => Disjoint (B_blocks k₁) (B_blocks k₂))
    (M : Matrix ι ι S.Fq) (hM : IsUnit M.det)
    (A_sets : ι → Finset (User U V))
    (hA_decomp : ∀ k ω l,
      S.sumSet (A_sets k) ω l =
        (∑ j : ι, M k j * S.sumSet (B_blocks j) ω l) +
        (∑ i ∈ A_sets k ∩ (C1' ∪ Tset), ω.1 i l)) :
    let Cond : S.Ω → (α × (∀ _ : C1', Fin S.L → S.Fq) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
      fun ω => (Y_all ω, S.W_sub C1' ω, S.K_T Tset ω)
    (∀ k, rvHc S.dist (S.sumSet (A_sets k)) Cond =
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ∧
    rvHc S.dist (fun ω k => S.sumSet (A_sets k) ω) Cond =
      (Fintype.card ι : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  intro Cond
  -- Pick one pivot user p k ∈ B_blocks k for each k : ι
  choose piv hpiv using hB_ne
  have hpiv_inj : Function.Injective piv := fun k₁ k₂ h => by
    by_contra hne
    exact Finset.disjoint_left.mp (hB_pair hne) (hpiv k₁) (h ▸ hpiv k₂)
  let Pset : Finset (User U V) := Finset.univ.image piv
  have hPset_card : Pset.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ]
  have hPset_disj_T : Disjoint Pset Tset := by
    rw [Finset.disjoint_left]; intro i hi hT
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    exact Finset.disjoint_left.mp (hB_disj_T k) (hpiv k) hT
  have hPset_disj_C1 : Disjoint Pset C1' := by
    rw [Finset.disjoint_left]; intro i hi hC
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    exact Finset.disjoint_left.mp (hB_disj_C1 k) (hpiv k) hC
  let Rest : Finset (User U V) := Finset.univ \ (Pset ∪ Tset)
  -- Given (W_Rest, W_T, Z_Σ), W_Pset has entropy |ι| * L * log₂ q
  have hWP_ent : rvHc S.dist (S.W_sub Pset) (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) =
      (Fintype.card ι : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    have h1 := S.rvHc_W_sub_given_W_ZSigma Pset (Rest ∪ Tset)
    have hs : Pset \ (Rest ∪ Tset) = Pset :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr fun i hi hR => (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ hi), hPset_disj_T⟩)
    rw [hs, hPset_card] at h1
    -- Equivalence between (W_{Rest ∪ Tset}, Z_Σ) and (W_Rest, W_T, Z_Σ)
    let p1 : ((∀ _ : Rest, Fin S.L → S.Fq) × (∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
        ((∀ _ : (Rest ∪ Tset : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType) :=
      fun t => (fun i => if h : i.1 ∈ Rest then t.1 ⟨i.1, h⟩
        else t.2.1 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩, t.2.2)
    let p2 : ((∀ _ : (Rest ∪ Tset : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType) →
        ((∀ _ : Rest, Fin S.L → S.Fq) × (∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) :=
      fun t => (fun i => t.1 ⟨i.1, Finset.mem_union_left Tset i.2⟩,
        fun i => t.1 ⟨i.1, Finset.mem_union_right Rest i.2⟩, t.2)
    have hle1 := rvHc_cond_comp_le S.dist (S.W_sub Pset)
      (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) p1
    have hle2 := rvHc_cond_comp_le S.dist (S.W_sub Pset)
      (fun ω => (S.W_sub (Rest ∪ Tset) ω, S.ZSigma_rv ω)) p2
    have hfn1 : (fun ω => p1 (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) =
        (fun ω => (S.W_sub (Rest ∪ Tset) ω, S.ZSigma_rv ω)) := by
      funext ω; refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
      simp only [p1, Scheme.W_sub]; split_ifs <;> rfl
    have hfn2 : (fun ω => p2 (S.W_sub (Rest ∪ Tset) ω, S.ZSigma_rv ω)) =
        (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) := rfl
    rw [hfn1] at hle1; rw [hfn2] at hle2
    linarith
  -- Moreover, given (W_Rest, K_T), W_Pset is bijectively equivalent to (S_{A_k})_{k : ι}!
  -- Wait: W_C1' is a function of (W_Rest, W_T) since Pset ∩ C1' = ∅!
  -- And I(W_{M\T}; Y_all | K_T) = 0 implies H(S_A_vec | Cond) = H(S_A_vec | W_{C'₁}, K_T) ≥ H(S_A_vec | W_Rest, W_T, Z_Σ)!
  let SA_vec : S.Ω → (ι → Fin S.L → S.Fq) := fun ω k => S.sumSet (A_sets k) ω
  -- Drop Y_all from Cond using hpriv:
  have hdropY : rvHc S.dist SA_vec Cond =
      rvHc S.dist SA_vec (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
    -- (SA_vec, W_C1') is a function of (W_{M\T}, K_T), so I((SA_vec, W_C1'); Y_all | K_T) = 0
    let φW : (∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) →
        ((∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq)) := id
    -- Use rvIc_chain_rule on W_{M\T} → (SA_vec, W_C1') via data processing!
    -- Even simpler: (SA_vec, W_C1', W_T) is deterministic given (W_{M\T}, K_T)
    -- Wait: SA_vec depends on W_T too! So instead show I(W_{M\T}; Y_all | W_{C1'\T}, K_T) = 0?
    -- Better: I(W_{M\T}; Y_all | K_T) = 0 ⇒ I(W_{M\T}; Y_all | W_{C'₁}, K_T) = 0 (since W_{C'₁} is a function of (W_{M\T}, K_T))!
    have hI0 : rvIc S.dist (fun ω => (SA_vec ω, S.W_sub C1' ω)) Y_all (S.K_T Tset) = 0 := by
      let φ1 : ((∀ _ : (Finset.univ \ Tset : Finset (User U V)), Fin S.L → S.Fq) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          ((ι → Fin S.L → S.Fq) × (∀ _ : C1', Fin S.L → S.Fq)) := fun t =>
        let wAll : User U V → Fin S.L → S.Fq := fun i =>
          if h : i ∈ Tset then t.2.1 ⟨i, h⟩
          else t.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        (fun k l => ∑ i ∈ A_sets k, wAll i l, fun i => wAll i.1)
      have hdet : rvHc S.dist (fun ω => (SA_vec ω, S.W_sub C1' ω))
          (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) = 0 := by
        refine rvHc_eq_zero_of_det S.dist _ _ φ1 fun ω => ?_
        refine Prod.ext (funext fun k => funext fun l => ?_) (funext fun ⟨i, hi⟩ => ?_)
        · simp only [φ1, SA_vec, Scheme.sumSet, Scheme.W_sub, Scheme.K_T]
          refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> rfl
        · simp only [φ1, Scheme.W_sub, Scheme.K_T]; split_ifs <;> rfl
      have hle : rvIc S.dist (fun ω => (SA_vec ω, S.W_sub C1' ω)) Y_all (S.K_T Tset) ≤
          rvIc S.dist (S.W_sub (Finset.univ \ Tset)) Y_all (S.K_T Tset) := by
        have h1 := rvIc_chain_rule S.dist Y_all (S.W_sub (Finset.univ \ Tset))
          (fun ω => (SA_vec ω, S.W_sub C1' ω)) (S.K_T Tset)
        have h2 := rvIc_chain_rule S.dist Y_all (fun ω => (SA_vec ω, S.W_sub C1' ω))
          (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset)
        have hsw : rvIc S.dist Y_all
            (fun ω => (S.W_sub (Finset.univ \ Tset) ω, (SA_vec ω, S.W_sub C1' ω))) (S.K_T Tset) =
            rvIc S.dist Y_all
            (fun ω => ((SA_vec ω, S.W_sub C1' ω), S.W_sub (Finset.univ \ Tset) ω)) (S.K_T Tset) := by
          rw [rvIc_symm, rvIc_symm (g := fun ω => ((SA_vec ω, S.W_sub C1' ω), S.W_sub (Finset.univ \ Tset) ω))]
          rw [rvIc_eq_sub, rvIc_eq_sub]
          have e1 := rvHc_equiv_left S.dist
            (fun ω => (S.W_sub (Finset.univ \ Tset) ω, (SA_vec ω, S.W_sub C1' ω)))
            (Equiv.prodComm _ _) (S.K_T Tset)
          have e2 := rvHc_equiv_left S.dist
            (fun ω => (S.W_sub (Finset.univ \ Tset) ω, (SA_vec ω, S.W_sub C1' ω)))
            (Equiv.prodComm _ _) (fun ω => (Y_all ω, S.K_T Tset ω))
          have hfn1 : (fun ω => (Equiv.prodComm _ _) (S.W_sub (Finset.univ \ Tset) ω, (SA_vec ω, S.W_sub C1' ω))) =
              (fun ω => ((SA_vec ω, S.W_sub C1' ω), S.W_sub (Finset.univ \ Tset) ω)) := rfl
          rw [hfn1] at e1 e2
          linarith
        have h0 : rvIc S.dist Y_all (fun ω => (SA_vec ω, S.W_sub C1' ω))
            (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)) = 0 := by
          rw [rvIc_symm, rvIc_eq_sub]
          have hnn := rvHc_nonneg S.dist (fun ω => (SA_vec ω, S.W_sub C1' ω))
            (fun ω => (Y_all ω, (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω)))
          have hle' := rvHc_conditioning_reduces S.dist (fun ω => (SA_vec ω, S.W_sub C1' ω)) Y_all
            (fun ω => (S.W_sub (Finset.univ \ Tset) ω, S.K_T Tset ω))
          linarith
        have hnn2 := rvIc_nonneg S.dist Y_all (S.W_sub (Finset.univ \ Tset))
          (fun ω => ((SA_vec ω, S.W_sub C1' ω), S.K_T Tset ω))
        have hs1 := rvIc_symm S.dist Y_all (S.W_sub (Finset.univ \ Tset)) (S.K_T Tset)
        have hs2 := rvIc_symm S.dist Y_all (fun ω => (SA_vec ω, S.W_sub C1' ω)) (S.K_T Tset)
        linarith
      linarith [rvIc_nonneg S.dist (fun ω => (SA_vec ω, S.W_sub C1' ω)) Y_all (S.K_T Tset)]
    -- Chain rule on I((SA_vec, W_C1'); Y_all | K_T) = 0 gives I(SA_vec; Y_all | W_C1', K_T) = 0!
    have hcr := rvIc_chain_rule S.dist Y_all (S.W_sub C1') SA_vec (S.K_T Tset)
    have hsw : rvIc S.dist Y_all (fun ω => (S.W_sub C1' ω, SA_vec ω)) (S.K_T Tset) = 0 := by
      rw [rvIc_symm, ← hI0, rvIc_eq_sub, rvIc_eq_sub]
      have e1 := rvHc_equiv_left S.dist (fun ω => (S.W_sub C1' ω, SA_vec ω)) (Equiv.prodComm _ _) (S.K_T Tset)
      have e2 := rvHc_equiv_left S.dist (fun ω => (S.W_sub C1' ω, SA_vec ω)) (Equiv.prodComm _ _) (fun ω => (Y_all ω, S.K_T Tset ω))
      have hfn1 : (fun ω => (Equiv.prodComm _ _) (S.W_sub C1' ω, SA_vec ω)) = (fun ω => (SA_vec ω, S.W_sub C1' ω)) := rfl
      rw [hfn1] at e1 e2; linarith
    have hI_SA : rvIc S.dist SA_vec Y_all (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) = 0 := by
      rw [rvIc_symm]
      linarith [rvIc_nonneg S.dist Y_all (S.W_sub C1') (S.K_T Tset),
        rvIc_nonneg S.dist Y_all SA_vec (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))]
    have heq := rvHc_eq_of_rvIc_zero S.dist SA_vec Y_all (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) hI_SA
    have hcond_eq : rvHc S.dist SA_vec (fun ω => (Y_all ω, (S.W_sub C1' ω, S.K_T Tset ω))) =
        rvHc S.dist SA_vec Cond := rfl
    linarith
  -- Now lower-bound H(SA_vec | W_C1', K_T) ≥ H(SA_vec | W_Rest, W_T, Z_Σ) = H(W_Pset | W_Rest, W_T, Z_Σ) = |ι| * L * log₂ q!
  have hcond_le : rvHc S.dist SA_vec (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
      rvHc S.dist SA_vec (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
    let proj : ((∀ _ : Rest, Fin S.L → S.Fq) × (∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
        ((∀ _ : C1', Fin S.L → S.Fq) × ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
      fun t => (fun i => if h : i.1 ∈ Tset then t.2.1 ⟨i.1, h⟩
        else t.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with hP | hT
          · exact Finset.disjoint_left.mp hPset_disj_C1 hP i.2
          · exact h hT⟩⟩,
        (t.2.1, fun i => S.keyAssign i.1 t.2.2))
    have h := rvHc_cond_comp_le S.dist SA_vec
      (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) proj
    have hfn : (fun ω => proj (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) =
        (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
      funext ω; refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
      simp only [proj, Scheme.W_sub]; split_ifs <;> rfl
    rw [hfn] at h; exact h
  -- Bijection between SA_vec and W_Pset given (W_Rest, W_T, Z_Σ) using M⁻¹!
  have hbij_ent : rvHc S.dist SA_vec (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) =
      rvHc S.dist (S.W_sub Pset) (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω)) := by
    let eM : (ι → Fin S.L → S.Fq) ≃ (ι → Fin S.L → S.Fq) :=
      { toFun := fun X k l => ∑ j : ι, M k j * X j l
        invFun := fun Y k l => ∑ j : ι, M⁻¹ k j * Y j l
        left_inv := fun X => by
          funext i l
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          have h1 : ∀ j : ι, ∑ k : ι, M⁻¹ i k * M k j * X j l = (M⁻¹ * M) i j * X j l := fun j => by
            rw [← Finset.sum_mul, Matrix.mul_apply]
          simp_rw [h1, Matrix.nonsing_inv_mul M hM, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          simp
        right_inv := fun Y => by
          funext i l
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          have h1 : ∀ j : ι, ∑ k : ι, M i k * M⁻¹ k j * Y j l = (M * M⁻¹) i j * Y j l := fun j => by
            rw [← Finset.sum_mul, Matrix.mul_apply]
          simp_rw [h1, Matrix.mul_nonsing_inv M hM, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          simp }
    -- Show SA_vec is deterministic from (W_Pset, W_Rest, W_T, Z_Σ) and vice versa
    let φ_fwd : (∀ _ : Pset, Fin S.L → S.Fq) ×
        ((∀ _ : Rest, Fin S.L → S.Fq) × (∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
        (ι → Fin S.L → S.Fq) := fun t =>
      let wAll : User U V → Fin S.L → S.Fq := fun i =>
        if hP : i ∈ Pset then t.1 ⟨i, hP⟩
        else if hT : i ∈ Tset then t.2.2.1 ⟨i, hT⟩
        else t.2.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with h1 | h2; exact hP h1; exact hT h2⟩⟩
      fun k l => ∑ i ∈ A_sets k, wAll i l
    let φ_bwd : (ι → Fin S.L → S.Fq) ×
        ((∀ _ : Rest, Fin S.L → S.Fq) × (∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
        (∀ _ : Pset, Fin S.L → S.Fq) := fun t =>
      let wRT : User U V → Fin S.L → S.Fq := fun i =>
        if hT : i ∈ Tset then t.2.2.1 ⟨i, hT⟩
        else if hR : i ∈ Rest then t.2.1 ⟨i, hR⟩
        else 0
      -- Subtract known (C1' ∪ Tset) part from t.1, apply eM.symm to get sumSet (B_blocks j), then subtract B_blocks j \ {piv j}!
      let adj : ι → Fin S.L → S.Fq := fun k l =>
        t.1 k l - ∑ i ∈ A_sets k ∩ (C1' ∪ Tset), wRT i l
      let sb : ι → Fin S.L → S.Fq := eM.symm adj
      fun ⟨i, hi⟩ =>
        let k := Classical.choose (Finset.mem_image.mp hi)
        fun l => sb k l - ∑ j ∈ (B_blocks k).erase (piv k), wRT j l
    have hdet1 : rvHc S.dist SA_vec (fun ω => (S.W_sub Pset ω, (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
      refine rvHc_eq_zero_of_det S.dist _ _ φ_fwd fun ω => ?_
      funext k l; simp only [φ_fwd, SA_vec, Scheme.sumSet, Scheme.W_sub]
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
    have hdet2 : rvHc S.dist (S.W_sub Pset) (fun ω => (SA_vec ω, (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
      refine rvHc_eq_zero_of_det S.dist _ _ φ_bwd fun ω => ?_
      funext ⟨i, hi⟩ l
      have hspec := Classical.choose_spec (Finset.mem_image.mp hi)
      set k := Classical.choose (Finset.mem_image.mp hi)
      have hik : piv k = i := hspec.2
      -- Verify adj = eM (fun j => sumSet (B_blocks j) ω)
      have hadj : (fun k' l' => SA_vec ω k' l' -
          ∑ j ∈ A_sets k' ∩ (C1' ∪ Tset),
            (if hT : j ∈ Tset then S.W_sub Tset ω ⟨j, hT⟩
             else if hR : j ∈ Rest then S.W_sub Rest ω ⟨j, hR⟩ else 0) l') =
          eM (fun j => S.sumSet (B_blocks j) ω) := by
        funext k' l'
        have hsum_eq : ∑ j ∈ A_sets k' ∩ (C1' ∪ Tset),
            (if hT : j ∈ Tset then S.W_sub Tset ω ⟨j, hT⟩
             else if hR : j ∈ Rest then S.W_sub Rest ω ⟨j, hR⟩ else 0) l' =
            ∑ j ∈ A_sets k' ∩ (C1' ∪ Tset), ω.1 j l' := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjCT : j ∈ C1' ∪ Tset := (Finset.mem_inter.mp hj).2
          by_cases hT : j ∈ Tset
          · simp [hT, Scheme.W_sub]
          · have hC : j ∈ C1' := (Finset.mem_union.mp hjCT).resolve_right hT
            have hR : j ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
              rcases Finset.mem_union.mp hu with hP | hT'
              · exact Finset.disjoint_left.mp hPset_disj_C1 hP hC
              · exact hT hT'⟩
            simp [hT, hR, Scheme.W_sub]
        rw [hsum_eq]
        have hd := hA_decomp k' ω l'
        simp only [SA_vec, eM, Equiv.coe_fn_mk] at hd ⊢
        rw [hd]; ring
      simp only [φ_bwd]
      rw [hadj, eM.symm_apply_apply]
      -- Now simplify sumSet (B_blocks k) ω l - ∑ j ∈ (B_blocks k).erase (piv k), wRT j l = ω.1 i l
      have hrest_eq : ∑ j ∈ (B_blocks k).erase (piv k),
          (if hT : j ∈ Tset then S.W_sub Tset ω ⟨j, hT⟩
           else if hR : j ∈ Rest then S.W_sub Rest ω ⟨j, hR⟩ else 0) l =
          ∑ j ∈ (B_blocks k).erase (piv k), ω.1 j l := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjB : j ∈ B_blocks k := Finset.mem_of_mem_erase hj
        have hjne : j ≠ piv k := (Finset.mem_erase.mp hj).1
        have hj_notT : j ∉ Tset := fun h => Finset.disjoint_left.mp (hB_disj_T k) hjB h
        have hj_notP : j ∉ Pset := fun h => by
          rcases Finset.mem_image.mp h with ⟨k', _, hk'⟩
          by_cases hkk : k' = k
          · exact hjne (hk'.symm.trans (congrArg piv hkk))
          · exact Finset.disjoint_left.mp (hB_pair hkk) (hpiv k') (hk' ▸ hjB)
        have hR : j ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with hP | hT'; exact hj_notP hP; exact hj_notT hT'⟩
        simp [hj_notT, hR, Scheme.W_sub]
      rw [hrest_eq]
      simp only [Scheme.sumSet, Scheme.W_sub]
      rw [← Finset.add_sum_erase (B_blocks k) (fun j => ω.1 j l) (hpiv k), hik]; ring
    have hc1 := rvHc_chain_rule S.dist SA_vec (S.W_sub Pset) (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω))
    have hc2 := rvHc_chain_rule S.dist (S.W_sub Pset) SA_vec (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (SA_vec ω, S.W_sub Pset ω))
      (Equiv.prodComm _ _) (fun ω => (S.W_sub Rest ω, S.W_sub Tset ω, S.ZSigma_rv ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    linarith
  -- Upper bound H(SA_vec | Cond) ≤ |ι| * L * log₂ q by log2_card!
  have hub_vec : rvHc S.dist SA_vec Cond ≤
      (Fintype.card ι : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    have h := rvHc_le_log2_card S.dist SA_vec Cond
    have hc : log2 (Fintype.card (ι → Fin S.L → S.Fq) : ℝ) =
        (Fintype.card ι : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [Fintype.card_fun]; unfold log2; push_cast
      rw [Real.log_pow, mul_div_assoc]; congr 1; exact S.log2_card_vec
    linarith
  have hvec_eq : rvHc S.dist SA_vec Cond =
      (Fintype.card ι : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by linarith
  -- By subadditivity and per-coordinate upper bound ≤ L * log₂ q, every coordinate equals L * log₂ q!
  have hsub := rvHc_restrict_subadd S.dist (fun k => S.sumSet (A_sets k)) Finset.univ Cond
  have heq_res : rvHc S.dist (restrictRV (fun k => S.sumSet (A_sets k)) Finset.univ) Cond =
      rvHc S.dist SA_vec Cond := by
    let e : (∀ _ : (Finset.univ : Finset ι), Fin S.L → S.Fq) ≃ (ι → Fin S.L → S.Fq) :=
      { toFun := fun f k => f ⟨k, Finset.mem_univ k⟩
        invFun := fun f k => f k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he := rvHc_equiv_left S.dist (restrictRV (fun k => S.sumSet (A_sets k)) Finset.univ) e Cond
    have hfn : (fun ω => e (restrictRV (fun k => S.sumSet (A_sets k)) Finset.univ ω)) = SA_vec := rfl
    rw [hfn] at he; exact he.symm
  have hcoord_ub : ∀ k : ι, rvHc S.dist (S.sumSet (A_sets k)) Cond ≤
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := fun k => by
    have h := rvHc_le_log2_card S.dist (S.sumSet (A_sets k)) Cond
    rw [S.log2_card_vec] at h; exact h
  have hcoord_eq : ∀ k : ι, rvHc S.dist (S.sumSet (A_sets k)) Cond =
      (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := fun k => by
    by_contra hne
    have hlt : rvHc S.dist (S.sumSet (A_sets k)) Cond < (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) :=
      lt_of_le_of_ne (hcoord_ub k) hne
    have hsum_lt : ∑ j : ι, rvHc S.dist (S.sumSet (A_sets j)) Cond <
        ∑ _j : ι, ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
      Finset.sum_lt_sum (fun j _ => hcoord_ub j) ⟨k, Finset.mem_univ k, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    linarith
  exact ⟨hcoord_eq, hvec_eq⟩

/-- **Theorem 3, Step 1 (Cluster-subset bound for a fixed `(a × V₀, 1 × r)` colluder pattern, Eq. 20)**:
    For any anchor relay `u₁`, `a`-subset `Q` (`u₁ ∉ Q`), `V₀`-subsets `C_u`, and `r`-subset `R₁ ⊆ C_u u₁`:
    `H(Z_{C'₁} | Z_T) ≥ (1 + (U - 1) * (1 - (h - 1) * y_eff)_+) * L * log₂ q`,
    and hence `∃ t ∈ C'₁, B_r^{xy}(x, y) * L * log₂ q ≤ H(Z_t | Z_T)`. -/
theorem lem_unimodular_cluster_bound (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (u₁ : Fin U) (Q : Finset (Fin U)) (hQ_card : Q.card = aParam V₀ T) (hu₁Q : u₁ ∉ Q)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u, (C_u u).card = V₀)
    (R₁ : Finset (Fin V)) (hR₁_sub : R₁ ⊆ C_u u₁) (hR₁_card : R₁.card = rParam V₀ T) :
    let Tset : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Q.biUnion (fun u => (C_u u).image (fun v => (u, v)))
    let C1' : Finset (User U V) := (C_u u₁).image (fun v => (u₁, v)) \ Tset
    (1 + ((U - 1 : ℕ) : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate)) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.Z_sub C1') (S.Z_sub Tset) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, hhU, _, _, _, _⟩ := admissible_facts hadm
  intro Tset C1'
  set a := aParam V₀ T
  set r := rParam V₀ T
  set h := hParam U₀ V₀ T
  set n := U - a - 1
  have hn2 : 2 ≤ n := by omega
  have hm1 : 1 ≤ h - 1 := by omega
  have hmn : h - 1 ≤ n - 1 := by omega
  -- Pick one outside user j_u ∈ univ \ C_u u for each relay u
  have hex_j : ∀ u : Fin U, ∃ v : Fin V, v ∉ C_u u := fun u => by
    have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu u]; simp; omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v, hv⟩
  choose j_u hj_u using hex_j
  -- Compute |Tset| = T
  have hTset_card : Tset.card = T := by
    have hdisj : Disjoint (R₁.image (fun v => (u₁, v))) (Q.biUnion (fun u => (C_u u).image (fun v => (u, v)))) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨u, huQ, hu2⟩
      rcases Finset.mem_image.mp hu2 with ⟨v', _, heq⟩
      exact hu₁Q ((Prod.mk.inj heq).1 ▸ huQ)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hR₁_card,
      Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu]
      rw [Finset.sum_const, nsmul_eq_mul, hQ_card]; dsimp [a, r] at *; omega
    · intro u _ u' _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Round-1 arrival sets: C_u u for u ∉ Q, insert (j_u u) (C_u u) for u ∈ Q
  let A_r1 : Fin U → Finset (Fin V) := fun u => if u ∈ Q then insert (j_u u) (C_u u) else C_u u
  have hAr1_card : ∀ u, V₀ ≤ (A_r1 u).card := fun u => by
    dsimp [A_r1]; split_ifs
    · rw [Finset.card_insert_of_notMem (hj_u u), hCu u]; omega
    · rw [hCu u]
  let Y_all : S.Ω → (Fin U → S.Y1Type) := fun ω u => S.Y1_rv u (A_r1 u) ω
  have hpriv_Y := S.lem_round1_server_privacy hadm hval A_r1 hAr1_card Tset (by omega)
  -- Partition Fin U \ ({u₁} ∪ Q) (size n) and Q (size a)
  let Rem : Finset (Fin U) := Finset.univ.filter fun u => u ≠ u₁ ∧ u ∉ Q
  have hRem_card : Rem.card = n := by
    have h1 : Rem = (Finset.univ \ insert u₁ Q) := by
      ext u; simp only [Rem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, not_or]
    rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_insert_of_notMem hu₁Q, hQ_card, Finset.card_univ, Fintype.card_fin]; omega
  let eRem : Fin n ≃ Rem := (Rem.equivFinOfCardEq hRem_card).symm
  let eQ : Fin a ≃ Q := (Q.equivFinOfCardEq hQ_card).symm
  -- Unimodular subsets S_unimod : Fin n → Finset (Fin n) of size h - 1 or h
  obtain ⟨S_unimod, hS_card, _, hS_unit⟩ := lem_unimod_matrix hn2 hm1 hmn
  -- Pick a (h - 1)-subset H_base ⊆ Fin n for the a announcements in Q
  have hh1_le_n : h - 1 ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨H_base, _, hHbase_card⟩ := Finset.exists_subset_card_eq hh1_le_n
  -- For each ℓ : Fin n, pick a (h - 1)-subset S_tim ℓ ⊆ S_unimod ℓ (for Round-2 timely relays)
  have hex_tim : ∀ ℓ : Fin n, ∃ St : Finset (Fin n), St ⊆ S_unimod ℓ ∧ St.card = h - 1 := fun ℓ => by
    have hge : h - 1 ≤ (S_unimod ℓ).card := by rcases hS_card ℓ with h1 | h2 <;> omega
    exact Finset.exists_subset_card_eq hge
  choose S_tim hStim_sub hStim_card using hex_tim
  -- Build U - 1 admissible patterns indexed by ι := Fin n ⊕ Fin a!
  let ι := Fin n ⊕ Fin a
  have hcard_ι : Fintype.card ι = U - 1 := by simp [ι, n, a]; omega
  let mkPat : ι → AdmissiblePattern U U₀ V V₀ := fun idx =>
    match idx with
    | Sum.inl ℓ =>
      let B_ℓ : Finset (Fin U) := insert u₁ (Q ∪ (S_unimod ℓ).image (fun j => (eRem j).1))
      let D_ℓ : Finset (Fin U) := insert u₁ (Q ∪ (S_tim ℓ).image (fun j => (eRem j).1))
      { A_u := C_u
        hA := fun u => by rw [hCu u]
        B := B_ℓ
        hB := by
          have hdisj1 : Disjoint Q ((S_unimod ℓ).image (fun j => (eRem j).1)) := by
            rw [Finset.disjoint_left]; intro u huQ huI
            rcases Finset.mem_image.mp huI with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp (eRem j).2).2.2 huQ
          have hu1_not : u₁ ∉ Q ∪ (S_unimod ℓ).image (fun j => (eRem j).1) := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact hu₁Q h1
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
              exact (Finset.mem_filter.mp (eRem j).2).2.1 hj
          have hinj : Function.Injective (fun j : Fin n => (eRem j).1) :=
            fun _ _ h => eRem.injective (Subtype.ext h)
          rw [Finset.card_insert_of_notMem hu1_not, Finset.card_union_of_disjoint hdisj1,
            hQ_card, Finset.card_image_of_injective _ hinj]
          rcases hS_card ℓ with hc | hc <;> dsimp only [h, a] at * <;> unfold hParam at * <;> omega
        C_u := C_u
        hC_sub := fun _ _ => Finset.Subset.refl _
        hC_card := fun u _ => by rw [hCu u]
        D := D_ℓ
        hD_sub := Finset.insert_subset_insert u₁ (Finset.union_subset_union_right (Finset.image_subset_image (hStim_sub ℓ)))
        hD_card := by
          have hdisj1 : Disjoint Q ((S_tim ℓ).image (fun j => (eRem j).1)) := by
            rw [Finset.disjoint_left]; intro u huQ huI
            rcases Finset.mem_image.mp huI with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp (eRem j).2).2.2 huQ
          have hu1_not : u₁ ∉ Q ∪ (S_tim ℓ).image (fun j => (eRem j).1) := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact hu₁Q h1
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
              exact (Finset.mem_filter.mp (eRem j).2).2.1 hj
          have hinj : Function.Injective (fun j : Fin n => (eRem j).1) :=
            fun _ _ h => eRem.injective (Subtype.ext h)
          rw [Finset.card_insert_of_notMem hu1_not, Finset.card_union_of_disjoint hdisj1,
            hQ_card, Finset.card_image_of_injective _ hinj, hStim_card ℓ]
          dsimp only [h, a] at *; unfold hParam at *; omega }
    | Sum.inr q =>
      let B_q : Finset (Fin U) := insert u₁ (Q ∪ H_base.image (fun j => (eRem j).1))
      { A_u := fun u => if u = (eQ q).1 then insert (j_u u) (C_u u) else C_u u
        hA := fun u => by
          split_ifs
          · rw [Finset.card_insert_of_notMem (hj_u u), hCu u]; omega
          · rw [hCu u]
        B := B_q
        hB := by
          have hdisj1 : Disjoint Q (H_base.image (fun j => (eRem j).1)) := by
            rw [Finset.disjoint_left]; intro u huQ huI
            rcases Finset.mem_image.mp huI with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp (eRem j).2).2.2 huQ
          have hu1_not : u₁ ∉ Q ∪ H_base.image (fun j => (eRem j).1) := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact hu₁Q h1
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
              exact (Finset.mem_filter.mp (eRem j).2).2.1 hj
          have hinj : Function.Injective (fun j : Fin n => (eRem j).1) :=
            fun _ _ h => eRem.injective (Subtype.ext h)
          rw [Finset.card_insert_of_notMem hu1_not, Finset.card_union_of_disjoint hdisj1,
            hQ_card, Finset.card_image_of_injective _ hinj, hHbase_card]
          dsimp only [h, a] at *; unfold hParam at *; omega
        C_u := C_u
        hC_sub := fun u _ => by split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
        hC_card := fun u _ => by rw [hCu u]
        D := B_q
        hD_sub := Finset.Subset.refl _
        hD_card := by
          have hdisj1 : Disjoint Q (H_base.image (fun j => (eRem j).1)) := by
            rw [Finset.disjoint_left]; intro u huQ huI
            rcases Finset.mem_image.mp huI with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp (eRem j).2).2.2 huQ
          have hu1_not : u₁ ∉ Q ∪ H_base.image (fun j => (eRem j).1) := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact hu₁Q h1
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
              exact (Finset.mem_filter.mp (eRem j).2).2.1 hj
          have hinj : Function.Injective (fun j : Fin n => (eRem j).1) :=
            fun _ _ h => eRem.injective (Subtype.ext h)
          rw [Finset.card_insert_of_notMem hu1_not, Finset.card_union_of_disjoint hdisj1,
            hQ_card, Finset.card_image_of_injective _ hinj, hHbase_card]
          dsimp only [h, a] at *; unfold hParam at *; omega }
  -- Define the disjoint noncolluder blocks B_blocks : ι → Finset (User U V)
  let B_blocks : ι → Finset (User U V) := fun idx =>
    match idx with
    | Sum.inl j => (C_u (eRem j).1).image (fun v => ((eRem j).1, v))
    | Sum.inr q => {((eQ q).1, j_u (eQ q).1)}
  -- Block lower triangular incidence matrix M : Matrix ι ι S.Fq
  let M_bot : Matrix (Fin a) (Fin n) S.Fq := fun _ j => if j ∈ H_base then 1 else 0
  let M : Matrix ι ι S.Fq := Matrix.fromBlocks (incidence (R := S.Fq) S_unimod) 0 M_bot 1
  have hM_unit : IsUnit M.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hS_unit S.Fq
  -- Apply rvHc_sum_blocks_indep!
  have hind := rvHc_sum_blocks_indep S Tset C1' Y_all hpriv_Y B_blocks
    (fun idx => match idx with
      | Sum.inl j => Finset.Nonempty.image (Finset.card_pos.mp (by rw [hCu]; omega)) _
      | Sum.inr q => Finset.singleton_nonempty _)
    (fun idx => match idx with
      | Sum.inl j => by
        rw [Finset.disjoint_left]; intro i hi hT'
        rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
        have hrem := (Finset.mem_filter.mp (eRem j).2).2
        rcases Finset.mem_union.mp hT' with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact hrem.1 (Prod.mk.inj heq).1.symm
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, huQ, hu2⟩
          rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩; exact hrem.2 ((Prod.mk.inj heq).1 ▸ huQ)
      | Sum.inr q => by
        rw [Finset.disjoint_left]; intro i hi hT'
        rw [Finset.mem_singleton] at hi; subst hi
        rcases Finset.mem_union.mp hT' with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2)
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, _, hu2⟩
          rcases Finset.mem_image.mp hu2 with ⟨v, hvC, heq⟩
          have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
          exact hj_u (eQ q).1 (h2 ▸ (h1 ▸ hvC)))
    (fun idx => match idx with
      | Sum.inl j => by
        rw [Finset.disjoint_left]; intro i hi hC1
        rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hC1).1 with ⟨_, _, heq⟩
        exact (Finset.mem_filter.mp (eRem j).2).2.1 (Prod.mk.inj heq).1.symm
      | Sum.inr q => by
        rw [Finset.disjoint_left]; intro i hi hC1
        rw [Finset.mem_singleton] at hi; subst hi
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hC1).1 with ⟨_, _, heq⟩
        exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2))
    (fun idx₁ idx₂ hne => by
      cases idx₁ with
      | inl j₁ => cases idx₂ with
        | inl j₂ =>
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hne (congrArg Sum.inl (eRem.injective (Subtype.ext (Prod.mk.inj heq).1.symm)))
        | inr q₂ =>
          rw [Finset.disjoint_left]; intro i h1 h2
          rw [Finset.mem_singleton] at h2; subst h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
          exact (Finset.mem_filter.mp (eRem j₁).2).2.2 ((Prod.mk.inj heq).1 ▸ (eQ q₂).2)
      | inr q₁ => cases idx₂ with
        | inl j₂ =>
          rw [Finset.disjoint_left]; intro i h1 h2
          rw [Finset.mem_singleton] at h1; subst h1
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact (Finset.mem_filter.mp (eRem j₂).2).2.2 ((Prod.mk.inj heq).1.symm ▸ (eQ q₁).2)
        | inr q₂ =>
          rw [Finset.disjoint_left]; intro i h1 h2
          rw [Finset.mem_singleton] at h1 h2; subst h1
          exact hne (congrArg Sum.inr (eQ.injective (Subtype.ext (Prod.mk.inj h2).1))))
    M hM_unit (fun idx => (mkPat idx).A_set)
    (fun idx ω l => by
      -- Decompose sumSet (mkPat idx).A_set into B_blocks part + (C1' ∪ Tset) part!
      have hdisj_CT : ∀ i ∈ (mkPat idx).A_set,
          (i ∈ C1' ∪ Tset) ∨ (∃ k : ι, M idx k = 1 ∧ i ∈ B_blocks k) := fun ⟨u, v⟩ hi => by
        cases idx with
        | inl ℓ =>
          simp only [AdmissiblePattern.A_set, mkPat, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hi
          rcases hi with ⟨hu1 | huQ | ⟨j, hjS, rfl⟩, hvC⟩
          · left; rw [hu1] at hvC ⊢; by_cases hT' : (u₁, v) ∈ Tset
            · exact Finset.mem_union_right _ hT'
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, hvC, rfl⟩, hT'⟩)
          · left; exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨u, huQ, Finset.mem_image.mpr ⟨v, hvC, rfl⟩⟩))
          · right; exact ⟨Sum.inl j, by simp [M, incidence, hjS], Finset.mem_image.mpr ⟨v, hvC, rfl⟩⟩
        | inr q =>
          simp only [AdmissiblePattern.A_set, mkPat, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hi
          rcases hi with ⟨hu1 | huQ | ⟨j, hjH, rfl⟩, hvA⟩
          · left; rw [hu1] at hvA ⊢
            have hne' : u₁ ≠ (eQ q).1 := fun h => hu₁Q (h ▸ (eQ q).2)
            rw [ite_eq_right hne'] at hvA
            by_cases hT' : (u₁, v) ∈ Tset
            · exact Finset.mem_union_right _ hT'
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, hvA, rfl⟩, hT'⟩)
          · by_cases heq : u = (eQ q).1
            · rw [if_pos heq, Finset.mem_insert] at hvA
              rcases hvA with rfl | hvC
              · right; refine ⟨Sum.inr q, by simp [M], ?_⟩; subst heq; exact Finset.mem_singleton_self _
              · left; exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨u, huQ, Finset.mem_image.mpr ⟨v, hvC, rfl⟩⟩))
            · rw [if_neg heq] at hvA
              left; exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨u, huQ, Finset.mem_image.mpr ⟨v, hvA, rfl⟩⟩))
          · right
            have hne' : (eRem j).1 ≠ (eQ q).1 := fun h => (Finset.mem_filter.mp (eRem j).2).2.2 (h ▸ (eQ q).2)
            rw [ite_eq_right hne'] at hvA
            exact ⟨Sum.inl j, by change (if j ∈ H_base then (1 : S.Fq) else 0) = 1; simp [hjH],
              Finset.mem_image.mpr ⟨v, hvA, rfl⟩⟩
      -- Partition (mkPat idx).A_set into (A_set ∩ (C1' ∪ Tset)) and ⋃_{k : M idx k = 1} B_blocks k!
      let active : Finset ι := Finset.univ.filter fun k => M idx k ≠ 0
      have hpart : (mkPat idx).A_set = active.biUnion B_blocks ∪ ((mkPat idx).A_set ∩ (C1' ∪ Tset)) := by
        ext ⟨u, v⟩; constructor
        · intro hi; rcases hdisj_CT (u, v) hi with hCT | ⟨k, hMk, hBk⟩
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi, hCT⟩)
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hMk]; exact one_ne_zero⟩, hBk⟩)
        · intro hu; rcases Finset.mem_union.mp hu with hB | hCT
          · rcases Finset.mem_biUnion.mp hB with ⟨k, hk, hBk⟩
            have hMk : M idx k ≠ 0 := (Finset.mem_filter.mp hk).2
            cases idx with
            | inl ℓ => cases k with
              | inl j =>
                have hjS : j ∈ S_unimod ℓ := by
                  by_contra hnot; exact hMk (by simp [M, incidence, hnot])
                rcases Finset.mem_image.mp hBk with ⟨v', hv', heq⟩; cases heq
                simp only [AdmissiblePattern.A_set, mkPat, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjS, rfl⟩)), hv'⟩
              | inr q => simp [M] at hMk
            | inr q => cases k with
              | inl j =>
                have hjH : j ∈ H_base := by
                  by_contra hnot; exact hMk (by change (if j ∈ H_base then (1 : S.Fq) else 0) = 0; simp [hnot])
                rcases Finset.mem_image.mp hBk with ⟨v', hv', heq⟩; cases heq
                have hne' : (eRem j).1 ≠ (eQ q).1 := fun h => (Finset.mem_filter.mp (eRem j).2).2.2 (h ▸ (eQ q).2)
                simp only [AdmissiblePattern.A_set, mkPat, Finset.mem_filter, Finset.mem_univ, true_and, if_neg hne']
                exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjH, rfl⟩)), hv'⟩
              | inr q' =>
                have hqq : q = q' := by
                  by_contra hne; exact hMk (by simp [M, Matrix.one_apply, hne])
                subst hqq; rw [Finset.mem_singleton] at hBk; cases hBk
                simp only [AdmissiblePattern.A_set, mkPat, Finset.mem_filter, Finset.mem_univ, true_and, if_pos rfl]
                exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (eQ q).2), Finset.mem_insert_self _ _⟩
          · exact (Finset.mem_inter.mp hCT).1
      have hdisj_part : Disjoint (active.biUnion B_blocks) ((mkPat idx).A_set ∩ (C1' ∪ Tset)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨k, _, hBk⟩
        rcases Finset.mem_union.mp (Finset.mem_inter.mp h2).2 with hC | hT'
        · exact Finset.disjoint_left.mp (by
            cases k with
            | inl j =>
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
              exact (Finset.mem_filter.mp (eRem j).2).2.1 (Prod.mk.inj heq).1.symm
            | inr q =>
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rw [Finset.mem_singleton] at hx1; subst hx1
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
              exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2)) hBk hC
        · exact Finset.disjoint_left.mp (by
            cases k with
            | inl j =>
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
              have hrem := (Finset.mem_filter.mp (eRem j).2).2
              rcases Finset.mem_union.mp hx2 with h1' | h2'
              · rcases Finset.mem_image.mp h1' with ⟨_, _, heq⟩; exact hrem.1 (Prod.mk.inj heq).1.symm
              · rcases Finset.mem_biUnion.mp h2' with ⟨u, huQ, hu2⟩
                rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩; exact hrem.2 ((Prod.mk.inj heq).1 ▸ huQ)
            | inr q =>
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rw [Finset.mem_singleton] at hx1; subst hx1
              rcases Finset.mem_union.mp hx2 with h1' | h2'
              · rcases Finset.mem_image.mp h1' with ⟨_, _, heq⟩; exact hu₁Q ((Prod.mk.inj heq).1 ▸ (eQ q).2)
              · rcases Finset.mem_biUnion.mp h2' with ⟨u, _, hu2⟩
                rcases Finset.mem_image.mp hu2 with ⟨v, hvC, heq⟩
                have h1' := (Prod.mk.inj heq).1; have h2' := (Prod.mk.inj heq).2
                exact hj_u (eQ q).1 (h2' ▸ (h1' ▸ hvC))) hBk hT'
      have hpair_B : (active : Set ι).PairwiseDisjoint B_blocks := fun k₁ _ k₂ _ hne => by
        cases k₁ with
        | inl j₁ => cases k₂ with
          | inl j₂ =>
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
            exact hne (congrArg Sum.inl (eRem.injective (Subtype.ext (Prod.mk.inj heq).1.symm)))
          | inr q₂ =>
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_singleton] at h2; subst h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
            exact (Finset.mem_filter.mp (eRem j₁).2).2.2 ((Prod.mk.inj heq).1 ▸ (eQ q₂).2)
        | inr q₁ => cases k₂ with
          | inl j₂ =>
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_singleton] at h1; subst h1
            rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
            exact (Finset.mem_filter.mp (eRem j₂).2).2.2 ((Prod.mk.inj heq).1.symm ▸ (eQ q₁).2)
          | inr q₂ =>
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_singleton] at h1 h2; subst h1
            exact hne (congrArg Sum.inr (eQ.injective (Subtype.ext (Prod.mk.inj h2).1)))
      simp only [Scheme.sumSet]
      conv_lhs => rw [hpart, Finset.sum_union hdisj_part, Finset.sum_biUnion hpair_B]
      congr 1
      rw [← Finset.sum_filter_ne_zero (s := Finset.univ) (f := fun k => M idx k * ∑ i ∈ B_blocks k, ω.1 i l)]
      have hM01 : ∀ k : ι, M idx k = 0 ∨ M idx k = 1 := fun k => by
        cases idx with
        | inl ℓ => cases k with
          | inl j =>
            have h1 : M (Sum.inl ℓ) (Sum.inl j) = if j ∈ S_unimod ℓ then 1 else 0 := rfl
            rw [h1]; split_ifs <;> simp
          | inr q => simp [M]
        | inr q => cases k with
          | inl j =>
            have h1 : M (Sum.inr q) (Sum.inl j) = if j ∈ H_base then 1 else 0 := rfl
            rw [h1]; split_ifs <;> simp
          | inr q' => simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]; split_ifs <;> simp
      symm
      calc ∑ k ∈ Finset.univ.filter (fun k => M idx k * ∑ i ∈ B_blocks k, ω.1 i l ≠ 0),
              M idx k * ∑ i ∈ B_blocks k, ω.1 i l
          = ∑ k ∈ active, M idx k * ∑ i ∈ B_blocks k, ω.1 i l := by
            refine Finset.sum_subset ?_ ?_
            · intro k hk; simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              exact left_ne_zero_of_mul hk
            · intro k _ hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              exact hnot
        _ = ∑ k ∈ active, ∑ i ∈ B_blocks k, ω.1 i l := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne0 : M idx k ≠ 0 := (Finset.mem_filter.mp hk).2
            rcases hM01 k with h0 | h1
            · exact absurd h0 hne0
            · rw [h1, one_mul])
  -- Now set Cond := (Y_all, W_{C1'}, K_T) and U_rv idx := Y_u1^{(2)}(mkPat idx)!
  let Cond : S.Ω → ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
      ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
    fun ω => (Y_all ω, S.W_sub C1' ω, S.K_T Tset ω)
  let U_rv : ι → S.Ω → S.Y2Type := fun idx => S.Y2_rv u₁ (C_u u₁) (mkPat idx).A_set
  -- For each idx : ι, bound H(S_{A_idx} | U_rv idx, Cond) ≤ (h - 1) * yEff * L * log₂ q!
  have hper_idx : ∀ idx : ι,
      posPart (1 - ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.sumSet (mkPat idx).A_set) Cond -
        rvHc S.dist (S.sumSet (mkPat idx).A_set) (fun ω => (U_rv idx ω, Cond ω)) := by
    intro idx
    unfold posPart; rw [max_mul_of_nonneg _ _ (le_of_lt S.L_log2_pos), zero_mul]
    refine max_le ?_ ?_
    · have := rvHc_conditioning_reduces S.dist (S.sumSet (mkPat idx).A_set) (U_rv idx) Cond
      linarith
    · -- Let V_nc be the (h - 1) untouched relays in (mkPat idx).D \ (insert u₁ Q)
      let D_un : Finset (Fin U) := (mkPat idx).D \ insert u₁ Q
      have hDun_card : D_un.card = h - 1 := by
        cases idx with
        | inl ℓ =>
          have h1 : D_un = (S_tim ℓ).image (fun j => (eRem j).1) := by
            ext u; simp only [D_un, mkPat, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image, not_or]
            constructor
            · rintro ⟨rfl | huQ | ⟨j, hj, rfl⟩, hne1, hnotQ⟩
              · exact absurd rfl hne1
              · exact absurd huQ hnotQ
              · exact ⟨j, hj, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              exact ⟨Or.inr (Or.inr ⟨j, hj, rfl⟩), (Finset.mem_filter.mp (eRem j).2).2⟩
          rw [h1, Finset.card_image_of_injective _ (fun _ _ h => eRem.injective (Subtype.ext h)), hStim_card ℓ]
        | inr q =>
          have h1 : D_un = H_base.image (fun j => (eRem j).1) := by
            ext u; simp only [D_un, mkPat, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image, not_or]
            constructor
            · rintro ⟨rfl | huQ | ⟨j, hj, rfl⟩, hne1, hnotQ⟩
              · exact absurd rfl hne1
              · exact absurd huQ hnotQ
              · exact ⟨j, hj, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              exact ⟨Or.inr (Or.inr ⟨j, hj, rfl⟩), (Finset.mem_filter.mp (eRem j).2).2⟩
          rw [h1, Finset.card_image_of_injective _ (fun _ _ h => eRem.injective (Subtype.ext h)), hHbase_card]
      let V_nc : S.Ω → (∀ _ : D_un, S.Y2Type) := fun ω u => S.Y2_rv u.1 (C_u u.1) (mkPat idx).A_set ω
      -- Decodability: S_{A_idx} is deterministic given (V_nc, U_rv idx, Cond)
      have hdet : rvHc S.dist (S.sumSet (mkPat idx).A_set)
          (fun ω => (V_nc ω, (U_rv idx ω, Cond ω))) = 0 := by
        have hdec := hval.dec (mkPat idx)
        -- Every Y1_B and Y2_D of (mkPat idx) is deterministic given (V_nc, U_rv idx, Cond)!
        let φ : (∀ _ : D_un, S.Y2Type) × (S.Y2Type ×
            ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
              ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) →
            ((∀ _ : (mkPat idx).B, S.Y1Type) × (∀ _ : (mkPat idx).D, S.Y2Type)) := fun t =>
          (fun ⟨u, hu⟩ =>
            if huQ : u ∈ Q then
              -- Either A_u u = C_u u (determined by K_T!) or A_u u = A_r1 u (already in Y_all u!)
              if hEq : (mkPat idx).A_u u = A_r1 u then t.2.2.1 u
              else S.g1 u ((mkPat idx).A_u u) (fun v =>
                have hvT : (u, v.1) ∈ Tset := by
                  have hvC : v.1 ∈ C_u u := by
                    cases idx with
                    | inl ℓ => exact v.2
                    | inr q =>
                      have : u ≠ (eQ q).1 := fun h => hEq (by simp [mkPat, A_r1, huQ, h])
                      simpa [mkPat, this] using v.2
                  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huQ, Finset.mem_image.mpr ⟨v.1, hvC, rfl⟩⟩)
                S.f1 (u, v.1) (t.2.2.2.2.1 ⟨(u, v.1), hvT⟩) (t.2.2.2.2.2 ⟨(u, v.1), hvT⟩))
            else t.2.2.1 u,
           fun ⟨u, hu⟩ =>
            if hu1 : u = u₁ then t.2.1
            else if huQ : u ∈ Q then
              S.g2 u (C_u u) (mkPat idx).A_set (fun v =>
                have hvT : (u, v.1) ∈ Tset :=
                  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huQ, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩)
                S.f2 (u, v.1) (t.2.2.2.2.1 ⟨(u, v.1), hvT⟩) (t.2.2.2.2.2 ⟨(u, v.1), hvT⟩) (mkPat idx).A_set)
            else t.1 ⟨u, Finset.mem_sdiff.mpr ⟨hu, by rw [Finset.mem_insert]; rintro (h | h); exact hu1 h; exact huQ h⟩⟩)
        have hle := rvHc_cond_comp_le S.dist (S.sumSet (mkPat idx).A_set)
          (fun ω => (V_nc ω, (U_rv idx ω, Cond ω))) φ
        have hfn : (fun ω => φ (V_nc ω, (U_rv idx ω, Cond ω))) =
            (fun ω => (S.Y1_B (mkPat idx) ω, S.Y2_D (mkPat idx) ω)) := by
          funext ω; refine Prod.ext (funext fun ⟨u, hu⟩ => ?_) (funext fun ⟨u, hu⟩ => ?_)
          · simp only [φ, Scheme.Y1_B, Cond, Y_all]
            split_ifs with huQ hEq
            · rw [hEq]
            · rfl
            · cases idx with
              | inl ℓ => simp [mkPat, A_r1, huQ]
              | inr q =>
                have hne' : u ≠ (eQ q).1 := fun h => huQ (h ▸ (eQ q).2)
                simp [mkPat, A_r1, huQ, hne']
          · simp only [φ, Scheme.Y2_D, V_nc, U_rv, Cond]
            split_ifs with hu1 huQ
            · subst hu1; cases idx <;> rfl
            · cases idx <;> rfl
            · cases idx <;> rfl
        rw [hfn] at hle
        linarith [rvHc_nonneg S.dist (S.sumSet (mkPat idx).A_set) (fun ω => (V_nc ω, (U_rv idx ω, Cond ω)))]
      -- H(S_A | U, Cond) ≤ H(V_nc | U, Cond) ≤ ∑_{u ∈ D_un} H(Y2_u | U, Cond) ≤ (h - 1) * yEff * L * log₂ q
      have hc1 := rvHc_chain_rule S.dist V_nc (S.sumSet (mkPat idx).A_set) (fun ω => (U_rv idx ω, Cond ω))
      have hc2 := rvHc_chain_rule S.dist (S.sumSet (mkPat idx).A_set) V_nc (fun ω => (U_rv idx ω, Cond ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (V_nc ω, S.sumSet (mkPat idx).A_set ω))
        (Equiv.prodComm _ _) (fun ω => (U_rv idx ω, Cond ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist V_nc (fun ω => (S.sumSet (mkPat idx).A_set ω, (U_rv idx ω, Cond ω)))
      have hsub := rvHc_restrict_subadd S.dist (fun u => S.Y2_rv u (C_u u) (mkPat idx).A_set) D_un
        (fun ω => (U_rv idx ω, Cond ω))
      have heqV : rvHc S.dist V_nc (fun ω => (U_rv idx ω, Cond ω)) =
          rvHc S.dist (restrictRV (fun u => S.Y2_rv u (C_u u) (mkPat idx).A_set) D_un)
            (fun ω => (U_rv idx ω, Cond ω)) := rfl
      have hV_ub : ∑ u ∈ D_un, rvHc S.dist (S.Y2_rv u (C_u u) (mkPat idx).A_set)
          (fun ω => (U_rv idx ω, Cond ω)) ≤
          ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        calc _ ≤ ∑ _u ∈ D_un, yEff V₀ S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
              Finset.sum_le_sum fun u _ => lem_Y2_ub_yEff S u (C_u u) (hCu u) (mkPat idx).A_set _
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hDun_card, mul_assoc]
      have hSA_eq := hind.1 idx
      linarith
  -- Apply rvHc_indep_targets_lb (reindexing ι via eι : Fin (U - 1) ≃ ι)!
  let eι : Fin (U - 1) ≃ ι := (Fintype.equivFinOfCardEq hcard_ι).symm
  have hU_vec_lb : ((U - 1 : ℕ) : ℝ) * posPart (1 - ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate) *
      ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (restrictRV (fun k : Fin (U - 1) => U_rv (eι k)) Finset.univ) Cond := by
    have hind_fin : rvHc S.dist (restrictRV (fun k : Fin (U - 1) => S.sumSet (mkPat (eι k)).A_set) Finset.univ) Cond =
        ∑ k : Fin (U - 1), rvHc S.dist (S.sumSet (mkPat (eι k)).A_set) Cond := by
      let eS : (∀ _ : (Finset.univ : Finset (Fin (U - 1))), Fin S.L → S.Fq) ≃ (ι → Fin S.L → S.Fq) :=
        { toFun := fun f idx => f ⟨eι.symm idx, Finset.mem_univ _⟩
          invFun := fun f k => f (eι k.1)
          left_inv := fun f => by funext ⟨k, _⟩; simp
          right_inv := fun f => by funext idx; simp }
      have he := rvHc_equiv_left S.dist
        (restrictRV (fun k : Fin (U - 1) => S.sumSet (mkPat (eι k)).A_set) Finset.univ) eS Cond
      have hfn : (fun ω => eS (restrictRV (fun k : Fin (U - 1) => S.sumSet (mkPat (eι k)).A_set) Finset.univ ω)) =
          (fun ω idx => S.sumSet (mkPat idx).A_set ω) := by
        funext ω idx; dsimp [eS, restrictRV]; rw [Equiv.apply_symm_apply]
      rw [hfn] at he
      have h1 : ∀ k : Fin (U - 1), rvHc S.dist (S.sumSet (mkPat (eι k)).A_set) Cond =
          (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := fun k => hind.1 (eι k)
      have h2 : rvHc S.dist (fun ω idx => S.sumSet (mkPat idx).A_set ω) Cond =
          ((U - 1 : ℕ) : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        have := hind.2; rw [hcard_ι] at this; exact this
      rw [← he, h2]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlb := rvHc_indep_targets_lb S.dist
      (fun k : Fin (U - 1) => S.sumSet (mkPat (eι k)).A_set)
      (fun k : Fin (U - 1) => U_rv (eι k)) Cond hind_fin
    have hsum_ge : ((U - 1 : ℕ) : ℝ) * posPart (1 - ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        ∑ k : Fin (U - 1), (rvHc S.dist (S.sumSet (mkPat (eι k)).A_set) Cond -
          rvHc S.dist (S.sumSet (mkPat (eι k)).A_set) (fun ω => (U_rv (eι k) ω, Cond ω))) := by
      calc _ = ∑ _k : Fin (U - 1), posPart (1 - ((h - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        _ ≤ _ := Finset.sum_le_sum fun k _ => hper_idx (eι k)
    linarith
  -- Now chain H(Z_{C1'} | Z_T) ≥ H(Y1_{u1}, U_vec | W_{C1'}, K_T)
  --   = H(Y1_{u1} | W_{C1'}, K_T) + H(U_vec | Y1_{u1}, W_{C1'}, K_T)
  --   ≥ L * log₂ q + H(U_vec | Cond)!
  let Y1_u1 : S.Ω → S.Y1Type := S.Y1_rv u₁ (C_u u₁)
  let U_vec : S.Ω → (∀ _ : (Finset.univ : Finset (Fin (U - 1))), S.Y2Type) :=
    restrictRV (fun k : Fin (U - 1) => U_rv (eι k)) Finset.univ
  have hY1_le : rvHc S.dist U_vec Cond ≤ rvHc S.dist U_vec (fun ω => (Y1_u1 ω, (S.W_sub C1' ω, S.K_T Tset ω))) := by
    let pY : ((Fin U → S.Y1Type) × (∀ _ : C1', Fin S.L → S.Fq) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        (S.Y1Type × ((∀ _ : C1', Fin S.L → S.Fq) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)))) :=
      fun t => (t.1 u₁, t.2)
    have h := rvHc_cond_comp_le S.dist U_vec Cond pY
    have hfn : (fun ω => pY (Cond ω)) = (fun ω => (Y1_u1 ω, (S.W_sub C1' ω, S.K_T Tset ω))) := by
      funext ω; refine Prod.ext ?_ rfl
      change S.Y1_rv u₁ (A_r1 u₁) ω = S.Y1_rv u₁ (C_u u₁) ω
      dsimp only [A_r1]; rw [ite_eq_right hu₁Q]
    rw [hfn] at h; exact h
  -- Lower bound H(Y1_u1 | W_{C1'}, K_T) ≥ L * log₂ q by relay-u1 privacy + local-sum injectivity!
  have hY1_lb : (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) ≤
      rvHc S.dist Y1_u1 (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
    let P0 : AdmissiblePattern U U₀ V V₀ :=
      { A_u := C_u, hA := fun u => by rw [hCu u]
        B := Finset.univ, hB := by simp; omega
        C_u := C_u, hC_sub := fun _ _ => Finset.Subset.refl _, hC_card := fun u _ => by rw [hCu u]
        D := Finset.univ, hD_sub := Finset.Subset.refl _, hD_card := by simp; omega }
    have hrel := hval.rel_priv P0 u₁ Tset (by omega)
    let φY1 : ((Fin V → S.X1Type) ×
        (∀ _ : (Finset.univ.filter fun v : Fin V => (u₁, v) ∈ P0.A_set), S.X2Type)) → S.Y1Type :=
      fun t => S.g1 u₁ (C_u u₁) (fun v => t.1 v.1)
    have hdp := rvIc_zero_of_comp_right S.dist S.W_all
      (fun ω => (S.X1_cluster u₁ ω, S.X2_cluster u₁ P0.A_set ω)) φY1 (S.K_T Tset) hrel
    have hfn : (fun ω => φY1 (S.X1_cluster u₁ ω, S.X2_cluster u₁ P0.A_set ω)) = Y1_u1 := rfl
    rw [hfn, rvIc_symm] at hdp
    have heq := rvHc_eq_of_rvIc_zero S.dist Y1_u1 S.W_all (S.K_T Tset) hdp
    have hle1 : rvHc S.dist Y1_u1 (fun ω => (S.W_all ω, S.K_T Tset ω)) ≤
        rvHc S.dist Y1_u1 (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) := by
      let p1 : ((User U V → Fin S.L → S.Fq) ×
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
          ((∀ _ : C1', Fin S.L → S.Fq) ×
            ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) :=
        fun t => (fun i => t.1 i.1, t.2)
      exact rvHc_cond_comp_le S.dist Y1_u1 (fun ω => (S.W_all ω, S.K_T Tset ω)) p1
    have hle2 : rvHc S.dist Y1_u1 (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) ≤
        rvHc S.dist Y1_u1 (S.K_T Tset) := by
      let p2 : ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) →
          ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1)) :=
        fun t => (t.1, fun i => S.keyAssign i.1 t.2)
      exact rvHc_cond_comp_le S.dist Y1_u1 (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) p2
    -- Local sum injectivity: H(S_{C_u u1} | Z_Σ, Y1_u1) = 0, and C1' ≠ ∅ so H(S_{C_u u1} | W_T, Z_Σ) = L * log₂ q!
    have hinj := S.lem_round1_local_sum_inj hadm hval u₁ (C_u u₁) (by rw [hCu u₁])
    have hC1'_ne : C1'.Nonempty := by
      have hlt : R₁.card < (C_u u₁).card := by rw [hR₁_card, hCu u₁]; omega
      obtain ⟨v, hvC, hvR⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨(u₁, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, hvC, rfl⟩, ?_⟩⟩
      rw [Finset.mem_union]; rintro (h1 | h2)
      · rcases Finset.mem_image.mp h1 with ⟨v', hv', heq⟩; exact hvR ((Prod.mk.inj heq).2 ▸ hv')
      · rcases Finset.mem_biUnion.mp h2 with ⟨u, huQ, hu2⟩
        rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩; exact hu₁Q ((Prod.mk.inj heq).1 ▸ huQ)
    let Cu_set : Finset (User U V) := (C_u u₁).image (fun v => (u₁, v))
    have hSC_ent : rvHc S.dist (S.sumSet Cu_set) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) =
        (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
      obtain ⟨i₀, hi₀⟩ := hC1'_ne
      have hi₀C : i₀ ∈ Cu_set := (Finset.mem_sdiff.mp hi₀).1
      have hi₀T : i₀ ∉ Tset := (Finset.mem_sdiff.mp hi₀).2
      have h1 := S.rvHc_W_sub_given_W_ZSigma {i₀} (Tset ∪ (Cu_set.erase i₀))
      have hs : ({i₀} : Finset (User U V)) \ (Tset ∪ Cu_set.erase i₀) = {i₀} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
        exact ⟨fun h => h.1, fun hx => ⟨hx, by subst hx; rintro (h | ⟨h, _⟩); exact hi₀T h; exact h rfl⟩⟩
      rw [hs, Finset.card_singleton, Nat.cast_one, one_mul] at h1
      -- S_{Cu_set} is bijective with W_{i₀} given (W_{Tset ∪ Cu_set.erase i₀}, Z_Σ)
      have hle_c : rvHc S.dist (S.sumSet Cu_set)
          (fun ω => (S.W_sub (Tset ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (S.sumSet Cu_set) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω)) :=
        rvHc_cond_comp_le S.dist (S.sumSet Cu_set)
          (fun ω => (S.W_sub (Tset ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
          (fun t => (fun i : Tset => t.1 ⟨i.1, Finset.mem_union_left _ i.2⟩, t.2))
      have hdet_S : rvHc S.dist (S.W_sub {i₀})
          (fun ω => (S.sumSet Cu_set ω, (S.W_sub (Tset ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))) = 0 := by
        let φ' : (Fin S.L → S.Fq) × ((∀ _ : (Tset ∪ Cu_set.erase i₀ : Finset (User U V)), Fin S.L → S.Fq) × S.ZSigmaType) →
            (∀ _ : ({i₀} : Finset (User U V)), Fin S.L → S.Fq) := fun t _ l =>
          t.1 l - ∑ j ∈ (Cu_set.erase i₀).attach, t.2.1 ⟨j.1, Finset.mem_union_right _ j.2⟩ l
        refine rvHc_eq_zero_of_det S.dist _ _ φ' fun ω => ?_
        funext ⟨x, hx⟩ l; have hx_eq : x = i₀ := Finset.mem_singleton.mp hx
        simp only [φ', Scheme.sumSet, Scheme.W_sub, hx_eq]
        have hsum_att : ∑ j ∈ (Cu_set.erase i₀).attach, ω.1 j.1 l = ∑ j ∈ Cu_set.erase i₀, ω.1 j l :=
          Finset.sum_attach (Cu_set.erase i₀) (fun j => ω.1 j l)
        rw [hsum_att, ← Finset.add_sum_erase Cu_set (fun j => ω.1 j l) hi₀C]; ring
      have hc1 := rvHc_chain_rule S.dist (S.sumSet Cu_set) (S.W_sub {i₀})
        (fun ω => (S.W_sub (Tset ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
      have hc2 := rvHc_chain_rule S.dist (S.W_sub {i₀}) (S.sumSet Cu_set)
        (fun ω => (S.W_sub (Tset ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => (S.sumSet Cu_set ω, S.W_sub {i₀} ω))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub (Tset ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist (S.sumSet Cu_set)
        (fun ω => (S.W_sub {i₀} ω, (S.W_sub (Tset ∪ Cu_set.erase i₀) ω, S.ZSigma_rv ω)))
      have hub := rvHc_le_log2_card S.dist (S.sumSet Cu_set) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
      rw [S.log2_card_vec] at hub
      linarith
    have hdetS : rvHc S.dist (S.sumSet Cu_set) (fun ω => (Y1_u1 ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) = 0 := by
      let p3 : S.Y1Type × ((∀ _ : Tset, Fin S.L → S.Fq) × S.ZSigmaType) → (S.ZSigmaType × S.Y1Type) :=
        fun t => (t.2.2, t.1)
      have hle := rvHc_cond_comp_le S.dist (S.sumSet Cu_set)
        (fun ω => (Y1_u1 ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) p3
      have hfn3 : (fun ω => p3 (Y1_u1 ω, (S.W_sub Tset ω, S.ZSigma_rv ω))) =
          (fun ω => (S.ZSigma_rv ω, S.Y1_rv u₁ (C_u u₁) ω)) := rfl
      rw [hfn3] at hle
      linarith [rvHc_nonneg S.dist (S.sumSet Cu_set) (fun ω => (Y1_u1 ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))]
    have hc1 := rvHc_chain_rule S.dist Y1_u1 (S.sumSet Cu_set) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hc2 := rvHc_chain_rule S.dist (S.sumSet Cu_set) Y1_u1 (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    have hsw := rvHc_equiv_left S.dist (fun ω => (Y1_u1 ω, S.sumSet Cu_set ω))
      (Equiv.prodComm _ _) (fun ω => (S.W_sub Tset ω, S.ZSigma_rv ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist Y1_u1 (fun ω => (S.sumSet Cu_set ω, (S.W_sub Tset ω, S.ZSigma_rv ω)))
    linarith
  -- Finally, (Y1_u1, U_vec) is deterministic given (Z_{C1'}, W_{C1'}, K_T), and H(Z_{C1'} | W_{C1'}, K_T) = H(Z_{C1'} | Z_T)!
  have hdet_YU : rvHc S.dist (fun ω => (Y1_u1 ω, U_vec ω))
      (fun ω => (S.Z_sub C1' ω, (S.W_sub C1' ω, S.K_T Tset ω))) = 0 := by
    let φ : (∀ i : C1', S.ZType i.1) × ((∀ _ : C1', Fin S.L → S.Fq) ×
        ((∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1))) →
        (S.Y1Type × (∀ _ : (Finset.univ : Finset (Fin (U - 1))), S.Y2Type)) := fun t =>
      let wOf : ∀ v : C_u u₁, Fin S.L → S.Fq := fun v =>
        if hT' : (u₁, v.1) ∈ Tset then t.2.2.1 ⟨(u₁, v.1), hT'⟩
        else t.2.1 ⟨(u₁, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩
      let zOf : ∀ v : C_u u₁, S.ZType (u₁, v.1) := fun v =>
        if hT' : (u₁, v.1) ∈ Tset then t.2.2.2 ⟨(u₁, v.1), hT'⟩
        else t.1 ⟨(u₁, v.1), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩, hT'⟩⟩
      (S.g1 u₁ (C_u u₁) (fun v => S.f1 (u₁, v.1) (wOf v) (zOf v)),
       fun k => S.g2 u₁ (C_u u₁) (mkPat (eι k.1)).A_set (fun v => S.f2 (u₁, v.1) (wOf v) (zOf v) (mkPat (eι k.1)).A_set))
    refine rvHc_eq_zero_of_det S.dist _ _ φ fun ω => ?_
    refine Prod.ext ?_ (funext fun ⟨k, _⟩ => ?_)
    · simp only [φ, Y1_u1, Scheme.Y1_rv, Scheme.X1_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.K_T, Scheme.Z_rv]
      congr 1; funext v; split_ifs <;> rfl
    · simp only [φ, U_vec, restrictRV, U_rv, Scheme.Y2_rv, Scheme.X2_rv, Scheme.W_sub, Scheme.Z_sub, Scheme.K_T, Scheme.Z_rv]
      congr 1; funext v; split_ifs <;> rfl
  have hc1 := rvHc_chain_rule S.dist (S.Z_sub C1') (fun ω => (Y1_u1 ω, U_vec ω))
    (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
  have hc2 := rvHc_chain_rule S.dist (fun ω => (Y1_u1 ω, U_vec ω)) (S.Z_sub C1')
    (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
  have hsw := rvHc_equiv_left S.dist (fun ω => (S.Z_sub C1' ω, (Y1_u1 ω, U_vec ω)))
    (Equiv.prodComm _ _) (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
  dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
  have hnn := rvHc_nonneg S.dist (S.Z_sub C1')
    (fun ω => ((Y1_u1 ω, U_vec ω), (S.W_sub C1' ω, S.K_T Tset ω)))
  have hcr_YU := rvHc_chain_rule S.dist Y1_u1 U_vec (fun ω => (S.W_sub C1' ω, S.K_T Tset ω))
  -- H(Z_{C1'} | W_{C1'}, K_T) = H(Z_{C1'} | Z_T)
  have hZ_drop : rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) =
      rvHc S.dist (S.Z_sub C1') (S.Z_sub Tset) := by
    have h1 : rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) ≤
        rvHc S.dist (S.Z_sub C1') (S.Z_sub Tset) :=
      rvHc_cond_comp_le S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) (fun t => t.2.2)
    have h2 : rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_all ω, S.Z_sub Tset ω)) ≤
        rvHc S.dist (S.Z_sub C1') (fun ω => (S.W_sub C1' ω, S.K_T Tset ω)) :=
      rvHc_cond_comp_le S.dist (S.Z_sub C1') (fun ω => (S.W_all ω, S.Z_sub Tset ω))
        (fun t => (fun i : C1' => t.1 i.1, (fun i : Tset => t.1 i.1, t.2)))
    have h3 := rvHc_Z_sub_drop_W S C1' Tset
    linarith
  linarith

/-- Corollary of Step 1: averaging over `C'₁` (of size `V₀ - r ≥ 1`) picks `t ∈ C'₁` with
    `H(Z_t | Z_T) ≥ B_r^{xy}(x, y) * L * log₂ q`. -/
lemma lem_unimodular_single_user_lb (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (u₁ : Fin U) (Q : Finset (Fin U)) (hQ_card : Q.card = aParam V₀ T) (hu₁Q : u₁ ∉ Q)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u, (C_u u).card = V₀)
    (R₁ : Finset (Fin V)) (hR₁_sub : R₁ ⊆ C_u u₁) (hR₁_card : R₁.card = rParam V₀ T) :
    let Tset : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Q.biUnion (fun u => (C_u u).image (fun v => (u, v)))
    let C1' : Finset (User U V) := (C_u u₁).image (fun v => (u₁, v)) \ Tset
    ∃ t ∈ C1', B_r_xy U U₀ V₀ T S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.Z_rv t) (S.Z_sub Tset) := by
  have ⟨_, _, _, _, _⟩ := hadm
  have ⟨_, hr, _, _, _, _, _, _, _⟩ := admissible_facts hadm
  intro Tset C1'
  have hcb := lem_unimodular_cluster_bound S hadm hval u₁ Q hQ_card hu₁Q C_u hCu R₁ hR₁_sub hR₁_card
  have hsub := rvHc_restrict_subadd S.dist S.Z_rv C1' (S.Z_sub Tset)
  have hC1'_card : C1'.card = V₀ - rParam V₀ T := by
    have h1 : C1' = (C_u u₁ \ R₁).image (fun v => (u₁, v)) := by
      ext ⟨u, v⟩
      simp only [C1', Tset, Finset.mem_sdiff, Finset.mem_image, Finset.mem_union,
        Finset.mem_biUnion, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨v', hv', rfl, rfl⟩, hnot⟩
        refine ⟨v', ⟨hv', fun hvR => hnot (Or.inl ⟨v', hvR, rfl, rfl⟩)⟩, rfl, rfl⟩
      · rintro ⟨v', ⟨hvC, hvR⟩, rfl, rfl⟩
        refine ⟨⟨v', hvC, rfl, rfl⟩, ?_⟩
        rintro (⟨v'', hv'', _, rfl⟩ | ⟨u', hu'Q, _, _, heq, _⟩)
        · exact hvR hv''
        · exact hu₁Q (heq ▸ hu'Q)
    rw [h1, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hR₁_sub, hCu u₁, hR₁_card]
  have hC1'_ne : C1'.Nonempty := Finset.card_pos.mp (by rw [hC1'_card]; omega)
  have hVr_pos : (0 : ℝ) < ((V₀ - rParam V₀ T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra hno; push Not at hno
  have hlt := Finset.sum_lt_sum_of_nonempty hC1'_ne hno
  rw [Finset.sum_const, nsmul_eq_mul, hC1'_card] at hlt
  unfold B_r_xy at hlt
  have hcancel : ((V₀ - rParam V₀ T : ℕ) : ℝ) *
      (((1 + ((U - 1 : ℕ) : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate)) /
        ((V₀ - rParam V₀ T : ℕ) : ℝ)) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
      (1 + ((U - 1 : ℕ) : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ S.xRate S.yRate)) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    field_simp [ne_of_gt hVr_pos]
  have heq_sub : rvHc S.dist (S.Z_sub C1') (S.Z_sub Tset) =
      rvHc S.dist (restrictRV S.Z_rv C1') (S.Z_sub Tset) := rfl
  linarith

end UnimodularStep1

section UnimodularPart1And2

variable {U U₀ V V₀ T : ℕ}

/-- **Phase 1 of two-phase greedy chaining**: For any `m ≤ tau_r V₀ T`, there exists a user subset
    `J` of size `m` lying inside `{u | u.1 < a + 1}` with at most `r + 1 ≤ V₀` users per relay
    (`r + 1` in relays `< m / (r + 1)`, `m % (r + 1)` in relay `m / (r + 1)`, `0` in relays `> m / (r + 1)`)
    such that `H(Z_J) ≥ m * B_r^{xy}(x, y) * L * log₂ q`. -/
lemma lem_unimodular_phase1 (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) :
    ∀ m ≤ tauR V₀ T,
      ∃ J : Finset (User U V),
        J.card = m ∧
        (∀ i ∈ J, i.1.1 < aParam V₀ T + 1) ∧
        (∀ u : Fin U, (Finset.univ.filter fun v : Fin V => (u, v) ∈ J).card =
          if u.1 < m / (rParam V₀ T + 1) then rParam V₀ T + 1
          else if u.1 = m / (rParam V₀ T + 1) then m % (rParam V₀ T + 1)
          else 0) ∧
        (m : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvH S.dist (S.Z_sub J) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, hhU, _, _, _, _⟩ := admissible_facts hadm
  set a := aParam V₀ T
  set r := rParam V₀ T
  intro m hm
  induction m with
  | zero =>
    refine ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _), fun u => by simp, ?_⟩
    simp only [Nat.cast_zero, zero_mul]; exact rvH_nonneg S.dist _
  | succ m ih =>
    obtain ⟨J, hJcard, hJrel, hJcnt, hJH⟩ := ih (by omega)
    set q := m / (r + 1)
    set s := m % (r + 1)
    have hq_lt : q < a + 1 := by
      have hm_lt : m < (a + 1) * (r + 1) := by unfold tauR at hm; dsimp [a, r] at *; omega
      have hcomm : (a + 1) * (r + 1) = (r + 1) * (a + 1) := mul_comm _ _
      exact Nat.div_lt_of_lt_mul (by omega)
    have hs_le : s ≤ r := by
      have := Nat.mod_lt m (Nat.succ_pos r)
      change m % (r + 1) < r + 1 at this
      dsimp only [s]; omega
    let u₁ : Fin U := ⟨q, by dsimp [a] at *; omega⟩
    -- Pick a-subset Q avoiding u₁ and containing all relays < q!
    let Q_prev : Finset (Fin U) := Finset.univ.filter fun u : Fin U => u.1 < q
    have hq_leU : q ≤ U := by dsimp [a] at ha hq_lt; omega
    have hQprev_card : Q_prev.card = q := by
      have heq : Q_prev = Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < q := by ext u; simp [Q_prev]
      rw [heq, card_fin_range_filter 0 q (Nat.zero_le q) hq_leU]; exact Nat.sub_zero q
    let Q_extra_pool : Finset (Fin U) := Finset.univ.filter fun u : Fin U => q < u.1
    have hQpool_card : Q_extra_pool.card = U - (q + 1) := by
      have heq : Q_extra_pool = Finset.univ.filter fun u : Fin U => q + 1 ≤ u.1 ∧ u.1 < U := by
        ext u; simp only [Q_extra_pool, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq, card_fin_range_filter (q + 1) U (by dsimp [a] at *; omega) le_rfl]
    have hneed : a - q ≤ Q_extra_pool.card := by
      rw [hQpool_card, Nat.sub_add_eq, Nat.sub_right_comm]
      have haU : a ≤ U - 1 := Nat.le_sub_one_of_lt
        (Nat.lt_of_le_of_lt ha (Nat.lt_of_le_of_lt (Nat.sub_le U₀ 2) hUU0))
      exact Nat.sub_le_sub_right haU q
    obtain ⟨Q_ex, hQex_sub, hQex_card⟩ := Finset.exists_subset_card_eq hneed
    let Q := Q_prev ∪ Q_ex
    have hQdisj : Disjoint Q_prev Q_ex := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp (hQex_sub h2)).2; omega
    have hQ_card : Q.card = a := by rw [Finset.card_union_of_disjoint hQdisj, hQprev_card, hQex_card]; omega
    have hu₁Q : u₁ ∉ Q := by
      rw [Finset.mem_union]; rintro (h1 | h2)
      · have := (Finset.mem_filter.mp h1).2; simp [u₁] at this
      · have := (Finset.mem_filter.mp (hQex_sub h2)).2; simp [u₁] at this
    -- Extend J ∩ M_u to a V₀-subset C_u u for each u, and J ∩ M_{u₁} to an r-subset R₁ ⊆ C_u u₁!
    let J_u : Fin U → Finset (Fin V) := fun u => Finset.univ.filter fun v : Fin V => (u, v) ∈ J
    have hJu_le_V0 : ∀ u, (J_u u).card ≤ V₀ := fun u => by
      have hcnt := hJcnt u
      change (J_u u).card = _ at hcnt
      split_ifs at hcnt <;> dsimp [r] at * <;> omega
    have hex_Cu : ∀ u : Fin U, ∃ Cu : Finset (Fin V), J_u u ⊆ Cu ∧ Cu.card = V₀ := fun u => by
      have hrem : V₀ - (J_u u).card ≤ (Finset.univ \ J_u u : Finset (Fin V)).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have := hJu_le_V0 u; omega
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint (J_u u) E := Disjoint.mono_right hEsub disjoint_sdiff_self_right
      exact ⟨J_u u ∪ E, Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hdisj, hEcard]; have := hJu_le_V0 u; omega⟩
    choose C_u hJu_sub hCu using hex_Cu
    -- Extend J_u u₁ (size s ≤ r) to R₁ ⊆ C_u u₁ of size r!
    have hJu1_card : (J_u u₁).card = s := by
      have := hJcnt u₁; simp only [u₁, lt_irrefl, ↓reduceIte] at this; exact this
    have hR1_rem : r - s ≤ (C_u u₁ \ J_u u₁).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hJu_sub u₁), hCu u₁, hJu1_card]; dsimp [r] at *; omega
    obtain ⟨E1, hE1sub, hE1card⟩ := Finset.exists_subset_card_eq hR1_rem
    let R₁ := J_u u₁ ∪ E1
    have hR1_disj : Disjoint (J_u u₁) E1 := Disjoint.mono_right hE1sub disjoint_sdiff_self_right
    have hR1_sub : R₁ ⊆ C_u u₁ := Finset.union_subset (hJu_sub u₁) (hE1sub.trans Finset.sdiff_subset)
    have hR1_card : R₁.card = r := by rw [Finset.card_union_of_disjoint hR1_disj, hJu1_card, hE1card]; omega
    -- Tset contains J!
    let Tset : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Q.biUnion (fun u => (C_u u).image (fun v => (u, v)))
    have hJ_sub_T : J ⊆ Tset := by
      intro ⟨u, v⟩ huv
      have hcnt := hJcnt u
      have hv_in : v ∈ J_u u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      have hpos : 0 < (J_u u).card := Finset.card_pos.mpr ⟨v, hv_in⟩
      by_cases hlt : u.1 < q
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩),
           Finset.mem_image.mpr ⟨v, hJu_sub u hv_in, rfl⟩⟩)
      · by_cases heq : u.1 = q
        · have hu_eq : u = u₁ := Fin.ext heq; subst hu_eq
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv_in, rfl⟩)
        · change (J_u u).card = _ at hcnt; simp only [hlt, heq, ↓reduceIte] at hcnt; omega
    -- Apply Step 1!
    obtain ⟨tStar, htStar, ht_lb⟩ :=
      lem_unimodular_single_user_lb S hadm hval u₁ Q hQ_card hu₁Q C_u hCu R₁ hR1_sub hR1_card
    have ht_notT : tStar ∉ Tset := (Finset.mem_sdiff.mp htStar).2
    have ht_notJ : tStar ∉ J := fun h => ht_notT (hJ_sub_T h)
    have ht_rel : tStar.1 = u₁ := by
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp htStar).1 with ⟨v, _, hv⟩
      exact (Prod.mk.inj hv.symm).1
    -- Conditioning reduces entropy: H(Z_{tStar} | Z_J) ≥ H(Z_{tStar} | Z_{Tset})
    have hcond : rvHc S.dist (S.Z_rv tStar) (S.Z_sub Tset) ≤ rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
      let projJ : (∀ i : Tset, S.ZType i.1) → (∀ i : J, S.ZType i.1) := fun z i => z ⟨i.1, hJ_sub_T i.2⟩
      exact rvHc_cond_comp_le S.dist (S.Z_rv tStar) (S.Z_sub Tset) projJ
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
    refine ⟨insert tStar J, by rw [Finset.card_insert_of_notMem ht_notJ, hJcard], ?_, ?_, ?_⟩
    · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hJ'
      · rw [ht_rel]; exact hq_lt
      · exact hJrel i hJ'
    · intro u
      have hdiv_step : ((m + 1) / (r + 1) = if s = r then q + 1 else q) ∧
          ((m + 1) % (r + 1) = if s = r then 0 else s + 1) := by
        have hdm := Nat.div_add_mod m (r + 1)
        by_cases hsr : s = r
        · rw [ite_eq_left hsr, ite_eq_left hsr]
          have hm1 : m + 1 = (q + 1) * (r + 1) := by
            have hdm' : (r + 1) * q + s = m := hdm
            rw [hsr] at hdm'; ring_nf at hdm' ⊢; omega
          exact ⟨by rw [hm1, Nat.mul_div_cancel _ (Nat.succ_pos r)],
                 by rw [hm1, Nat.mul_mod_left]⟩
        · rw [ite_eq_right hsr, ite_eq_right hsr]
          have hm1 : m + 1 = (r + 1) * q + (s + 1) := by
            have hdm' : (r + 1) * q + s = m := hdm; omega
          have hs1 : s + 1 < r + 1 := by omega
          exact ⟨by rw [hm1, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt hs1, add_zero],
                 by rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1]⟩
      by_cases hu : u = u₁
      · subst hu
        have hfilt : (Finset.univ.filter fun v : Fin V => (u₁, v) ∈ insert tStar J) =
            insert tStar.2 (J_u u₁) := by
          ext v; simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro (h | h)
            · left; exact (Prod.mk.inj h).2
            · right; exact h
          · rintro (rfl | h)
            · left; exact Prod.ext ht_rel.symm rfl
            · right; exact h
        have hv_not : tStar.2 ∉ J_u u₁ := fun h => ht_notJ (by
          have := (Finset.mem_filter.mp h).2; rwa [← ht_rel, Prod.mk.eta] at this)
        rw [hfilt, Finset.card_insert_of_notMem hv_not, hJu1_card, hdiv_step.1, hdiv_step.2]
        by_cases hsr : s = r <;> simp [u₁, hsr]
      · have hfilt : (Finset.univ.filter fun v : Fin V => (u, v) ∈ insert tStar J) = J_u u := by
          ext v; simp only [J_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => h.resolve_left (fun heq => hu ((Prod.mk.inj heq).1.trans ht_rel)), Or.inr⟩
        rw [hfilt, hJcnt u, hdiv_step.1, hdiv_step.2]
        have hu_ne : u.1 ≠ q := fun h => hu (Fin.ext h)
        by_cases hsr : s = r
        · simp only [hsr, hu_ne, ↓reduceIte]
          by_cases hlt : u.1 < q
          · have h1 : u.1 < q + 1 := by omega
            simp [hlt, h1]
          · have h1 : ¬ u.1 < q + 1 := by omega
            by_cases h2 : u.1 = q + 1 <;> simp [hlt, hu_ne, h1, h2]
        · simp only [hsr, hu_ne, ↓reduceIte]
    · push_cast; linarith

/-- **Theorem 3, Part 1 & Part 2a (Finite-scheme bounds for Eqs. 18 & 20)**:
    For every valid scheme `S`:
    1. `R_Z ≥ B_r^{xy}(x, y)`
    2. `R_Σ ≥ U + τ_r * B_r^{xy}(x, y) + (T - τ_r)`
    3. `R_Σ ≥ U + τ_r * B_r^{xy}(x, y) + (T - τ_r) * max(1 + δ/k, (d + 1 - ε)/k)`
       (where `ε = (UV - T)(R_{X_1} - 1)` and `δ = (1 - ε)_+`). -/
theorem scheme_unimodular_xy_bounds (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) :
    let eps : ℝ := ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1)
    let δ : ℝ := posPart (1 - eps)
    let k : ℝ := (kParam U₀ V₀ T : ℝ)
    let d : ℝ := (dParam U V : ℝ)
    B_r_xy U U₀ V₀ T S.xRate S.yRate ≤ S.R_Z ∧
    (U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate + ((T - tauR V₀ T : ℕ) : ℝ) ≤
      S.R_Sigma ∧
    (U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
        ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + δ / k) ((d + 1 - eps) / k) ≤
      S.R_Sigma := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, hhU, hL0, _, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  intro eps δ k d
  have hLpos := S.L_log2_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by rw [← hL0]; omega)
  -- 1. R_Z ≥ B_r^{xy}(x, y) directly from Step 1 on standard u₁ = 0, Q = {1..a}!
  have hRZ_lb : B_r_xy U U₀ V₀ T S.xRate S.yRate ≤ S.R_Z := by
    let u₁ : Fin U := ⟨0, by omega⟩
    let Q : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 1 ≤ u.1 ∧ u.1 < aParam V₀ T + 1
    have hQ_card : Q.card = aParam V₀ T := by
      rw [card_fin_range_filter 1 (aParam V₀ T + 1) (by omega) (by omega)]; omega
    have hu₁Q : u₁ ∉ Q := by simp [Q, u₁]
    let Av : Finset (Fin V) := Finset.univ.filter fun v : Fin V => 0 ≤ v.1 ∧ v.1 < V₀
    have hAv_card : Av.card = V₀ := by rw [card_fin_range_filter 0 V₀ (by omega) (by omega)]; omega
    let R₁ : Finset (Fin V) := Finset.univ.filter fun v : Fin V => 0 ≤ v.1 ∧ v.1 < rParam V₀ T
    have hR₁_card : R₁.card = rParam V₀ T := by rw [card_fin_range_filter 0 (rParam V₀ T) (by omega) (by omega)]; omega
    have hR₁_sub : R₁ ⊆ Av := fun v hv => by
      simp only [R₁, Av, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
    obtain ⟨tStar, _, ht_lb⟩ :=
      lem_unimodular_single_user_lb S hadm hval u₁ Q hQ_card hu₁Q (fun _ => Av) (fun _ => hAv_card)
        R₁ hR₁_sub hR₁_card
    let T0 : Finset (User U V) :=
      R₁.image (fun v => (u₁, v)) ∪ Q.biUnion (fun u => Av.image (fun v => (u, v)))
    have hub := S.rvHc_Z_le_R_Z tStar (S.Z_sub T0)
    nlinarith
  -- 2 & 3. Phase 1 produces J₀ of size tau_r inside {u | u.1 < a + 1} with ≤ V₀ users per relay
  obtain ⟨J₀, hJ0_card, hJ0_rel, hJ0_cnt, hJ0_H⟩ := lem_unimodular_phase1 S hadm hval (tauR V₀ T) le_rfl
  -- Embed J₀ into a U₀-cluster decoding set F = B₀ × C_u!
  let B₀ : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < U₀
  have hB₀_card : B₀.card = U₀ := by rw [card_fin_range_filter 0 U₀ (by omega) (by omega)]; omega
  let J0_u : Fin U → Finset (Fin V) := fun u => Finset.univ.filter fun v : Fin V => (u, v) ∈ J₀
  have hJ0u_le : ∀ u, (J0_u u).card ≤ V₀ := fun u => by
    have hcnt := hJ0_cnt u
    change (J0_u u).card = _ at hcnt
    have hmod : tauR V₀ T % (rParam V₀ T + 1) < rParam V₀ T + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    split_ifs at hcnt <;> omega
  have hex_Cu : ∀ u : Fin U, ∃ Cu : Finset (Fin V), J0_u u ⊆ Cu ∧ Cu.card = V₀ := fun u => by
    have hrem : V₀ - (J0_u u).card ≤ (Finset.univ \ J0_u u : Finset (Fin V)).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := hJ0u_le u; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
    exact ⟨J0_u u ∪ E, Finset.subset_union_left,
      by rw [Finset.card_union_of_disjoint (Disjoint.mono_right hEsub disjoint_sdiff_self_right), hEcard]
         have := hJ0u_le u; omega⟩
  choose C_u hJ0u_sub hCu using hex_Cu
  let F := decodingSet B₀ C_u
  have hJ0_F : J₀ ⊆ F := fun ⟨u, v⟩ huv => by
    have hu := hJ0_rel (u, v) huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩,
      hJ0u_sub u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)⟩
  have hFcard : F.card = U₀ * V₀ := by
    have hbi : F = B₀.biUnion (fun u => (C_u u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp only [F, decodingSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hu, hv⟩ => ⟨u, hu, v, hv, rfl, rfl⟩, fun ⟨_, hu, _, hv, rfl, rfl⟩ => ⟨hu, hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hCu]
      rw [Finset.sum_const, smul_eq_mul, hB₀_card]
    · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Helper: given ANY JT ⊆ F of size T, H(Z_Σ | Z_{JT}) ≥ U * L * log₂ q!
  have hfinal_U : ∀ (JT : Finset (User U V)), JT ⊆ F → JT.card = T →
      (U : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist S.ZSigma_rv (S.Z_sub JT) := fun JT hJTF hJTcard => by
    have hne : ∀ u : Fin U, (cluster u \ JT).Nonempty := fun u => by
      have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu u]; simp; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨(u, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩⟩
      intro hmem; exact hv (Finset.mem_filter.mp (hJTF hmem)).2.2
    exact (S.lem_round1_UL_bounds hadm hval (fun _ => Finset.univ) (fun _ => by simp; omega)
      JT (by omega) hne).2.2
  have hZ_split : ∀ (JT : Finset (User U V)),
      rvH S.dist S.ZSigma_rv = rvH S.dist (S.Z_sub JT) + rvHc S.dist S.ZSigma_rv (S.Z_sub JT) := fun JT => by
    have hdet : rvHc S.dist (S.Z_sub JT) S.ZSigma_rv = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ (fun z i => S.keyAssign i.1 z) fun _ => rfl
    unfold rvHc at hdet ⊢
    have hsw := rvH_pair_comm S.dist S.ZSigma_rv (S.Z_sub JT)
    linarith
  have hRS_eq : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
    unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
  -- Phase 2a (unconditional): extend J₀ to JT ⊆ F of size T, each step adds ≥ L * log₂ q!
  have hRS_uncond : (U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
      ((T - tauR V₀ T : ℕ) : ℝ) ≤ S.R_Sigma := by
    have hphase2 : ∀ m ≤ T - tauR V₀ T,
        ∃ J : Finset (User U V), J ⊆ F ∧ J.card = tauR V₀ T + m ∧
          ((tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate + (m : ℝ)) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvH S.dist (S.Z_sub J) := by
      intro m hm
      induction m with
      | zero => exact ⟨J₀, hJ0_F, by rw [hJ0_card, add_zero], by simpa using hJ0_H⟩
      | succ m ih =>
        obtain ⟨J, hJF, hJcard, hJH⟩ := ih (by omega)
        have hlt : J.card < F.card := by
          rw [hJcard, hFcard]
          have h1 : tauR V₀ T ≤ T := Nat.min_le_left _ _
          have h2 : T < U₀ * V₀ := Nat.lt_of_lt_of_le hT (Nat.mul_le_mul_right V₀ (Nat.sub_le U₀ 1))
          omega
        obtain ⟨tStar, htF, ht_notJ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hstep := lem_Zi_given_ZJ_ge_L S hadm hval J (by omega) tStar ht_notJ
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
          rw [hfn_e] at he; unfold rvHc; linarith
        refine ⟨insert tStar J, Finset.insert_subset htF hJF,
          by rw [Finset.card_insert_of_notMem ht_notJ, hJcard]; omega, ?_⟩
        push_cast; linarith
    obtain ⟨JT, hJTF, hJTcard, hJTH⟩ := hphase2 (T - tauR V₀ T) le_rfl
    have hT_eq : tauR V₀ T + (T - tauR V₀ T) = T := Nat.add_sub_of_le (Nat.min_le_left _ _)
    rw [hT_eq] at hJTcard
    have hU_ge := hfinal_U JT hJTF hJTcard
    have hsp := hZ_split JT
    nlinarith
  -- Phase 2b (R_{X_1} slack): each of the T - tauR steps adds ≥ max(1 + δ/k, (d + 1 - eps)/k) * L * log₂ q!
  have hRS_rx1 : (U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
      ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + δ / k) ((d + 1 - eps) / k) ≤ S.R_Sigma := by
    have hphase2 : ∀ m ≤ T - tauR V₀ T,
        ∃ J : Finset (User U V), J ⊆ F ∧ J.card = tauR V₀ T + m ∧
          ((tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T S.xRate S.yRate +
            (m : ℝ) * max (1 + δ / k) ((d + 1 - eps) / k)) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvH S.dist (S.Z_sub J) := by
      intro m hm
      induction m with
      | zero => exact ⟨J₀, hJ0_F, by rw [hJ0_card, add_zero], by simpa using hJ0_H⟩
      | succ m ih =>
        obtain ⟨J, hJF, hJcard, hJH⟩ := ih (by omega)
        have hrem_ge : T - J.card ≤ (F \ J).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJF, hFcard, hJcard]
          have h1 : tauR V₀ T ≤ T := Nat.min_le_left _ _
          have h2 : T < U₀ * V₀ := Nat.lt_of_lt_of_le hT (Nat.mul_le_mul_right V₀ (Nat.sub_le U₀ 1))
          omega
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem_ge
        let Tset := J ∪ E
        have hJE_disj : Disjoint J E := Disjoint.mono_right hEsub disjoint_sdiff_self_right
        have hTsub : Tset ⊆ F := Finset.union_subset hJF (hEsub.trans Finset.sdiff_subset)
        have hTcard : Tset.card = T := by
          rw [Finset.card_union_of_disjoint hJE_disj, hEcard]; omega
        -- Sum bound ∑_{i ∈ F \ Tset} H(Z_i | Z_{Tset}) ≥ max(k + δ, d + 1 - eps) * L * log₂ q
        have hUV := lem_XZF_lb_U_V S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u) Tset hTsub (by omega)
        have hrec := lem_recon_strong S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u) Tset hTsub
        have hcmi := thm_cluster_mi_part1 S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u) Tset hTsub (by omega)
        rw [hTcard] at hrec
        have hsum_le_F : ∑ u ∈ B₀, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
            ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
          have h1 : ∀ u ∈ B₀, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
              ∑ i ∈ (C_u u).image (fun v => (u, v)) \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := fun u _ =>
            rvHc_restrict_subadd S.dist S.Z_rv _ (S.Z_sub Tset)
          have hbi : F \ Tset = B₀.biUnion (fun u => (C_u u).image (fun v => (u, v)) \ Tset) := by
            ext ⟨u, v⟩; simp only [Finset.mem_sdiff, F, decodingSet, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨⟨hu, hv⟩, hnot⟩ => ⟨u, hu, ⟨v, hv, rfl, rfl⟩, hnot⟩,
                   fun ⟨_, hu, ⟨_, hv, rfl, rfl⟩, hnot⟩ => ⟨⟨hu, hv⟩, hnot⟩⟩
          rw [hbi, Finset.sum_biUnion]
          · exact Finset.sum_le_sum h1
          · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
        have hd_lb : d * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Tset ω)) := by
          dsimp only [d, dParam]; push_cast
          rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]
          exact max_le hUV.1 hUV.2
        have hkd_lb : (k + δ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
          let B_rem : Finset (Fin U) := B₀.filter fun u => ∃ v ∈ C_u u, (u, v) ∉ Tset
          have hfull : ∀ u ∈ B₀ \ B_rem, ∀ v ∈ C_u u, (u, v) ∈ Tset := fun u hu v hv => by
            simp only [Finset.mem_sdiff, B_rem, Finset.mem_filter, not_and, not_exists, Classical.not_not] at hu
            exact hu.2 hu.1 v hv
          have hne : ∀ u : Fin U, (cluster u \ Tset).Nonempty := fun u => by
            have hlt : (C_u u).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu u]; simp; omega
            obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            refine ⟨(u, v), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩⟩
            intro hmem; exact hv (Finset.mem_filter.mp (hTsub hmem)).2.2
          let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B₀
          have hsum := lem_round2_residual_sum S hadm hval B₀ hB₀_card C_u (fun u _ => hCu u)
            Tset hTcard hne B_rem (Finset.filter_subset _ _) hfull
          let P : AdmissiblePattern U U₀ V V₀ :=
            { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
              B := B₀, hB := by omega
              C_u := C_u, hC_sub := fun _ _ => Finset.subset_univ _, hC_card := fun u _ => by rw [hCu u]
              D := B₀, hD_sub := Finset.Subset.refl _, hD_card := by omega }
          have hPA : P.A_set = A_B := by ext ⟨u, v⟩; simp [AdmissiblePattern.A_set, P, A_B]
          have hterm : ∀ u ∈ B_rem,
              (((C_u u).image (fun v => (u, v)) \ Tset).card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
                rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => ((fun i => S.X1_rv i ω), S.K_T Tset ω)) ≤
              rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) := fun u hu => by
            have h := lem_cluster_key_given_ZT_ge S hadm hval P u (Finset.mem_filter.mp hu).1 Tset (by omega)
            rwa [hPA] at h
          have hsum_ge := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_ge
          have hnat : ∑ u ∈ B_rem, ((C_u u).image (fun v => (u, v)) \ Tset).card = kParam U₀ V₀ T := by
            have hbi : F \ Tset = B_rem.biUnion (fun u => (C_u u).image (fun v => (u, v)) \ Tset) := by
              ext ⟨u, v⟩; simp only [Finset.mem_sdiff, F, decodingSet, B_rem, Finset.mem_biUnion,
                Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
              exact ⟨fun ⟨⟨hu, hv⟩, hnot⟩ => ⟨u, ⟨hu, ⟨v, hv, hnot⟩⟩, ⟨v, hv, rfl, rfl⟩, hnot⟩,
                     fun ⟨_, ⟨hu, _⟩, ⟨_, hv, rfl, rfl⟩, hnot⟩ => ⟨⟨hu, hv⟩, hnot⟩⟩
            rw [← Finset.card_biUnion]
            · rw [← hbi, Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hFcard, hTcard]; rfl
            · intro u₁ _ u₂ _ hne'; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro x hx1 hx2
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx1).1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx2).1 with ⟨_, _, heq⟩
              exact hne' (Prod.mk.inj heq).1.symm
          have hcard_sum : (∑ u ∈ B_rem, (((C_u u).image (fun v => (u, v)) \ Tset).card : ℝ)) = k := by
            rw [← Nat.cast_sum, hnat]
          rw [hcard_sum] at hsum_ge
          have hsub_sum : ∑ u ∈ B_rem, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) ≤
              ∑ u ∈ B₀, rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)) \ Tset)) (S.Z_sub Tset) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => rvHc_nonneg _ _ _
          linarith
        have hsum_lb : max (k + δ) (d + 1 - eps) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            ∑ i ∈ F \ Tset, rvHc S.dist (S.Z_rv i) (S.Z_sub Tset) := by
          rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]
          exact max_le hkd_lb (by linarith)
        have hFT_card : (F \ Tset).card = kParam U₀ V₀ T := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hFcard, hTcard]; rfl
        have hFT_ne : (F \ Tset).Nonempty := Finset.card_pos.mp (by rw [hFT_card, ← hL0]; omega)
        have hmax_eq : max (1 + δ / k) ((d + 1 - eps) / k) = max (k + δ) (d + 1 - eps) / k := by
          rw [show 1 + δ / k = (k + δ) / k by field_simp [ne_of_gt hk_pos]]
          exact le_antisymm
            (max_le (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hk_pos))
              (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hk_pos)))
            ((div_le_iff₀ hk_pos).mpr (max_le
              ((div_le_iff₀ hk_pos).mp (le_max_left _ _))
              ((div_le_iff₀ hk_pos).mp (le_max_right _ _))))
        have hex : ∃ t ∈ F \ Tset,
            max (1 + δ / k) ((d + 1 - eps) / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
              rvHc S.dist (S.Z_rv t) (S.Z_sub Tset) := by
          by_contra hno; push Not at hno
          have hlt := Finset.sum_lt_sum_of_nonempty hFT_ne hno
          rw [Finset.sum_const, nsmul_eq_mul, hFT_card, hmax_eq] at hlt
          have hcancel : k * ((max (k + δ) (d + 1 - eps) / k) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
              max (k + δ) (d + 1 - eps) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
            field_simp [ne_of_gt hk_pos]
          linarith
        obtain ⟨tStar, htStar, ht_lb⟩ := hex
        have htF : tStar ∈ F := (Finset.mem_sdiff.mp htStar).1
        have ht_notJ : tStar ∉ J := fun h => (Finset.mem_sdiff.mp htStar).2 (Finset.mem_union_left E h)
        have hcond : rvHc S.dist (S.Z_rv tStar) (S.Z_sub Tset) ≤ rvHc S.dist (S.Z_rv tStar) (S.Z_sub J) := by
          let projJ : (∀ i : Tset, S.ZType i.1) → (∀ i : J, S.ZType i.1) := fun z i => z ⟨i.1, Finset.mem_union_left E i.2⟩
          exact rvHc_cond_comp_le S.dist (S.Z_rv tStar) (S.Z_sub Tset) projJ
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
          rw [hfn_e] at he; unfold rvHc; linarith
        refine ⟨insert tStar J, Finset.insert_subset htF hJF,
          by rw [Finset.card_insert_of_notMem ht_notJ, hJcard]; omega, ?_⟩
        push_cast; linarith
    obtain ⟨JT, hJTF, hJTcard, hJTH⟩ := hphase2 (T - tauR V₀ T) le_rfl
    have hT_eq : tauR V₀ T + (T - tauR V₀ T) = T := Nat.add_sub_of_le (Nat.min_le_left _ _)
    rw [hT_eq] at hJTcard
    have hU_ge := hfinal_U JT hJTF hJTcard
    have hsp := hZ_split JT
    nlinarith
  exact ⟨hRZ_lb, hRS_uncond, hRS_rx1⟩

/-- **Theorem 3, Part 1 (Arbitrary `R_{X_1}, R_{Y_1} ≥ 1` on `R_star`, Eqs. 18–19)**
    and **Part 2a (Upgraded `R_Σ` on `R_star ∩ {R_{X_1} = 1}`, Eq. 20)**. -/
theorem thm_unimodular_xy_part1 (hadm : Admissible U U₀ V V₀ T)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ T) :
    B_r_xy U U₀ V₀ T (p 2) (p 3) ≤ p 4 ∧
    (U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T (p 2) (p 3) + ((T - tauR V₀ T : ℕ) : ℝ) ≤ p 5 ∧
    (p 0 = 1 →
      (U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T (p 2) (p 3) +
        ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + 1 / (kParam U₀ V₀ T : ℝ))
          (((dParam U V : ℝ) + 1) / (kParam U₀ V₀ T : ℝ)) ≤ p 5) := by
  have ⟨_, _, _, _, _⟩ := hadm
  have ⟨_, hr, _, hh, _, hL0, _, hLr_pos, hLr_le_L0⟩ := admissible_facts hadm
  have hVr_pos : (0 : ℝ) < ((V₀ - rParam V₀ T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (kParam U₀ V₀ T : ℝ) := Nat.cast_pos.mpr (by rw [← hL0]; omega)
  have hcont_B : Continuous (fun q : Fin 6 → ℝ => B_r_xy U U₀ V₀ T (q 2) (q 3)) := by
    unfold B_r_xy posPart yEff
    have hV2 : Continuous (fun q : Fin 6 → ℝ => (V₀ : ℝ) * q 2) := continuous_const.mul (continuous_apply 2)
    exact (continuous_const.add (continuous_const.mul (continuous_const.max
      (continuous_const.sub (continuous_const.mul ((continuous_apply 3).min hV2)))))).div_const _
  have hanti_B : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) →
      B_r_xy U U₀ V₀ T (q 2) (q 3) ≤ B_r_xy U U₀ V₀ T (q' 2) (q' 3) := fun q' q h => by
    unfold B_r_xy posPart yEff
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max_left 0 ?_) (Nat.cast_nonneg _))) (le_of_lt hVr_pos)
    have hm : min (q' 3) ((V₀ : ℝ) * q' 2) ≤ min (q 3) ((V₀ : ℝ) * q 2) :=
      min_le_min (h 3) (mul_le_mul_of_nonneg_left (h 2) (Nat.cast_nonneg _))
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (hParam U₀ V₀ T - 1))
    linarith
  have h1 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 4 - B_r_xy U U₀ V₀ T (q 2) (q 3))
    ((continuous_apply 4).sub hcont_B)
    (fun q' q h => by linarith [h 4, hanti_B q' q h])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_unimodular_xy_bounds S hadm hval).1; dsimp [Scheme.rateTuple] at *; linarith) p hp
  have h2 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 5 - ((U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T (q 2) (q 3) + ((T - tauR V₀ T : ℕ) : ℝ)))
    ((continuous_apply 5).sub ((continuous_const.add (continuous_const.mul hcont_B)).add continuous_const))
    (fun q' q h => by
      have hm := mul_le_mul_of_nonneg_left (hanti_B q' q h) (Nat.cast_nonneg (α := ℝ) (tauR V₀ T))
      linarith [h 5])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_unimodular_xy_bounds S hadm hval).2.1; dsimp [Scheme.rateTuple] at *; linarith) p hp
  refine ⟨by linarith, by linarith, fun hRX => ?_⟩
  let epsFn : (Fin 6 → ℝ) → ℝ := fun q => ((U * V - T : ℕ) : ℝ) * (q 0 - 1)
  let δFn : (Fin 6 → ℝ) → ℝ := fun q => posPart (1 - epsFn q)
  have h3 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 5 - ((U : ℝ) + (tauR V₀ T : ℝ) * B_r_xy U U₀ V₀ T (q 2) (q 3) +
      ((T - tauR V₀ T : ℕ) : ℝ) * max (1 + δFn q / (kParam U₀ V₀ T : ℝ))
        (((dParam U V : ℝ) + 1 - epsFn q) / (kParam U₀ V₀ T : ℝ))))
    (by
      have hcont_eps : Continuous epsFn := continuous_const.mul ((continuous_apply 0).sub continuous_const)
      have hcont_δ : Continuous δFn := continuous_const.max (continuous_const.sub hcont_eps)
      exact (continuous_apply 5).sub ((continuous_const.add (continuous_const.mul hcont_B)).add
        (continuous_const.mul ((continuous_const.add (hcont_δ.div_const _)).max
          (((continuous_const.sub hcont_eps)).div_const _)))))
    (fun q' q h => by
      have hme : epsFn q' ≤ epsFn q := mul_le_mul_of_nonneg_left (by linarith [h 0]) (Nat.cast_nonneg _)
      have hmd : δFn q ≤ δFn q' := max_le_max_left 0 (by linarith)
      have hm1 : 1 + δFn q / (kParam U₀ V₀ T : ℝ) ≤ 1 + δFn q' / (kParam U₀ V₀ T : ℝ) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hmd (le_of_lt hk_pos))
      have hm2 : ((dParam U V : ℝ) + 1 - epsFn q) / (kParam U₀ V₀ T : ℝ) ≤
          ((dParam U V : ℝ) + 1 - epsFn q') / (kParam U₀ V₀ T : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
      have hm3 := mul_le_mul_of_nonneg_left (max_le_max hm1 hm2) (Nat.cast_nonneg (α := ℝ) (T - tauR V₀ T))
      have hmB := mul_le_mul_of_nonneg_left (hanti_B q' q h) (Nat.cast_nonneg (α := ℝ) (tauR V₀ T))
      linarith [h 5])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_unimodular_xy_bounds S hadm hval).2.2; dsimp [Scheme.rateTuple, epsFn, δFn] at *; linarith) p hp
  have heps0 : epsFn p = 0 := by simp [epsFn, hRX]
  have hδ1 : δFn p = 1 := by simp [δFn, heps0, posPart]
  rw [heps0, hδ1, sub_zero] at h3
  linarith

/-- **Theorem 3, Part 1 (Pareto segment simplification, Eq. 19)**:
    Along `(h - 1) * y + (V₀ - r) * x = 1` with `k * x ≥ 1` (which holds on `R_star`),
    `B_r^{xy}(x, y) = 1 / (V₀ - r) + (U - 1) * x = 1 / (V₀ - r) + (U - 1) / (V₀ - r) * (1 - (h - 1) * y)`. -/
theorem pareto_B_r_xy (hadm : Admissible U U₀ V V₀ T) {x y : ℝ}
    (hkx : 1 ≤ (kParam U₀ V₀ T : ℝ) * x)
    (hseg : ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y + ((V₀ - rParam V₀ T : ℕ) : ℝ) * x = 1) :
    B_r_xy U U₀ V₀ T x y =
      1 / ((V₀ - rParam V₀ T : ℕ) : ℝ) + ((U - 1 : ℕ) : ℝ) * x ∧
    1 / ((V₀ - rParam V₀ T : ℕ) : ℝ) + ((U - 1 : ℕ) : ℝ) * x =
      1 / ((V₀ - rParam V₀ T : ℕ) : ℝ) +
        (((U - 1 : ℕ) : ℝ) / ((V₀ - rParam V₀ T : ℕ) : ℝ)) * (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, hL0, _, hLr_pos, _⟩ := admissible_facts hadm
  have hVr_pos : (0 : ℝ) < ((V₀ - rParam V₀ T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh1_pos : (0 : ℝ) < ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Show y ≤ V₀ * x from k * x ≥ 1 and (h - 1) * y + (V₀ - r) * x = 1:
  -- k = (h - 1) * V₀ + (V₀ - r)
  have hk_split : (kParam U₀ V₀ T : ℝ) = ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * (V₀ : ℝ) + ((V₀ - rParam V₀ T : ℕ) : ℝ) := by
    have hnat : kParam U₀ V₀ T = (hParam U₀ V₀ T - 1) * V₀ + (V₀ - rParam V₀ T) := by
      unfold kParam hParam at *
      have : (U₀ - aParam V₀ T - 1) * V₀ + V₀ = (U₀ - aParam V₀ T) * V₀ := by
        calc (U₀ - aParam V₀ T - 1) * V₀ + V₀
            = (U₀ - aParam V₀ T - 1 + 1) * V₀ := (Nat.succ_mul _ _).symm
          _ = (U₀ - aParam V₀ T) * V₀ := by rw [Nat.sub_add_cancel (by omega)]
      have : (U₀ - aParam V₀ T) * V₀ + aParam V₀ T * V₀ = U₀ * V₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    exact_mod_cast hnat
  have hy_le : y ≤ (V₀ : ℝ) * x := by
    have hkx' : 1 ≤ ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * ((V₀ : ℝ) * x) + ((V₀ - rParam V₀ T : ℕ) : ℝ) * x := by
      calc (1 : ℝ) ≤ (kParam U₀ V₀ T : ℝ) * x := hkx
        _ = ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * ((V₀ : ℝ) * x) + ((V₀ - rParam V₀ T : ℕ) : ℝ) * x := by rw [hk_split]; ring
    have h1 : ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y ≤ ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * ((V₀ : ℝ) * x) := by linarith
    exact le_of_mul_le_mul_left h1 hh1_pos
  have hx_nonneg : 0 ≤ x := by
    have hk_pos : (0 : ℝ) < (kParam U₀ V₀ T : ℝ) := Nat.cast_pos.mpr (by rw [← hL0]; omega)
    nlinarith
  have h1sub : 1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y = ((V₀ - rParam V₀ T : ℕ) : ℝ) * x := by linarith
  have hpos : 0 ≤ ((V₀ - rParam V₀ T : ℕ) : ℝ) * x := mul_nonneg (le_of_lt hVr_pos) hx_nonneg
  constructor
  · unfold B_r_xy yEff posPart
    rw [min_eq_left hy_le, h1sub, max_eq_right hpos]
    field_simp [ne_of_gt hVr_pos]
  · rw [h1sub]; field_simp [ne_of_gt hVr_pos]

end UnimodularPart1And2

section HanSplitting

variable {U U₀ V V₀ T : ℕ}

/-- **Han-Splitting Core (Appendix B, Eq. B.1)**:
    For full Round-1 arrivals `A_u = univ`, `B` (`|B| = U₀`), `C_u` (`|C_u u| = V₀`),
    `I_full ⊆ B` (`|I_full| = a`), `T_full = ⋃_{v ∈ I_full} C_v`, and any untouched relay `u ∈ B \ I_full`:
    `H(X_{C_u}^{(2)}(A_B) | X, K_{T_full}) ≥ (V₀ / (V₀ - r)) * (δ - (h - 1) * y)_+ * L * log₂ q`. -/
lemma lem_han_core (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T) (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀)
    (I_full : Finset (Fin U)) (hIfull_sub : I_full ⊆ B) (hIfull_card : I_full.card = aParam V₀ T)
    (u : Fin U) (huB : u ∈ B) (hu_not : u ∉ I_full) :
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B
    let T_full : Finset (User U V) := I_full.biUnion (fun v => (C_u v).image (fun w => (v, w)))
    let δ : ℝ := posPart (1 - ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1))
    ((V₀ : ℝ) / ((V₀ - rParam V₀ T : ℕ) : ℝ)) *
        posPart (δ - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate) *
        ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, _, _, _⟩ := admissible_facts hadm
  intro X A_B T_full δ
  set a := aParam V₀ T
  set r := rParam V₀ T
  set h := hParam U₀ V₀ T
  have hVr_pos : (0 : ℝ) < ((V₀ - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV0_pos : (0 : ℝ) < (V₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos := S.L_log2_pos
  -- Step 1: For EVERY r-subset R_u ⊆ C_u u:
  -- H(X_{C_u}^{(2)} | X, K_{T_full}) ≥ H(X_{R_u}^{(2)} | X, K_{T_full}) + posPart(δ - (h - 1)*y) * L * log₂ q!
  have hper_R : ∀ R_u : Finset (Fin V), R_u ⊆ C_u u → R_u.card = r →
      rvHc S.dist (fun ω (v : R_u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) +
        posPart (δ - ((h - 1 : ℕ) : ℝ) * S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
    intro R_u hRu_sub hRu_card
    let T_u : Finset (User U V) := T_full ∪ R_u.image (fun v => (u, v))
    have hTdisj : Disjoint T_full (R_u.image (fun v => (u, v))) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨v', hv'I, hv'⟩
      rcases Finset.mem_image.mp hv' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hu_not ((Prod.mk.inj heq).1.symm ▸ hv'I)
    have hTu_card : T_u.card = T := by
      rw [Finset.card_union_of_disjoint hTdisj, Finset.card_biUnion]
      · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hsum : ∑ v ∈ I_full, (C_u v).card = a * V₀ := by
          calc _ = ∑ _v ∈ I_full, V₀ := Finset.sum_congr rfl fun v hv => hCu v (hIfull_sub hv)
            _ = _ := by rw [Finset.sum_const, smul_eq_mul, hIfull_card]
        rw [hsum, hRu_card, hdiv]
      · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hne : ∀ v : Fin U, (cluster v \ T_u).Nonempty := fun v => by
      by_cases hvB : v ∈ B
      · have hlt : (C_u v).card < (Finset.univ : Finset (Fin V)).card := by rw [hCu v hvB]; simp; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨(v, w), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, ?_⟩⟩
        rw [Finset.mem_union]; rintro (h1 | h2)
        · rcases Finset.mem_biUnion.mp h1 with ⟨v', _, hv'⟩
          rcases Finset.mem_image.mp hv' with ⟨w', hw', heq⟩
          have h1' := (Prod.mk.inj heq).1; have h2' := (Prod.mk.inj heq).2
          subst h1'; exact hw (h2' ▸ hw')
        · rcases Finset.mem_image.mp h2 with ⟨w', hw', heq⟩
          have h1' := (Prod.mk.inj heq).1; have h2' := (Prod.mk.inj heq).2
          subst h1'; exact hw (h2' ▸ hRu_sub hw')
      · refine ⟨(v, ⟨0, by omega⟩), Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩⟩
        rw [Finset.mem_union]; rintro (h1 | h2)
        · rcases Finset.mem_biUnion.mp h1 with ⟨v', hv'I, hv'⟩
          rcases Finset.mem_image.mp hv' with ⟨_, _, heq⟩
          exact hvB ((Prod.mk.inj heq).1 ▸ hIfull_sub hv'I)
        · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hvB ((Prod.mk.inj heq).1 ▸ huB)
    let B_rem := B \ I_full
    have hBrem_card : B_rem.card = h := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIfull_sub, hB, hIfull_card]; rfl
    have hfull : ∀ v ∈ B \ B_rem, ∀ w ∈ C_u v, (v, w) ∈ T_u := fun v hv w hw => by
      have hvI : v ∈ I_full := by
        have h1 := (Finset.mem_sdiff.mp hv).1; have h2 := (Finset.mem_sdiff.mp hv).2
        simp only [B_rem, Finset.mem_sdiff, not_and, Classical.not_not] at h2; exact h2 h1
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hvI, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩)
    have hsum := lem_round2_residual_sum S hadm hval B hB C_u hCu T_u hTu_card hne B_rem Finset.sdiff_subset hfull
    -- Split off u from B_rem: the other h - 1 relays each have entropy ≤ y * L * log₂ q!
    have hu_rem : u ∈ B_rem := Finset.mem_sdiff.mpr ⟨huB, hu_not⟩
    have hsplit : ∑ v ∈ B_rem, rvHc S.dist (S.Y2_rv v (C_u v) A_B) (fun ω => (X ω, S.K_T T_u ω)) =
        rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T T_u ω)) +
        ∑ v ∈ B_rem.erase u, rvHc S.dist (S.Y2_rv v (C_u v) A_B) (fun ω => (X ω, S.K_T T_u ω)) :=
      (Finset.add_sum_erase _ _ hu_rem).symm
    have hother_ub : ∑ v ∈ B_rem.erase u, rvHc S.dist (S.Y2_rv v (C_u v) A_B) (fun ω => (X ω, S.K_T T_u ω)) ≤
        ((h - 1 : ℕ) : ℝ) * S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      calc _ ≤ ∑ _v ∈ B_rem.erase u, S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
            Finset.sum_le_sum fun v _ => by
              have h1 := rvHc_le_log2_card S.dist (S.Y2_rv v (C_u v) A_B) (fun ω => (X ω, S.K_T T_u ω))
              have h2 : log2 (Fintype.card S.Y2Type : ℝ) = S.yRate * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
                unfold Scheme.yRate; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
              linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu_rem, hBrem_card, mul_assoc]
    have hYu_lb : posPart (δ - ((h - 1 : ℕ) : ℝ) * S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T T_u ω)) := by
      unfold posPart; rw [max_mul_of_nonneg _ _ (le_of_lt hLpos), zero_mul]
      exact max_le (rvHc_nonneg _ _ _) (by linarith)
    -- Conditioning reduces: H(Y_u^{(2)} | X, X_{R_u}^{(2)}, K_{T_full}) ≥ H(Y_u^{(2)} | X, K_{T_u})
    have hcond_le : rvHc S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T T_u ω)) ≤
        rvHc S.dist (S.Y2_rv u (C_u u) A_B)
          (fun ω => ((fun (v : R_u) => S.X2_rv (u, v.1) A_B ω), (X ω, S.K_T T_full ω))) := by
      let proj : ((User U V → S.X1Type) × ((∀ _ : T_u, Fin S.L → S.Fq) × (∀ i : T_u, S.ZType i.1))) →
          ((∀ _ : R_u, S.X2Type) × ((User U V → S.X1Type) ×
            ((∀ _ : T_full, Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1)))) := fun t =>
        (fun v => S.f2 (u, v.1)
          (t.2.1 ⟨(u, v.1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)⟩)
          (t.2.2 ⟨(u, v.1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)⟩) A_B,
         (t.1, (fun i => t.2.1 ⟨i.1, Finset.mem_union_left _ i.2⟩,
                fun i => t.2.2 ⟨i.1, Finset.mem_union_left _ i.2⟩)))
      exact rvHc_cond_comp_le S.dist (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T T_u ω)) proj
    -- Chain rule: H(X_{C_u}^{(2)} | X, K_{T_full}) ≥ H(X_{R_u}^{(2)}, Y_u^{(2)} | X, K_{T_full})
    --   = H(X_{R_u}^{(2)} | X, K_{T_full}) + H(Y_u^{(2)} | X_{R_u}^{(2)}, X, K_{T_full})!
    have hcomp_le : rvHc S.dist (fun ω => ((fun (v : R_u) => S.X2_rv (u, v.1) A_B ω), S.Y2_rv u (C_u u) A_B ω))
        (fun ω => (X ω, S.K_T T_full ω)) ≤
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
      let φ : (∀ _ : C_u u, S.X2Type) → ((∀ _ : R_u, S.X2Type) × S.Y2Type) := fun t =>
        (fun v => t ⟨v.1, hRu_sub v.2⟩, S.g2 u (C_u u) A_B t)
      exact rvHc_comp_le S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) φ (fun ω => (X ω, S.K_T T_full ω))
    have hcr := rvHc_chain_rule S.dist (fun ω (v : R_u) => S.X2_rv (u, v.1) A_B ω)
      (S.Y2_rv u (C_u u) A_B) (fun ω => (X ω, S.K_T T_full ω))
    linarith
  -- Step 2: If r = 0, apply hper_R to R_u = ∅ directly; if r ≥ 1, average over powersetCard r and apply cond_han_inequality!
  by_cases hr0 : r = 0
  · have h0 := hper_R ∅ (Finset.empty_subset _) (by simp [hr0])
    have hnn := rvHc_nonneg S.dist (fun ω (v : (∅ : Finset (Fin V))) => S.X2_rv (u, v.1) A_B ω)
      (fun ω => (X ω, S.K_T T_full ω))
    have hcoeff : ((V₀ : ℝ) / ((V₀ - r : ℕ) : ℝ)) = 1 := by
      rw [hr0, Nat.sub_zero, div_self (ne_of_gt hV0_pos)]
    rw [hcoeff, one_mul]; linarith
  · have hr1 : 1 ≤ r := by omega
    let eC : Fin V₀ ≃ C_u u := ((C_u u).equivFinOfCardEq (hCu u huB)).symm
    let X2_i : Fin V₀ → S.Ω → S.X2Type := fun j ω => S.X2_rv (u, (eC j).1) A_B ω
    have hhan := cond_han_inequality hr1 (le_of_lt hr) S.dist X2_i (fun ω => (X ω, S.K_T T_full ω))
    -- Identify restrictRV X2_i univ with X_{C_u}^{(2)}
    have heq_all : rvHc S.dist (restrictRV X2_i Finset.univ) (fun ω => (X ω, S.K_T T_full ω)) =
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
      let eAll : (∀ _ : (Finset.univ : Finset (Fin V₀)), S.X2Type) ≃ (∀ _ : C_u u, S.X2Type) :=
        { toFun := fun f v => f ⟨eC.symm v, Finset.mem_univ _⟩
          invFun := fun f j => f (eC j.1)
          left_inv := fun f => by funext ⟨j, _⟩; simp
          right_inv := fun f => by funext v; simp }
      have he := rvHc_equiv_left S.dist (restrictRV X2_i Finset.univ) eAll (fun ω => (X ω, S.K_T T_full ω))
      have hfn : (fun ω => eAll (restrictRV X2_i Finset.univ ω)) =
          (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) := by
        funext ω v; simp [eAll, restrictRV, X2_i]
      rw [hfn] at he; exact he.symm
    -- For each R ∈ univ.powersetCard r, restrictRV X2_i R ≡ X_{R_u}^{(2)} where R_u = R.image (fun j => (eC j).1)!
    have hterm : ∀ R ∈ (Finset.univ : Finset (Fin V₀)).powersetCard r,
        rvHc S.dist (restrictRV X2_i R) (fun ω => (X ω, S.K_T T_full ω)) +
          posPart (δ - ((h - 1 : ℕ) : ℝ) * S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
      intro R hR
      have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
      let R_u : Finset (Fin V) := R.image (fun j => (eC j).1)
      have hRu_sub : R_u ⊆ C_u u := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact (eC j).2
      have hRu_card : R_u.card = r := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => eC.injective (Subtype.ext h)), hRcard]
      have heq_R : rvHc S.dist (restrictRV X2_i R) (fun ω => (X ω, S.K_T T_full ω)) =
          rvHc S.dist (fun ω (v : R_u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
        let eR : (∀ _ : R, S.X2Type) ≃ (∀ _ : R_u, S.X2Type) :=
          { toFun := fun f ⟨v, hv⟩ =>
              f ⟨eC.symm ⟨v, hRu_sub hv⟩, by
                rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
                simpa using hj⟩
            invFun := fun f ⟨j, hj⟩ => f ⟨(eC j).1, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
            left_inv := fun f => by funext ⟨j, hj⟩; simp
            right_inv := fun f => by funext ⟨v, hv⟩; simp }
        have he := rvHc_equiv_left S.dist (restrictRV X2_i R) eR (fun ω => (X ω, S.K_T T_full ω))
        have hfn : (fun ω => eR (restrictRV X2_i R ω)) =
            (fun ω (v : R_u) => S.X2_rv (u, v.1) A_B ω) := by
          funext ω ⟨v, hv⟩; simp [eR, restrictRV, X2_i]
        rw [hfn] at he; exact he.symm
      rw [heq_R]; exact hper_R R_u hRu_sub hRu_card
    -- Average hterm over all C(V₀, r) subsets R!
    have hch_pos : (0 : ℝ) < (Nat.choose V₀ r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hr))
    have hsum_ub := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum_ub
    -- Divide by C(V₀, r) and combine with hhan!
    have havg : (1 / (Nat.choose V₀ r : ℝ)) *
          (∑ R ∈ (Finset.univ : Finset (Fin V₀)).powersetCard r,
            rvHc S.dist (restrictRV X2_i R) (fun ω => (X ω, S.K_T T_full ω))) +
        posPart (δ - ((h - 1 : ℕ) : ℝ) * S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ub (inv_nonneg.mpr (le_of_lt hch_pos))
      rw [one_div]
      have h1 : (Nat.choose V₀ r : ℝ)⁻¹ * ((Nat.choose V₀ r : ℝ) *
          (posPart (δ - ((h - 1 : ℕ) : ℝ) * S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)))) =
          posPart (δ - ((h - 1 : ℕ) : ℝ) * S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        field_simp [ne_of_gt hch_pos]
      have h2 : (Nat.choose V₀ r : ℝ)⁻¹ * ((Nat.choose V₀ r : ℝ) *
          rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω))) =
          rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
        field_simp [ne_of_gt hch_pos]
      rw [mul_add, h1, h2] at hmul; linarith
    rw [heq_all] at hhan
    -- (1 - r / V₀) * H(X_{C_u}^{(2)}) ≥ posPart(δ - (h-1)*y) * L * log₂ q!
    have hcoeff : 1 - (r : ℝ) / (V₀ : ℝ) = ((V₀ - r : ℕ) : ℝ) / (V₀ : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hr)]; field_simp [ne_of_gt hV0_pos]
    have hrem : (((V₀ - r : ℕ) : ℝ) / (V₀ : ℝ)) *
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) ≥
        posPart (δ - ((h - 1 : ℕ) : ℝ) * S.yRate) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      rw [← hcoeff]; linarith
    have hmul := mul_le_mul_of_nonneg_left hrem (div_nonneg (le_of_lt hV0_pos) (le_of_lt hVr_pos))
    have hcancel : ((V₀ : ℝ) / ((V₀ - r : ℕ) : ℝ)) * ((((V₀ - r : ℕ) : ℝ) / (V₀ : ℝ)) *
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω))) =
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) := by
      field_simp [ne_of_gt hV0_pos, ne_of_gt hVr_pos]
    rw [hcancel] at hmul; linarith

/-- Helper: Relay-`u` privacy + Han core gives for any untouched `u ∈ B \ I_full`:
    1. `H(Z_{C_u} | Z_{T_full}) ≥ (V₀ + H_han_δ) * L * log₂ q`
    2. `H(X, Z_F | W_M, Z_{T_full}) ≥ (V + H_han_δ) * L * log₂ q`. -/
lemma lem_han_consequences (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid)
    (B : Finset (Fin U)) (hB : B.card = U₀)
    (C_u : Fin U → Finset (Fin V)) (hCu : ∀ u ∈ B, (C_u u).card = V₀)
    (I_full : Finset (Fin U)) (hIfull_sub : I_full ⊆ B) (hIfull_card : I_full.card = aParam V₀ T)
    (u : Fin U) (huB : u ∈ B) (hu_not : u ∉ I_full) :
    let F := decodingSet B C_u
    let X : S.Ω → (User U V → S.X1Type) := fun ω i => S.X1_rv i ω
    let T_full : Finset (User U V) := I_full.biUnion (fun v => (C_u v).image (fun w => (v, w)))
    let δ : ℝ := posPart (1 - ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1))
    let Hh : ℝ := ((V₀ : ℝ) / ((V₀ - rParam V₀ T : ℕ) : ℝ)) *
      posPart (δ - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate)
    ((V₀ : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)))) (S.Z_sub T_full) ∧
    ((V : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub T_full ω)) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, _, _, _⟩ := admissible_facts hadm
  intro F X T_full δ Hh
  have hTfull_card : T_full.card = aParam V₀ T * V₀ := by
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      calc _ = ∑ _v ∈ I_full, V₀ := Finset.sum_congr rfl fun v hv => hCu v (hIfull_sub hv)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, hIfull_card]
    · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hTfull_le : T_full.card ≤ T := by omega
  let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B
  have hcore := lem_han_core S hadm hval B hB C_u hCu I_full hIfull_sub hIfull_card u huB hu_not
  let P : AdmissiblePattern U U₀ V V₀ :=
    { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
      B := B, hB := by omega
      C_u := fun v => if v ∈ B then C_u v else Finset.univ
      hC_sub := fun _ _ => Finset.subset_univ _
      hC_card := fun v hv => by rw [ite_eq_left hv]; exact le_of_eq (hCu v hv).symm
      D := B, hD_sub := Finset.Subset.refl _, hD_card := by omega }
  have hPA : P.A_set = A_B := by ext ⟨v, w⟩; simp [AdmissiblePattern.A_set, P, A_B]
  have hrel := hval.rel_priv P u T_full hTfull_le
  have hdisj : Disjoint (cluster u) T_full := by
    rw [Finset.disjoint_left]; intro i hi hT'
    rcases Finset.mem_image.mp hi with ⟨w, _, rfl⟩
    rcases Finset.mem_biUnion.mp hT' with ⟨v', hv'I, hv'⟩
    rcases Finset.mem_image.mp hv' with ⟨_, _, heq⟩
    exact hu_not ((Prod.mk.inj heq).1.symm ▸ hv'I)
  -- Helper: for any subset S_u ⊆ cluster u, H(X1_{S_u}, X2_{C_u} | W_M, Z_{T_full}) ≥ |S_u| * L log₂ q + H(X2_{C_u} | X, K_{T_full})!
  have hpair_lb : ∀ (Sv : Finset (Fin V)),
      let S_u := Sv.image (fun v => (u, v))
      (Sv.card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) ≤
      rvHc S.dist (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
        (fun ω => (S.W_all ω, S.Z_sub T_full ω)) := by
    intro Sv S_u
    let φ : ((Fin V → S.X1Type) × (∀ _ : (Finset.univ.filter fun w : Fin V => (u, w) ∈ P.A_set), S.X2Type)) →
        ((∀ _ : Sv, S.X1Type) × (∀ _ : C_u u, S.X2Type)) := fun t =>
      (fun v => t.1 v.1, fun v => t.2 ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hPA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩⟩⟩)
    have hdp := rvIc_zero_of_comp_right S.dist S.W_all
      (fun ω => (S.X1_cluster u ω, S.X2_cluster u P.A_set ω)) φ (S.K_T T_full) hrel
    have hfn : (fun ω => φ (S.X1_cluster u ω, S.X2_cluster u P.A_set ω)) =
        (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω))) := by
      funext ω; refine Prod.ext rfl (funext fun v => ?_); simp only [φ, Scheme.X2_cluster, hPA]
    rw [hfn, rvIc_symm] at hdp
    have heq1 := rvHc_eq_of_rvIc_zero S.dist _ S.W_all (S.K_T T_full) hdp
    have heq2 : rvHc S.dist (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
        (fun ω => (S.W_all ω, S.K_T T_full ω)) =
        rvHc S.dist (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
        (fun ω => (S.W_all ω, S.Z_sub T_full ω)) := by
      apply le_antisymm
      · let p1 : ((User U V → Fin S.L → S.Fq) × ((∀ _ : T_full, Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1))) →
            ((User U V → Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1)) := fun t => (t.1, t.2.2)
        exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.K_T T_full ω)) p1
      · let l1 : ((User U V → Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1)) →
            ((User U V → Fin S.L → S.Fq) × ((∀ _ : T_full, Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1))) :=
          fun t => (t.1, (fun i => t.1 i.1, t.2))
        exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_all ω, S.Z_sub T_full ω)) l1
    have hcr := rvHc_chain_rule S.dist (fun ω (v : Sv) => S.X1_rv (u, v.1) ω)
      (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (S.K_T T_full)
    have hX2_le : rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω) (fun ω => (X ω, S.K_T T_full ω)) ≤
        rvHc S.dist (fun ω (v : C_u u) => S.X2_rv (u, v.1) A_B ω)
          (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), S.K_T T_full ω)) := by
      let pX : ((User U V → S.X1Type) × ((∀ _ : T_full, Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1))) →
          ((∀ _ : Sv, S.X1Type) × ((∀ _ : T_full, Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1))) :=
        fun t => (fun v => t.1 (u, v.1), t.2)
      exact rvHc_cond_comp_le S.dist _ (fun ω => (X ω, S.K_T T_full ω)) pX
    -- H(X1_{S_u} | K_{T_full}) ≥ |Sv| * L * log₂ q by single-user injectivity!
    have hX1_ge : (Sv.card : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (fun ω (v : Sv) => S.X1_rv (u, v.1) ω) (S.K_T T_full) := by
      have hcond : rvHc S.dist (fun ω (v : Sv) => S.X1_rv (u, v.1) ω) (fun ω => (S.W_sub T_full ω, S.ZSigma_rv ω)) ≤
          rvHc S.dist (fun ω (v : Sv) => S.X1_rv (u, v.1) ω) (S.K_T T_full) := by
        let pZ : ((∀ _ : T_full, Fin S.L → S.Fq) × S.ZSigmaType) →
            ((∀ _ : T_full, Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1)) :=
          fun t => (t.1, fun i => S.keyAssign i.1 t.2)
        exact rvHc_cond_comp_le S.dist _ (fun ω => (S.W_sub T_full ω, S.ZSigma_rv ω)) pZ
      have hdetW : rvHc S.dist (S.W_sub S_u)
          (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω))) = 0 := by
        have hs := rvHc_restrict_subadd S.dist S.W_rv S_u
          (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω)))
        have h0 : ∑ i ∈ S_u, rvHc S.dist (S.W_rv i)
            (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
          have hinj := S.lem_round1_single_user_inj_ZSigma hadm hval (u, v)
          let pv : ((∀ _ : Sv, S.X1Type) × ((∀ _ : T_full, Fin S.L → S.Fq) × S.ZSigmaType)) →
              (S.ZSigmaType × S.X1Type) := fun t => (t.2.2, t.1 ⟨v, hv⟩)
          have hle := rvHc_cond_comp_le S.dist (S.W_rv (u, v))
            (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω))) pv
          have hfnp : (fun ω => pv ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω))) =
              (fun ω => (S.ZSigma_rv ω, S.X1_rv (u, v) ω)) := rfl
          rw [hfnp] at hle
          linarith [rvHc_nonneg S.dist (S.W_rv (u, v))
            (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω)))]
        have heq : rvHc S.dist (S.W_sub S_u)
            (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω))) =
            rvHc S.dist (restrictRV S.W_rv S_u)
            (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω))) := rfl
        linarith [rvHc_nonneg S.dist (S.W_sub S_u)
          (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), (S.W_sub T_full ω, S.ZSigma_rv ω)))]
      have hc1 := rvHc_chain_rule S.dist (fun ω (v : Sv) => S.X1_rv (u, v.1) ω) (S.W_sub S_u)
        (fun ω => (S.W_sub T_full ω, S.ZSigma_rv ω))
      have hc2 := rvHc_chain_rule S.dist (S.W_sub S_u) (fun ω (v : Sv) => S.X1_rv (u, v.1) ω)
        (fun ω => (S.W_sub T_full ω, S.ZSigma_rv ω))
      have hsw := rvHc_equiv_left S.dist (fun ω => ((fun (v : Sv) => S.X1_rv (u, v.1) ω), S.W_sub S_u ω))
        (Equiv.prodComm _ _) (fun ω => (S.W_sub T_full ω, S.ZSigma_rv ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist (fun ω (v : Sv) => S.X1_rv (u, v.1) ω)
        (fun ω => (S.W_sub S_u ω, (S.W_sub T_full ω, S.ZSigma_rv ω)))
      have hW_ent := S.rvHc_W_sub_given_W_ZSigma S_u T_full
      have hSdisj : Disjoint S_u T_full := hdisj.mono_left (Finset.image_subset_image (Finset.subset_univ _))
      rw [Finset.sdiff_eq_self_of_disjoint hSdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hW_ent
      linarith
    linarith
  -- (1) Sv = C_u u: (X1_{C_u}, X2_{C_u}) is deterministic given (Z_{C_u}, W_M, Z_{T_full})!
  have h1 : ((V₀ : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (S.Z_sub ((C_u u).image (fun v => (u, v)))) (S.Z_sub T_full) := by
    have hp := hpair_lb (C_u u)
    rw [hCu u huB] at hp
    let Cu_set := (C_u u).image (fun v => (u, v))
    let φ : (∀ i : Cu_set, S.ZType i.1) × ((User U V → Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1)) →
        ((∀ _ : C_u u, S.X1Type) × (∀ _ : C_u u, S.X2Type)) := fun t =>
      (fun v => S.f1 (u, v.1) (t.2.1 (u, v.1)) (t.1 ⟨(u, v.1), Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩),
       fun v => S.f2 (u, v.1) (t.2.1 (u, v.1)) (t.1 ⟨(u, v.1), Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩) A_B)
    have hdet : rvHc S.dist (fun ω => ((fun (v : C_u u) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
        (fun ω => (S.Z_sub Cu_set ω, (S.W_all ω, S.Z_sub T_full ω))) = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
    have hc1 := rvHc_chain_rule S.dist (S.Z_sub Cu_set)
      (fun ω => ((fun (v : C_u u) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
      (fun ω => (S.W_all ω, S.Z_sub T_full ω))
    have hc2 := rvHc_chain_rule S.dist
      (fun ω => ((fun (v : C_u u) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
      (S.Z_sub Cu_set) (fun ω => (S.W_all ω, S.Z_sub T_full ω))
    have hsw := rvHc_equiv_left S.dist
      (fun ω => (S.Z_sub Cu_set ω, ((fun (v : C_u u) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω))))
      (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub T_full ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist (S.Z_sub Cu_set)
      (fun ω => (((fun (v : C_u u) => S.X1_rv (u, v.1) ω), (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)),
        (S.W_all ω, S.Z_sub T_full ω)))
    have hdrop := rvHc_Z_sub_drop_W S Cu_set T_full
    linarith
  -- (2) Sv = univ: (X1_{M_u}, X2_{C_u}) is deterministic given (X, Z_F, W_M, Z_{T_full})!
  have h2 : ((V : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
      rvHc S.dist (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub T_full ω)) := by
    have hp := hpair_lb Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hp
    let φ : ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) ×
        ((User U V → Fin S.L → S.Fq) × (∀ i : T_full, S.ZType i.1)) →
        ((∀ _ : (Finset.univ : Finset (Fin V)), S.X1Type) × (∀ _ : C_u u, S.X2Type)) := fun t =>
      (fun v => t.1.1 (u, v.1),
       fun v => S.f2 (u, v.1) (t.2.1 (u, v.1))
         (t.1.2 ⟨(u, v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, v.2⟩⟩) A_B)
    have hdet : rvHc S.dist (fun ω => ((fun (v : (Finset.univ : Finset (Fin V))) => S.X1_rv (u, v.1) ω),
        (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
        (fun ω => ((X ω, S.Z_sub F ω), (S.W_all ω, S.Z_sub T_full ω))) = 0 :=
      rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
    have hc1 := rvHc_chain_rule S.dist (fun ω => (X ω, S.Z_sub F ω))
      (fun ω => ((fun (v : (Finset.univ : Finset (Fin V))) => S.X1_rv (u, v.1) ω),
        (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
      (fun ω => (S.W_all ω, S.Z_sub T_full ω))
    have hc2 := rvHc_chain_rule S.dist
      (fun ω => ((fun (v : (Finset.univ : Finset (Fin V))) => S.X1_rv (u, v.1) ω),
        (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)))
      (fun ω => (X ω, S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub T_full ω))
    have hsw := rvHc_equiv_left S.dist
      (fun ω => ((X ω, S.Z_sub F ω), ((fun (v : (Finset.univ : Finset (Fin V))) => S.X1_rv (u, v.1) ω),
        (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω))))
      (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub T_full ω))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
    have hnn := rvHc_nonneg S.dist (fun ω => (X ω, S.Z_sub F ω))
      (fun ω => (((fun (v : (Finset.univ : Finset (Fin V))) => S.X1_rv (u, v.1) ω),
        (fun (v : C_u u) => S.X2_rv (u, v.1) A_B ω)), (S.W_all ω, S.Z_sub T_full ω)))
    linarith
  exact ⟨h1, h2⟩

/-- Helper: Monotonicity of conditioning on `S.Z_sub` (avoids `whnf` unfolding of `Finset.biUnion`). -/
lemma rvHc_Z_sub_mono_cond (S : Scheme U U₀ V V₀ T) {α : Type*} [Fintype α]
    (X : S.Ω → α) {A B : Finset (User U V)} (hAB : A ⊆ B) :
    rvHc S.dist X (S.Z_sub B) ≤ rvHc S.dist X (S.Z_sub A) := by
  let proj : (∀ i : B, S.ZType i.1) → (∀ i : A, S.ZType i.1) := fun z i => z ⟨i.1, hAB i.2⟩
  have h := rvHc_cond_comp_le S.dist X (S.Z_sub B) proj
  have hfn : (fun ω => proj (S.Z_sub B ω)) = S.Z_sub A := rfl
  rwa [hfn] at h

/-- Helper: Disjoint-union chain rule for `S.Z_sub`. -/
lemma rvH_Z_sub_union_of_disjoint (S : Scheme U U₀ V V₀ T) (A B : Finset (User U V))
    (hdisj : Disjoint A B) :
    rvH S.dist (S.Z_sub (A ∪ B)) = rvH S.dist (S.Z_sub B) + rvHc S.dist (S.Z_sub A) (S.Z_sub B) := by
  let e : (∀ i : (A ∪ B : Finset (User U V)), S.ZType i.1) ≃
      ((∀ i : A, S.ZType i.1) × (∀ i : B, S.ZType i.1)) :=
    { toFun := fun f => (fun i => f ⟨i.1, Finset.mem_union_left _ i.2⟩,
        fun i => f ⟨i.1, Finset.mem_union_right _ i.2⟩)
      invFun := fun p ⟨i, hi⟩ =>
        if h : i ∈ A then p.1 ⟨i, h⟩ else p.2 ⟨i, (Finset.mem_union.mp hi).resolve_left h⟩
      left_inv := fun f => by funext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨z1, z2⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => ?_)
        have hnot : i ∉ A := fun h => Finset.disjoint_left.mp hdisj h hi
        simp [hnot] }
  have he := rvH_equiv S.dist (S.Z_sub (A ∪ B)) e
  have hfn_e : (fun ω => e (S.Z_sub (A ∪ B) ω)) = (fun ω => (S.Z_sub A ω, S.Z_sub B ω)) := rfl
  rw [hfn_e] at he; unfold rvHc; linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 3, Part 2b (Finite-scheme Han-splitting bounds with `R_{X_1}` slack)**. -/
theorem scheme_han_bounds (S : Scheme U U₀ V V₀ T) (hadm : Admissible U U₀ V V₀ T)
    (hval : S.IsValid) :
    let a := aParam V₀ T
    let r := rParam V₀ T
    let h : ℝ := (hParam U₀ V₀ T : ℝ)
    let eps : ℝ := ((U * V - T : ℕ) : ℝ) * (S.R_X1 - 1)
    let eps_full : ℝ := ((U * V - a * V₀ : ℕ) : ℝ) * (S.R_X1 - 1)
    let δ : ℝ := posPart (1 - eps)
    let Hh : ℝ := ((V₀ : ℝ) / ((V₀ - r : ℕ) : ℝ)) * posPart (δ - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate)
    let Dh : ℝ := max (U : ℝ) ((V : ℝ) + Hh)
    max (1 + posPart (δ - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate) / ((V₀ - r : ℕ) : ℝ))
        ((1 + (V : ℝ) + Hh - eps_full) / (h * (V₀ : ℝ))) ≤ S.R_Z ∧
    (a : ℝ) * max ((V₀ : ℝ) + Hh) (max ((V₀ : ℝ) + δ / h) ((1 + Dh - eps_full) / h)) + Dh ≤ S.R_Sigma := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, _, _, _⟩ := admissible_facts hadm
  intro a r h eps eps_full δ Hh Dh
  have hLpos := S.L_log2_pos
  have hV0_pos : (0 : ℝ) < (V₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hVr_pos : (0 : ℝ) < ((V₀ - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Standard B₀ = {u < U₀}, Av = {v < V₀}, F = B₀ × Av
  let B₀ : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < U₀
  let Av : Finset (Fin V) := Finset.univ.filter fun v : Fin V => 0 ≤ v.1 ∧ v.1 < V₀
  let F := decodingSet B₀ (fun _ => Av)
  have hB₀_card : B₀.card = U₀ := by rw [card_fin_range_filter 0 U₀ (by omega) (by omega)]; omega
  have hAv_card : Av.card = V₀ := by rw [card_fin_range_filter 0 V₀ (by omega) (by omega)]; omega
  have hFcard : F.card = U₀ * V₀ := by
    have : F = B₀ ×ˢ Av := by ext ⟨u, v⟩; simp [F, decodingSet]
    rw [this, Finset.card_product, hB₀_card, hAv_card]
  -- Helper: for ANY a-subset I_full ⊆ B₀, letting T_full = I_full × Av:
  -- (a) H(X, Z_F | W_M, Z_{T_full}) ≥ Dh * L * log₂ q
  -- (b) ∑_{u ∈ B₀ \ I_full} H(Z_{C_u} | Z_{T_full}) ≥ h * max(V₀ + Hh, V₀ + δ / h, (1 + Dh - eps_full) / h) * L * log₂ q
  have hIfull_step : ∀ (I_full : Finset (Fin U)), I_full ⊆ B₀ → I_full.card = a →
      let T_full : Finset (User U V) := I_full.biUnion (fun v => Av.image (fun w => (v, w)))
      Dh * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub T_full ω)) ∧
      (∀ u ∈ B₀ \ I_full, ((V₀ : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full)) ∧
      h * max ((V₀ : ℝ) + Hh) (max ((V₀ : ℝ) + δ / h) ((1 + Dh - eps_full) / h)) *
          ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        ∑ u ∈ B₀ \ I_full, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) := by
    intro I_full hIsub hIcard T_full
    have hTsub : T_full ⊆ F := fun ⟨u, v⟩ hmem => by
      rcases Finset.mem_biUnion.mp hmem with ⟨u', hu'I, hu'⟩
      rcases Finset.mem_image.mp hu' with ⟨v', hv', heq⟩; cases heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIsub hu'I, hv'⟩
    have hTcard : T_full.card = a * V₀ := by
      rw [Finset.card_biUnion]
      · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hAv_card]
        rw [Finset.sum_const, smul_eq_mul, hIcard]
      · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hBrem_card : (B₀ \ I_full).card = hParam U₀ V₀ T := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hB₀_card, hIcard]; rfl
    have hBrem_ne : (B₀ \ I_full).Nonempty := Finset.card_pos.mp (by rw [hBrem_card]; omega)
    obtain ⟨u₀, hu₀⟩ := hBrem_ne
    have hcons_all : ∀ u ∈ B₀ \ I_full,
        ((V₀ : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) ∧
        ((V : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub T_full ω)) :=
      fun u hu => lem_han_consequences S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card)
        I_full hIsub hIcard u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
    have hUV := lem_XZF_lb_U_V S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) T_full hTsub (by dsimp [a] at *; omega)
    have hDh : Dh * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub T_full ω)) := by
      dsimp only [Dh]; rw [max_mul_of_nonneg _ _ (le_of_lt hLpos)]
      exact max_le hUV.1 (hcons_all u₀ hu₀).2
    refine ⟨hDh, fun u hu => (hcons_all u hu).1, ?_⟩
    rw [mul_assoc, max_mul_of_nonneg _ _ (le_of_lt hLpos), max_mul_of_nonneg _ _ (le_of_lt hLpos),
      mul_max_of_nonneg _ _ (le_of_lt hh_pos), mul_max_of_nonneg _ _ (le_of_lt hh_pos)]
    refine max_le ?_ (max_le ?_ ?_)
    · -- Branch 1: h * (V₀ + Hh)
      calc h * (((V₀ : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)))
          = ∑ _u ∈ B₀ \ I_full, ((V₀ : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hBrem_card]
        _ ≤ _ := Finset.sum_le_sum fun u hu => (hcons_all u hu).1
    · -- Branch 2: h * (V₀ + δ / h) = h * V₀ + δ via Placement II (add r colluders in outside relay u_out = ⟨U₀, _⟩ ∉ B₀)!
      let u_out : Fin U := ⟨U₀, by omega⟩
      let R_out : Finset (User U V) := (Finset.univ.filter fun v : Fin V => 0 ≤ v.1 ∧ v.1 < r).image (fun v => (u_out, v))
      let T2 := T_full ∪ R_out
      have hdisj2 : Disjoint T_full R_out := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨v', hv'I, hv'⟩
        rcases Finset.mem_image.mp hv' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        have hvB := hIsub hv'I
        have hvlt := (Finset.mem_filter.mp hvB).2.2
        have : v'.1 = U₀ := congrArg Fin.val (Prod.mk.inj heq).1.symm
        omega
      have hT2_card : T2.card = T := by
        rw [Finset.card_union_of_disjoint hdisj2, hTcard,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_fin_range_filter 0 r (by omega) (by omega)]; omega
      have hne2 : ∀ v : Fin U, (cluster v \ T2).Nonempty := fun v =>
        ⟨(v, ⟨V₀, by omega⟩), Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨⟨V₀, by omega⟩, Finset.mem_univ _, rfl⟩, by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hv'⟩
              rcases Finset.mem_image.mp hv' with ⟨w, hw, heq⟩
              have := (Finset.mem_filter.mp hw).2.2
              have := congrArg Fin.val (Prod.mk.inj heq).2; simp only [Fin.val_mk] at this; omega
            · rcases Finset.mem_image.mp h2 with ⟨w, hw, heq⟩
              have := (Finset.mem_filter.mp hw).2.2
              have := congrArg Fin.val (Prod.mk.inj heq).2; simp only [Fin.val_mk] at this; omega⟩⟩
      have hfull2 : ∀ v ∈ B₀ \ (B₀ \ I_full), ∀ w ∈ Av, (v, w) ∈ T2 := fun v hv w hw => by
        have hvI : v ∈ I_full := by
          have h1 := (Finset.mem_sdiff.mp hv).1; have h2 := (Finset.mem_sdiff.mp hv).2
          simp only [Finset.mem_sdiff, not_and, Classical.not_not] at h2; exact h2 h1
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hvI, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩)
      let A_B : Finset (User U V) := Finset.univ.filter fun i : User U V => i.1 ∈ B₀
      have hsum2 := lem_round2_residual_sum S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card)
        T2 hT2_card hne2 (B₀ \ I_full) Finset.sdiff_subset hfull2
      let P2 : AdmissiblePattern U U₀ V V₀ :=
        { A_u := fun _ => Finset.univ, hA := fun _ => by simp; omega
          B := B₀, hB := by omega
          C_u := fun _ => Av, hC_sub := fun _ _ => Finset.subset_univ _, hC_card := fun _ _ => by omega
          D := B₀, hD_sub := Finset.Subset.refl _, hD_card := by omega }
      have hPA2 : P2.A_set = A_B := by ext ⟨v, w⟩; simp [AdmissiblePattern.A_set, P2, A_B]
      have hterm2 : ∀ u ∈ B₀ \ I_full,
          (V₀ : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) +
            rvHc S.dist (S.Y2_rv u Av A_B) (fun ω => ((fun i => S.X1_rv i ω), S.K_T T2 ω)) ≤
          rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) := fun u hu => by
        have hdisj_u : Disjoint (Av.image (fun v => (u, v))) T2 := by
          rw [Finset.disjoint_left]; intro i hi hT'
          rcases Finset.mem_image.mp hi with ⟨w, _, rfl⟩
          rw [Finset.mem_union] at hT'; rcases hT' with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨v', hv'I, hv'⟩
            rcases Finset.mem_image.mp hv' with ⟨_, _, heq⟩
            exact (Finset.mem_sdiff.mp hu).2 ((Prod.mk.inj heq).1.symm ▸ hv'I)
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
            have huB := (Finset.mem_sdiff.mp hu).1
            have := (Finset.mem_filter.mp huB).2.2
            have : u.1 = U₀ := congrArg Fin.val (Prod.mk.inj heq).1.symm; omega
        have h1 := lem_cluster_key_given_ZT_ge S hadm hval P2 u (Finset.mem_sdiff.mp hu).1 T2 (by omega)
        dsimp only [P2] at h1
        rw [hPA2, Finset.sdiff_eq_self_of_disjoint hdisj_u,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hAv_card] at h1
        have hcond : rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T2) ≤
            rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) :=
          rvHc_cond_comp_le S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T2)
            (fun z (i : T_full) => z ⟨i.1, Finset.mem_union_left _ i.2⟩)
        linarith
      have hsum_ge2 := Finset.sum_le_sum hterm2
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hBrem_card] at hsum_ge2
      have hcancel : h * (((V₀ : ℝ) + δ / h) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
          h * ((V₀ : ℝ) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) +
            δ * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by field_simp [ne_of_gt hh_pos]
      linarith
    · -- Branch 3: h * ((1 + Dh - eps_full) / h) = (1 + Dh - eps_full) via lem_recon_strong + thm_cluster_mi_part1!
      have hrec := lem_recon_strong S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) T_full hTsub
      have hcmi := thm_cluster_mi_part1 S hadm hval B₀ hB₀_card (fun _ => Av) (fun _ _ => hAv_card) T_full hTsub (by dsimp [a] at *; omega)
      rw [hTcard] at hrec
      -- For u ∈ I_full, Av.image (u, ·) \ T_full = ∅ (entropy 0); for u ∈ B₀ \ I_full, it equals Av.image (u, ·)!
      have hsum_eq : ∑ u ∈ B₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ T_full)) (S.Z_sub T_full) =
          ∑ u ∈ B₀ \ I_full, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) := by
        rw [← Finset.sum_sdiff hIsub]
        have hzero : ∑ u ∈ I_full, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ T_full)) (S.Z_sub T_full) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          have hemp : Av.image (fun v => (u, v)) \ T_full = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]; intro i hi
            rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
          rw [hemp]
          exact rvHc_eq_zero_of_det S.dist (S.Z_sub ∅) (S.Z_sub T_full)
            (fun _ ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _)) (fun _ => funext fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _))
        have hrem : ∑ u ∈ B₀ \ I_full, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)) \ T_full)) (S.Z_sub T_full) =
            ∑ u ∈ B₀ \ I_full, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hdisj_u : Disjoint (Av.image (fun v => (u, v))) T_full := by
            rw [Finset.disjoint_left]; intro i hi hT'
            rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
            rcases Finset.mem_biUnion.mp hT' with ⟨v', hv'I, hv'⟩
            rcases Finset.mem_image.mp hv' with ⟨_, _, heq⟩
            exact (Finset.mem_sdiff.mp hu).2 ((Prod.mk.inj heq).1.symm ▸ hv'I)
          rw [Finset.sdiff_eq_self_of_disjoint hdisj_u]
        linarith
      have hcancel : h * (((1 + Dh - eps_full) / h) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) =
          (1 + Dh - eps_full) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        field_simp [ne_of_gt hh_pos]
      linarith
  -- 1. R_Z bound: pick standard I₀ = {u < a} ⊆ B₀!
  have hRZ_lb : max (1 + posPart (δ - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate) / ((V₀ - r : ℕ) : ℝ))
      ((1 + (V : ℝ) + Hh - eps_full) / (h * (V₀ : ℝ))) ≤ S.R_Z := by
    let I₀ : Finset (Fin U) := Finset.univ.filter fun u : Fin U => 0 ≤ u.1 ∧ u.1 < a
    have hI0_sub : I₀ ⊆ B₀ := fun u hu => by
      simp only [I₀, B₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
    have hI0_card : I₀.card = a := by rw [card_fin_range_filter 0 a (by omega) (by omega)]; omega
    have hst := hIfull_step I₀ hI0_sub hI0_card
    let T_full : Finset (User U V) := I₀.biUnion (fun v => Av.image (fun w => (v, w)))
    have hBrem_card : (B₀ \ I₀).card = hParam U₀ V₀ T := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI0_sub, hB₀_card, hI0_card]; rfl
    have hBrem_ne : (B₀ \ I₀).Nonempty := Finset.card_pos.mp (by rw [hBrem_card]; omega)
    obtain ⟨u₀, hu₀⟩ := hBrem_ne
    have hCu_ub : ∀ u ∈ B₀ \ I₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) ≤
        (V₀ : ℝ) * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := fun u _ => by
      have hsub := rvHc_restrict_subadd S.dist S.Z_rv (Av.image (fun v => (u, v))) (S.Z_sub T_full)
      have hub : ∑ i ∈ Av.image (fun v => (u, v)), rvHc S.dist (S.Z_rv i) (S.Z_sub T_full) ≤
          ((Av.image (fun v => (u, v))).card : ℝ) * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
        calc _ ≤ ∑ _i ∈ Av.image (fun v => (u, v)), S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
              Finset.sum_le_sum fun i _ => S.rvHc_Z_le_R_Z i (S.Z_sub T_full)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hAv_card] at hub
      exact hsub.trans hub
    refine max_le ?_ ?_
    · -- Branch 1: 1 + posPart(δ - (h - 1)y) / (V₀ - r) ≤ S.R_Z
      have h1 := hst.2.1 u₀ hu₀
      change ((V₀ : ℝ) + Hh) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
        rvHc S.dist (S.Z_sub (Av.image (fun v => (u₀, v)))) (S.Z_sub T_full) at h1
      have h2 := hCu_ub u₀ hu₀
      have hV0_Hh : ((V₀ : ℝ) + Hh) = (V₀ : ℝ) * (1 + posPart (δ - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * S.yRate) / ((V₀ - r : ℕ) : ℝ)) := by
        dsimp only [Hh]; field_simp [ne_of_gt hV0_pos, ne_of_gt hVr_pos]
      rw [hV0_Hh] at h1
      nlinarith [mul_pos hV0_pos hLpos]
    · -- Branch 2: (1 + V + Hh - eps_full) / (h * V₀) ≤ S.R_Z
      have h1 := hst.2.2
      have h2 : ∑ u ∈ B₀ \ I₀, rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub T_full) ≤
          h * (V₀ : ℝ) * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) := by
        calc _ ≤ ∑ _u ∈ B₀ \ I₀, (V₀ : ℝ) * (S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))) :=
              Finset.sum_le_sum hCu_ub
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hBrem_card, mul_assoc]
      have h3 : ((1 + (V : ℝ) + Hh - eps_full) / h) ≤
          max ((V₀ : ℝ) + Hh) (max ((V₀ : ℝ) + δ / h) ((1 + Dh - eps_full) / h)) := by
        refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (le_max_right _ _)
        have hV_le_Dh : (V : ℝ) + Hh ≤ Dh := le_max_right _ _
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hh_pos)
      have h4 : (1 + (V : ℝ) + Hh - eps_full) * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          h * max ((V₀ : ℝ) + Hh) (max ((V₀ : ℝ) + δ / h) ((1 + Dh - eps_full) / h)) *
            ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left h3 (le_of_lt hh_pos)
        have hcancel : h * ((1 + (V : ℝ) + Hh - eps_full) / h) = 1 + (V : ℝ) + Hh - eps_full := by
          field_simp [ne_of_gt hh_pos]
        rw [hcancel] at hm
        exact mul_le_mul_of_nonneg_right hm (le_of_lt hLpos)
      rw [div_le_iff₀ (mul_pos hh_pos hV0_pos)]
      nlinarith
  -- 2. R_Sigma bound: cluster-level greedy chaining across m ≤ a clusters inside B₀!
  have hRS_lb : (a : ℝ) * max ((V₀ : ℝ) + Hh) (max ((V₀ : ℝ) + δ / h) ((1 + Dh - eps_full) / h)) + Dh ≤ S.R_Sigma := by
    let Mval : ℝ := max ((V₀ : ℝ) + Hh) (max ((V₀ : ℝ) + δ / h) ((1 + Dh - eps_full) / h))
    have hgreedy : ∀ m ≤ a, ∃ I : Finset (Fin U), I ⊆ B₀ ∧ I.card = m ∧
        (m : ℝ) * Mval * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
          rvH S.dist (S.Z_sub (I.biUnion (fun v => Av.image (fun w => (v, w))))) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
        simp only [Nat.cast_zero, zero_mul]; exact rvH_nonneg S.dist _
      | succ m ih =>
        obtain ⟨I, hIsub, hIcard, hIH⟩ := ih (by omega)
        have hrem : a - m ≤ (B₀ \ I).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hB₀_card, hIcard]
          exact Nat.sub_le_sub_right (by dsimp [a] at *; omega) m
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
        let Ifull := I ∪ E
        have hIE_disj : Disjoint I E := Disjoint.mono_right hEsub disjoint_sdiff_self_right
        have hIfull_sub : Ifull ⊆ B₀ := Finset.union_subset hIsub (hEsub.trans Finset.sdiff_subset)
        have hIfull_card : Ifull.card = a := by rw [Finset.card_union_of_disjoint hIE_disj, hIcard, hEcard]; omega
        have hst := (hIfull_step Ifull hIfull_sub hIfull_card).2.2
        have hBrem_card : (B₀ \ Ifull).card = hParam U₀ V₀ T := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIfull_sub, hB₀_card, hIfull_card]; rfl
        have hBrem_ne : (B₀ \ Ifull).Nonempty := Finset.card_pos.mp (by rw [hBrem_card]; omega)
        let Tfull := Ifull.biUnion (fun v => Av.image (fun w => (v, w)))
        let TI := I.biUnion (fun v => Av.image (fun w => (v, w)))
        have hex : ∃ u ∈ B₀ \ Ifull, Mval * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤
            rvHc S.dist (S.Z_sub (Av.image (fun v => (u, v)))) (S.Z_sub Tfull) := by
          by_contra hno; push Not at hno
          have hlt := Finset.sum_lt_sum_of_nonempty hBrem_ne hno
          rw [Finset.sum_const, nsmul_eq_mul, hBrem_card] at hlt
          linarith
        obtain ⟨uStar, huStar, hu_lb⟩ := hex
        have huB : uStar ∈ B₀ := (Finset.mem_sdiff.mp huStar).1
        have hu_notI : uStar ∉ I := fun h => (Finset.mem_sdiff.mp huStar).2 (Finset.mem_union_left E h)
        have hTI_sub : TI ⊆ Tfull := Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
        have hcond := rvHc_Z_sub_mono_cond S (S.Z_sub (Av.image (fun v => (uStar, v)))) hTI_sub
        -- H(Z_{(insert uStar I).biUnion ...}) = H(Z_{TI}) + H(Z_{Av.image (uStar, ·)} | Z_{TI})
        let Cu := Av.image (fun v => (uStar, v))
        have hdisj_u : Disjoint Cu TI := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨v', hv'I, hv'⟩
          rcases Finset.mem_image.mp hv' with ⟨_, _, heq⟩
          exact hu_notI ((Prod.mk.inj heq).1.symm ▸ hv'I)
        have hbi_eq : (insert uStar I).biUnion (fun v => Av.image (fun w => (v, w))) = Cu ∪ TI :=
          Finset.biUnion_insert
        have hcr := rvH_Z_sub_union_of_disjoint S Cu TI hdisj_u
        refine ⟨insert uStar I, Finset.insert_subset huB hIsub,
          by rw [Finset.card_insert_of_notMem hu_notI, hIcard], ?_⟩
        rw [hbi_eq]; push_cast; linarith
    obtain ⟨Ia, hIa_sub, hIa_card, hIa_H⟩ := hgreedy a le_rfl
    let Ta := Ia.biUnion (fun v => Av.image (fun w => (v, w)))
    have hDh_Ta := (hIfull_step Ia hIa_sub hIa_card).1
    -- H(Z_Σ | Z_{Ta}) ≥ H(X, Z_F | W_M, Z_{Ta}) ≥ Dh * L * log₂ q!
    have hZ_ge : Dh * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) ≤ rvHc S.dist S.ZSigma_rv (S.Z_sub Ta) := by
      let φ : S.ZSigmaType × ((User U V → Fin S.L → S.Fq) × (∀ i : Ta, S.ZType i.1)) →
          ((User U V → S.X1Type) × (∀ i : F, S.ZType i.1)) := fun t =>
        (fun i => S.f1 i (t.2.1 i) (S.keyAssign i t.1), fun i => S.keyAssign i.1 t.1)
      have hdet : rvHc S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω))
          (fun ω => (S.ZSigma_rv ω, (S.W_all ω, S.Z_sub Ta ω))) = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ φ fun _ => rfl
      have hc1 := rvHc_chain_rule S.dist S.ZSigma_rv
        (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω)) (fun ω => (S.W_all ω, S.Z_sub Ta ω))
      have hc2 := rvHc_chain_rule S.dist (fun ω => ((fun i => S.X1_rv i ω), S.Z_sub F ω))
        S.ZSigma_rv (fun ω => (S.W_all ω, S.Z_sub Ta ω))
      have hsw := rvHc_equiv_left S.dist
        (fun ω => (S.ZSigma_rv ω, ((fun i => S.X1_rv i ω), S.Z_sub F ω)))
        (Equiv.prodComm _ _) (fun ω => (S.W_all ω, S.Z_sub Ta ω))
      dsimp only [Equiv.prodComm_apply, Prod.swap] at hsw
      have hnn := rvHc_nonneg S.dist S.ZSigma_rv
        (fun ω => (((fun i => S.X1_rv i ω), S.Z_sub F ω), (S.W_all ω, S.Z_sub Ta ω)))
      have hdrop := rvHc_drop_W_all S S.ZSigma_rv (S.Z_sub Ta) id (fun z i => S.keyAssign i.1 z) rfl rfl
      linarith
    have hZ_split : rvH S.dist S.ZSigma_rv = rvH S.dist (S.Z_sub Ta) + rvHc S.dist S.ZSigma_rv (S.Z_sub Ta) := by
      have hdet : rvHc S.dist (S.Z_sub Ta) S.ZSigma_rv = 0 :=
        rvHc_eq_zero_of_det S.dist _ _ (fun z i => S.keyAssign i.1 z) fun _ => rfl
      unfold rvHc at hdet ⊢
      have hsw := rvH_pair_comm S.dist S.ZSigma_rv (S.Z_sub Ta)
      linarith
    have hRS_eq : rvH S.dist S.ZSigma_rv = S.R_Sigma * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
      unfold Scheme.R_Sigma; exact (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
    nlinarith
  exact ⟨hRZ_lb, hRS_lb⟩

/-- **Theorem 3, Part 2b (Han-splitting bounds on `R_star ∩ {R_{X_1} = 1}`, Eqs. 21–22)**
    plus the `b = r` corollary `R_Z ≥ 1 + 1 / L_r`. -/
theorem thm_unimodular_xy_part2_han (hadm : Admissible U U₀ V V₀ T)
    (p : Fin 6 → ℝ) (hp : p ∈ R_star U U₀ V V₀ T) (hRX : p 0 = 1) :
    let h : ℝ := (hParam U₀ V₀ T : ℝ)
    let r := rParam V₀ T
    max (1 + posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * p 3) / ((V₀ - r : ℕ) : ℝ))
        ((1 + (V : ℝ) + H_han U₀ V₀ T (p 3)) / (h * (V₀ : ℝ))) ≤ p 4 ∧
    (aParam V₀ T : ℝ) * max ((V₀ : ℝ) + H_han U₀ V₀ T (p 3))
        (max ((V₀ : ℝ) + 1 / h) ((1 + D_han U U₀ V V₀ T (p 3)) / h)) +
        D_han U U₀ V V₀ T (p 3) ≤ p 5 ∧
    (p 3 = 1 / h → 1 + 1 / (LVertex U₀ V₀ T r : ℝ) ≤ p 4) := by
  have ⟨hU0, hUU0, hV0, hVV0, hT⟩ := hadm
  have ⟨ha, hr, hdiv, hh, _, _, hLr, hLr_pos, _⟩ := admissible_facts hadm
  intro h r
  have hV0_pos : (0 : ℝ) < (V₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hVr_pos : (0 : ℝ) < ((V₀ - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let epsFn : (Fin 6 → ℝ) → ℝ := fun q => ((U * V - T : ℕ) : ℝ) * (q 0 - 1)
  let epsFullFn : (Fin 6 → ℝ) → ℝ := fun q => ((U * V - aParam V₀ T * V₀ : ℕ) : ℝ) * (q 0 - 1)
  let δFn : (Fin 6 → ℝ) → ℝ := fun q => posPart (1 - epsFn q)
  let HhFn : (Fin 6 → ℝ) → ℝ := fun q =>
    ((V₀ : ℝ) / ((V₀ - r : ℕ) : ℝ)) * posPart (δFn q - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q 3)
  let DhFn : (Fin 6 → ℝ) → ℝ := fun q => max (U : ℝ) ((V : ℝ) + HhFn q)
  have hanti_δ : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → δFn q ≤ δFn q' := fun q' q hle =>
    max_le_max_left 0 (by
      have := mul_le_mul_of_nonneg_left (by linarith [hle 0] : q' 0 - 1 ≤ q 0 - 1)
        (Nat.cast_nonneg (α := ℝ) (U * V - T))
      linarith)
  have hanti_pos : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) →
      posPart (δFn q - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q 3) ≤
      posPart (δFn q' - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q' 3) := fun q' q hle =>
    max_le_max_left 0 (by
      have h1 := hanti_δ q' q hle
      have h2 := mul_le_mul_of_nonneg_left (hle 3) (Nat.cast_nonneg (α := ℝ) (hParam U₀ V₀ T - 1))
      linarith)
  have hanti_Hh : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → HhFn q ≤ HhFn q' := fun q' q hle =>
    mul_le_mul_of_nonneg_left (hanti_pos q' q hle) (div_nonneg (le_of_lt hV0_pos) (le_of_lt hVr_pos))
  have hanti_Dh : ∀ q' q : Fin 6 → ℝ, (∀ i, q' i ≤ q i) → DhFn q ≤ DhFn q' := fun q' q hle =>
    max_le_max_left _ (add_le_add le_rfl (hanti_Hh q' q hle))
  have hcont_eps : Continuous epsFn := continuous_const.mul ((continuous_apply 0).sub continuous_const)
  have hcont_epsFull : Continuous epsFullFn := continuous_const.mul ((continuous_apply 0).sub continuous_const)
  have hcont_δ : Continuous δFn := continuous_const.max (continuous_const.sub hcont_eps)
  have hcont_pos : Continuous (fun q => posPart (δFn q - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q 3)) :=
    continuous_const.max (hcont_δ.sub (continuous_const.mul (continuous_apply 3)))
  have hcont_Hh : Continuous HhFn := continuous_const.mul hcont_pos
  have hcont_Dh : Continuous DhFn := continuous_const.max (continuous_const.add hcont_Hh)
  have h1 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 4 - max (1 + posPart (δFn q - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q 3) / ((V₀ - r : ℕ) : ℝ))
      ((1 + (V : ℝ) + HhFn q - epsFullFn q) / (h * (V₀ : ℝ))))
    ((continuous_apply 4).sub ((continuous_const.add (hcont_pos.div_const _)).max
      (((continuous_const.add hcont_Hh).sub hcont_epsFull).div_const _)))
    (fun q' q hle => by
      have hm1 : 1 + posPart (δFn q - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q 3) / ((V₀ - r : ℕ) : ℝ) ≤
          1 + posPart (δFn q' - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * q' 3) / ((V₀ - r : ℕ) : ℝ) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (hanti_pos q' q hle) (le_of_lt hVr_pos))
      have hm2 : (1 + (V : ℝ) + HhFn q - epsFullFn q) / (h * (V₀ : ℝ)) ≤
          (1 + (V : ℝ) + HhFn q' - epsFullFn q') / (h * (V₀ : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (mul_pos hh_pos hV0_pos))
        have he := mul_le_mul_of_nonneg_left (by linarith [hle 0] : q' 0 - 1 ≤ q 0 - 1)
          (Nat.cast_nonneg (α := ℝ) (U * V - aParam V₀ T * V₀))
        linarith [hanti_Hh q' q hle]
      linarith [hle 4, max_le_max hm1 hm2])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_han_bounds S hadm hval).1; dsimp [Scheme.rateTuple, epsFn, epsFullFn, δFn, HhFn] at *; linarith) p hp
  have h2 := R_star_of_continuous_monotone (U := U) (U₀ := U₀) (V := V) (V₀ := V₀) (T := T)
    (fun q => q 5 - ((aParam V₀ T : ℝ) * max ((V₀ : ℝ) + HhFn q)
      (max ((V₀ : ℝ) + δFn q / h) ((1 + DhFn q - epsFullFn q) / h)) + DhFn q))
    ((continuous_apply 5).sub ((continuous_const.mul ((continuous_const.add hcont_Hh).max
      ((continuous_const.add (hcont_δ.div_const _)).max
        (((continuous_const.add hcont_Dh).sub hcont_epsFull).div_const _)))).add hcont_Dh))
    (fun q' q hle => by
      have hm1 : (V₀ : ℝ) + HhFn q ≤ (V₀ : ℝ) + HhFn q' := add_le_add le_rfl (hanti_Hh q' q hle)
      have hm2 : (V₀ : ℝ) + δFn q / h ≤ (V₀ : ℝ) + δFn q' / h :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (hanti_δ q' q hle) (le_of_lt hh_pos))
      have hm3 : (1 + DhFn q - epsFullFn q) / h ≤ (1 + DhFn q' - epsFullFn q') / h := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hh_pos)
        have he := mul_le_mul_of_nonneg_left (by linarith [hle 0] : q' 0 - 1 ≤ q 0 - 1)
          (Nat.cast_nonneg (α := ℝ) (U * V - aParam V₀ T * V₀))
        linarith [hanti_Dh q' q hle]
      have hm4 := mul_le_mul_of_nonneg_left (max_le_max hm1 (max_le_max hm2 hm3))
        (Nat.cast_nonneg (α := ℝ) (aParam V₀ T))
      linarith [hle 5, hanti_Dh q' q hle])
    (by rintro _ ⟨S, hval, rfl⟩; have := (scheme_han_bounds S hadm hval).2; dsimp [Scheme.rateTuple, epsFn, epsFullFn, δFn, HhFn, DhFn] at *; linarith) p hp
  have heps0 : epsFn p = 0 := by simp [epsFn, hRX]
  have hepsFull0 : epsFullFn p = 0 := by simp [epsFullFn, hRX]
  have hδ1 : δFn p = 1 := by simp [δFn, heps0, posPart]
  have hHh : HhFn p = H_han U₀ V₀ T (p 3) := by dsimp [HhFn, H_han, r]; rw [hδ1]
  have hDh : DhFn p = D_han U U₀ V V₀ T (p 3) := by dsimp [DhFn, D_han]; rw [hHh]
  rw [hepsFull0, hδ1, hHh, sub_zero] at h1
  rw [hepsFull0, hδ1, hHh, hDh, sub_zero] at h2
  refine ⟨by linarith, by linarith, fun hy => ?_⟩
  have hbranch1 : 1 + posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * p 3) / ((V₀ - r : ℕ) : ℝ) ≤ p 4 :=
    le_trans (le_max_left _ _) (by linarith)
  rw [hy] at hbranch1
  have h1sub : 1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * (1 / h) = 1 / h := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hh_pos]; ring
  rw [h1sub] at hbranch1
  unfold posPart at hbranch1
  rw [max_eq_right (div_nonneg zero_le_one (le_of_lt hh_pos))] at hbranch1
  have hLr_cast : (LVertex U₀ V₀ T r : ℝ) = h * ((V₀ - r : ℕ) : ℝ) := by dsimp [h, r]; exact_mod_cast hLr
  rw [hLr_cast]
  have heq : 1 / h / ((V₀ - r : ℕ) : ℝ) = 1 / (h * ((V₀ - r : ℕ) : ℝ)) := by field_simp [ne_of_gt hh_pos, ne_of_gt hVr_pos]
  linarith

end HanSplitting

section Witness52320

/-- **Theorem 3, Part 3 (Sharpness of Step 1 cluster-entropy inequality on `(5, 2, 3, 2, 0)` over `ZMod 10007`)**:
    Explicit linear pad assignment over `F := ZMod 10007` (`L = 4`, `R = 20`) with `E_1..E_5`
    partitioning `I_20`, `G₁ = [[1,1,1,1],[0,1,2,3]]`, `H₁ = [[1,0,0,0],[0,0,0,1]]`,
    `N_{1,1} = E₁`, `N_{1,2} = 2 E₁ + [G₁(E₂ + E₃); G₁(E₄ + E₅)]`, `N_{1,3} = 4 E₁ + [H₁ E₂; H₁ E₃]`,
    and `U_ℓ = G₁(N_{1,1} + N_{1,2} + E_{ℓ+1})` (`ℓ = 1..4`):
    1. Relay-1 Round-1 privacy: `finrank(span rows [N_{1,1}; N_{1,2}; N_{1,3}]) = 12`
    2. Server Round-1 privacy: for all 4 arrival sets `A₁ ⊆ Fin 3` (`|A₁| ≥ 2`),
       `finrank(span rows [N_{A₁}; E₂; E₃; E₄; E₅]) = 20`
    3. Relay-1 & Server Round-2 privacy for all 4 announcements `ℓ ∈ Fin 4`
    4. Joint cluster dimension `finrank(span rows [N_{1,1}; N_{1,2}; U₁; U₂; U₃; U₄]) = 12 = 3 * 4`. -/
abbrev F10007 := ZMod 10007

instance : Fact (Nat.Prime 10007) := ⟨by norm_num⟩

private def G1_w : Matrix (Fin 2) (Fin 4) F10007 := ![![1, 1, 1, 1], ![0, 1, 2, 3]]
private def H1_w : Matrix (Fin 2) (Fin 4) F10007 := ![![1, 0, 0, 0], ![0, 0, 0, 1]]

private def E_w (b : Fin 5) : Matrix (Fin 4) (Fin 20) F10007 :=
  fun i j => if j.1 = 4 * b.1 + i.1 then 1 else 0

private def stack2 {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) F10007)
    (B : Matrix (Fin m₂) (Fin n) F10007) : Matrix (Fin (m₁ + m₂)) (Fin n) F10007 :=
  fun i j => if h : i.1 < m₁ then A ⟨i.1, h⟩ j else B ⟨i.1 - m₁, by omega⟩ j

private def N11_w : Matrix (Fin 4) (Fin 20) F10007 := E_w 0
private def N12_w : Matrix (Fin 4) (Fin 20) F10007 :=
  (2 : F10007) • E_w 0 + stack2 (G1_w * (E_w 1 + E_w 2)) (G1_w * (E_w 3 + E_w 4))
private def N13_w : Matrix (Fin 4) (Fin 20) F10007 :=
  (4 : F10007) • E_w 0 + stack2 (H1_w * E_w 1) (H1_w * E_w 2)

private def U_w (ℓ : Fin 4) : Matrix (Fin 2) (Fin 20) F10007 :=
  G1_w * (N11_w + N12_w + E_w ⟨ℓ.1 + 1, by omega⟩)

/-- Row-span dimension of a matrix over `F10007`. -/
private noncomputable def rowDim {m n : ℕ} (A : Matrix (Fin m) (Fin n) F10007) : ℕ :=
  Module.finrank F10007 (Submodule.span F10007 (Set.range (fun i : Fin m => A i)))

/-- Helper: If `A : Matrix (Fin m) (Fin n) F10007` has a right inverse `B : Matrix (Fin n) (Fin m) F10007`
    (`A * B = 1`), then `rowDim A = m`. -/
private lemma rowDim_eq_of_right_inv {m n : ℕ} (A : Matrix (Fin m) (Fin n) F10007)
    (B : Matrix (Fin n) (Fin m) F10007) (hAB : A * B = 1) : rowDim A = m := by
  have hli : LinearIndependent F10007 (fun i : Fin m => A i) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hmul : ∑ k : Fin m, c k * (A * B) k i = 0 := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
      calc ∑ k : Fin m, c k * (A k j * B j i)
          = (∑ k : Fin m, c k * A k j) * B j i := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 * B j i := by rw [hcj]
        _ = 0 := zero_mul _
    rw [hAB] at hmul
    simpa [Matrix.one_apply] using hmul
  unfold rowDim; rw [finrank_span_eq_card hli, Fintype.card_fin]

private def B_rel0 : Matrix (Fin 20) (Fin 14) F10007 := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![6, 10002, 0, 1, 10005, 10006, 0, 1, 10005, 1, 0, 0, 2, 10006],
  ![10004, 8, 10006, 10005, 1, 0, 10006, 10005, 1, 10005, 0, 0, 10006, 1],
  ![0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![10005, 3, 8, 10002, 4, 0, 0, 10006, 0, 0, 10005, 1, 10005, 1],
  ![1, 10005, 10004, 10, 10005, 1, 1, 2, 0, 0, 1, 10005, 1, 10006],
  ![0, 0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 10005, 2, 0, 0, 1, 10006, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 10005, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def B_rel1 : Matrix (Fin 20) (Fin 14) F10007 := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![6, 10006, 0, 10006, 4, 0, 0, 10006, 10005, 1, 0, 0, 10005, 1],
  ![10004, 6, 1, 2, 10005, 1, 1, 2, 1, 10005, 0, 0, 1, 10006],
  ![0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![10005, 10006, 8, 10004, 10005, 10006, 0, 1, 0, 0, 10005, 1, 2, 10006],
  ![1, 0, 10002, 6, 1, 0, 10006, 10005, 0, 0, 1, 10005, 10006, 1],
  ![0, 0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 10005, 2, 0, 0, 1, 10006, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 10005, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def B_rel2 : Matrix (Fin 20) (Fin 14) F10007 := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![4, 10005, 8, 10003, 2, 10006, 0, 0, 10005, 1, 10005, 1, 0, 0],
  ![10005, 6, 10003, 8, 10006, 1, 0, 0, 1, 10005, 1, 10005, 0, 0],
  ![0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![10006, 0, 1, 2, 10006, 0, 1, 2, 0, 0, 0, 0, 1, 10006],
  ![0, 10006, 10005, 10004, 0, 10006, 10005, 10004, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 10004, 0, 1, 0, 0, 10004, 0, 0, 0, 0, 10006, 1],
  ![0, 1, 2, 1, 0, 1, 2, 4, 0, 0, 0, 0, 0, 10006],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def B_rel3 : Matrix (Fin 20) (Fin 14) F10007 := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![4, 10005, 8, 10003, 2, 10006, 0, 0, 10005, 1, 10005, 1, 0, 0],
  ![10005, 6, 10003, 8, 10006, 1, 0, 0, 1, 10005, 1, 10005, 0, 0],
  ![0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![1, 0, 10004, 0, 1, 0, 0, 10004, 0, 0, 0, 0, 10006, 1],
  ![0, 1, 2, 1, 0, 1, 2, 4, 0, 0, 0, 0, 0, 10006],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10006, 0, 1, 2, 10006, 0, 1, 2, 0, 0, 0, 0, 1, 10006],
  ![0, 10006, 10005, 10004, 0, 10006, 10005, 10004, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

/-- **Theorem 3, Part 3**: Explicit `(5, 2, 3, 2, 0)` witness over `ZMod 10007` has:
    - `rank([N_{1,1}; N_{1,2}; N_{1,3}]) = 12`
    - `rank([N_{A₁}; E₂; E₃; E₄; E₅]) = 20` for all 4 arrival sets `|A₁| ≥ 2`
    - `dim(N_{1,1}, N_{1,2}, U₁, U₂, U₃, U₄) = 12 = 3 * 4`
    - Relay-1 Round-2 privacy: `rank([N_{1,1}; N_{1,2}; N_{1,3}; U_ℓ]) = 14` and `rank(U_ℓ) = 2` for all `ℓ ∈ Fin 4`
    - Server Round-2 privacy: `rank([N_{A_ℓ}; N_{1,1}+N_{1,2}; E₂; E₃; E₄; E₅]) = 20` and `rank(N_{A_ℓ}) = 4` for all `ℓ ∈ Fin 4`. -/
theorem thm_unimodular_xy_part3 :
    rowDim (stack2 N11_w (stack2 N12_w N13_w)) = 12 ∧
    (∀ (A₁ : Finset (Fin 3)), 2 ≤ A₁.card →
      let N_A1 : Matrix (Fin 4) (Fin 20) F10007 :=
        (if (0 : Fin 3) ∈ A₁ then N11_w else 0) +
        (if (1 : Fin 3) ∈ A₁ then N12_w else 0) +
        (if (2 : Fin 3) ∈ A₁ then N13_w else 0)
      rowDim (stack2 N_A1 (stack2 (E_w 1) (stack2 (E_w 2) (stack2 (E_w 3) (E_w 4))))) = 20) ∧
    rowDim (stack2 N11_w (stack2 N12_w (stack2 (U_w 0) (stack2 (U_w 1) (stack2 (U_w 2) (U_w 3)))))) = 12 ∧
    (∀ ℓ : Fin 4,
      rowDim (stack2 N11_w (stack2 N12_w (stack2 N13_w (U_w ℓ)))) = 14 ∧ rowDim (U_w ℓ) = 2) ∧
    (∀ ℓ : Fin 4,
      let N_Al := N11_w + N12_w + E_w ⟨ℓ.1 + 1, by omega⟩
      rowDim (stack2 N_Al (stack2 (N11_w + N12_w) (stack2 (E_w 1) (stack2 (E_w 2) (stack2 (E_w 3) (E_w 4)))))) = 20 ∧
      rowDim N_Al = 4) := by
  -- Note: G1_w * E_w 1 + G1_w * E_w 2 is the top 2 rows of N12_w - 2*N11_w,
  --       G1_w * E_w 3 + G1_w * E_w 4 is the bottom 2 rows of N12_w - 2*N11_w!
  -- Part (a): [N11_w; N12_w; N13_w] has rank 12 (explicit 20×12 right inverse on columns {0..3, 4..5, 12..13, 6..7, 10..11})
  have h1 : rowDim (stack2 N11_w (stack2 N12_w N13_w)) = 12 := by
    -- Columns 0..3 give E_w 0; on block E_w 1 (cols 4..7), G1_w and H1_w stack to invertible 4×4!
    -- Specifically: det([G1_w; H1_w]) = det([[1,1,1,1],[0,1,2,3],[1,0,0,0],[0,0,0,1]]) = 1 ≠ 0!
    -- So on cols 4..7, [G1_w; H1_w] has inverse, giving rows 4..5 (from N12_w top) and 8..9 (from N13_w top),
    -- cols 12..13 give rows 6..7 (from N12_w bottom), cols 8..11 give rows 10..11 (from N13_w bottom)!
    -- Let's construct the exact 20×12 right inverse B!
    -- Inverse of M4 := [G1_w; H1_w] = [[1,1,1,1],[0,1,2,3],[1,0,0,0],[0,0,0,1]]:
    -- Row 0 of M4⁻¹: [0, 0, 1, 0] (extracts col 0 via H1 row 0)
    -- Row 3 of M4⁻¹: [0, 0, 0, 1] (extracts col 3 via H1 row 1)
    -- On cols 1, 2: [[1,1],[1,2]]⁻¹ = [[2,-1],[-1,1]], so:
    --   col 1 = 2*(G1 r0 - H1 r0 - H1 r1) - (G1 r1 - 3*H1 r1) = 2*G1 r0 - G1 r1 - 2*H1 r0 + H1 r1
    --   col 2 = -(G1 r0 - H1 r0 - H1 r1) + (G1 r1 - 3*H1 r1) = -G1 r0 + G1 r1 + H1 r0 - 2*H1 r1
    -- Even simpler: pick cols 0..3 for N11, cols 4..7 for (N12 top, N13 top), cols 12..13 for N12 bottom (G1 on [0,1]: [[1,1],[0,1]]⁻¹ = [[1,-1],[0,1]]),
    -- and cols 8, 11 for N13 bottom (H1 on [0,3]: I_2), and subtract E_w 0 terms!
    let B : Matrix (Fin 20) (Fin 12) F10007 :=
      Matrix.of fun r c =>
        -- c ∈ 0..3: identity on r ∈ 0..3 (minus 2* on N12, minus 4* on N13? No, B multiplies on the RIGHT, so cols of B!)
        -- Wait: (A * B) i c = ∑_r A i r * B r c = δ_{i, c}.
        -- So for each c ∈ Fin 12, column c of B is a vector v ∈ F^20 with A * v = e_c!
        if c.1 < 4 then
          -- Want E_w 0 * v = e_c, and N12 * v = 0, N13 * v = 0!
          -- Wait: if v = e_c (on block 0), then E_w 0 * v = e_c, N12 * v = 2 * e_c, N13 * v = 4 * e_c.
          -- To cancel 2 * e_c on N12 and 4 * e_c on N13, we just subtract 2*(B col (4+c)) + 4*(B col (8+c))!
          -- Let's define the 8 basis columns for c ∈ 4..11 FIRST (zero on block 0!), then c ∈ 0..3!
          0
        else 0
    -- Define the 8 vectors v4..v11 (all zero on block 0 = cols 0..3!)
    let v : Fin 12 → Fin 20 → F10007 := fun c =>
      match c.1 with
      -- c = 4: N12 row 0 = 1 (via block 1, killing G1 r1, H1 r0, H1 r1): [0, 2, -1, 0] on block 1 (cols 4..7)
      | 4 => fun r => if r.1 = 5 then 2 else if r.1 = 6 then -1 else 0
      -- c = 5: N12 row 1 = 1 (via block 1, killing G1 r0, H1 r0, H1 r1): [0, -1, 1, 0] on block 1 (cols 4..7)
      | 5 => fun r => if r.1 = 5 then -1 else if r.1 = 6 then 1 else 0
      -- c = 6: N12 row 2 = 1 (via block 3 = cols 12..15, killing G1 r1): [1, 0, 0, 0] on block 3 (col 12)!
      -- Wait: G1 * [1,0,0,0]^T = [1, 0]^T! Instant!
      | 6 => fun r => if r.1 = 12 then 1 else 0
      -- c = 7: N12 row 3 = 1 (via block 3 = cols 12..15, killing G1 r0): [-1, 1, 0, 0] on block 3 (cols 12..13)!
      -- G1 * [-1,1,0,0]^T = [0, 1]^T! Instant!
      | 7 => fun r => if r.1 = 12 then -1 else if r.1 = 13 then 1 else 0
      -- c = 8: N13 row 0 = 1 (via block 1, killing G1 r0, G1 r1, H1 r1): [1, -2, 1, 0] on block 1 (cols 4..7)!
      | 8 => fun r => if r.1 = 4 then 1 else if r.1 = 5 then -2 else if r.1 = 6 then 1 else 0
      -- c = 9: N13 row 1 = 1 (via block 1, killing G1 r0, G1 r1, H1 r0): [0, 1, -2, 1] on block 1 (cols 4..7)!
      | 9 => fun r => if r.1 = 5 then 1 else if r.1 = 6 then -2 else if r.1 = 7 then 1 else 0
      -- c = 10: N13 row 2 = 1 (via block 2 = cols 8..11, killing G1 r0, G1 r1, H1 r1): [1, -2, 1, 0] on block 2 (cols 8..11)!
      | 10 => fun r => if r.1 = 8 then 1 else if r.1 = 9 then -2 else if r.1 = 10 then 1 else 0
      -- c = 11: N13 row 3 = 1 (via block 2 = cols 8..11, killing G1 r0, G1 r1, H1 r0): [0, 1, -2, 1] on block 2 (cols 8..11)!
      | 11 => fun r => if r.1 = 9 then 1 else if r.1 = 10 then -2 else if r.1 = 11 then 1 else 0
      | _ => fun _ => 0
    -- Now c ∈ 0..3: e_c - 2 * v(4+c) - 4 * v(8+c)!
    let B' : Matrix (Fin 20) (Fin 12) F10007 := fun r c =>
      if h : c.1 < 4 then
        (if r.1 = c.1 then 1 else 0) - 2 * v ⟨4 + c.1, by omega⟩ r - 4 * v ⟨8 + c.1, by omega⟩ r
      else v c r
    exact rowDim_eq_of_right_inv _ B' (by decide)
  -- Part (b): Server Round-1 privacy: for all A₁ ⊆ Fin 3 with |A₁| ≥ 2, coeff of E_w 0 in N_A1 is ∈ {3, 5, 6, 7} ≢ 0 (mod 10007)!
  have h2 : ∀ (A₁ : Finset (Fin 3)), 2 ≤ A₁.card →
      let N_A1 : Matrix (Fin 4) (Fin 20) F10007 :=
        (if (0 : Fin 3) ∈ A₁ then N11_w else 0) +
        (if (1 : Fin 3) ∈ A₁ then N12_w else 0) +
        (if (2 : Fin 3) ∈ A₁ then N13_w else 0)
      rowDim (stack2 N_A1 (stack2 (E_w 1) (stack2 (E_w 2) (stack2 (E_w 3) (E_w 4))))) = 20 := by
    intro A₁ hA1 N_A1
    -- The 20×20 matrix is block upper-triangular with α * I_4 on block 0 and I_16 on blocks 1..4!
    let α_inv : F10007 :=
      if A₁ = {0, 1} then 3336 else if A₁ = {0, 2} then 4003 else if A₁ = {1, 2} then 1668 else 7148
    let M20 := stack2 N_A1 (stack2 (E_w 1) (stack2 (E_w 2) (stack2 (E_w 3) (E_w 4))))
    -- Explicit right inverse: on cols 0..3, α⁻¹ * e_c; on cols 4..19, e_c - α⁻¹ * (M20[0..3, c])!
    let B20 : Matrix (Fin 20) (Fin 20) F10007 := fun r c =>
      if hr : r.1 < 4 then
        if c.1 < 4 then (if r.1 = c.1 then α_inv else 0)
        else -α_inv * M20 r c
      else if r.1 = c.1 then 1 else 0
    have hmul : M20 * B20 = 1 := by
      have hA_cases : A₁ = {0, 1} ∨ A₁ = {0, 2} ∨ A₁ = {1, 2} ∨ A₁ = {0, 1, 2} := by
        revert A₁ hA1; decide
      rcases hA_cases with rfl | rfl | rfl | rfl <;> decide
    exact rowDim_eq_of_right_inv M20 B20 hmul
  -- Part (c): Joint cluster dimension dim(N_{1,1}, N_{1,2}, U₁, U₂, U₃, U₄) = 12!
  have h3 : rowDim (stack2 N11_w (stack2 N12_w (stack2 (U_w 0) (stack2 (U_w 1) (stack2 (U_w 2) (U_w 3)))))) = 12 := by
    let M16 := stack2 N11_w (stack2 N12_w (stack2 (U_w 0) (stack2 (U_w 1) (stack2 (U_w 2) (U_w 3)))))
    let M12 := stack2 N11_w (stack2 N12_w (stack2 (U_w 0) (U_w 2)))
    -- Show span(M16) = span(M12) (since U_w 1 = 6*G1*N11 - U_w 0 + (N12 top) and U_w 3 = 6*G1*N11 - U_w 2 + (N12 bottom)!)
    -- Actually even simpler: every row of M16 is a linear combination of the 12 rows of M12: M16 = C * M12!
    -- And M12 has an explicit 20×12 right inverse B12 (so rowDim M12 = 12)!
    let C : Matrix (Fin 16) (Fin 12) F10007 :=
      Matrix.of fun r c =>
        if hr1 : r.1 < 10 then (if r.1 = c.1 then 1 else 0)
        else if hr2 : r.1 < 12 then
          let i : Fin 2 := ⟨r.1 - 10, by omega⟩
          if hc1 : c.1 < 4 then 2 * G1_w i ⟨c.1, hc1⟩ - (if c.1 = i.1 then 2 else 0)
          else if hc2 : c.1 < 8 then 2 * G1_w i ⟨c.1 - 4, by omega⟩ + (if c.1 - 4 = i.1 then 1 else 0)
          else if c.1 = 8 + i.1 then -1
          else 0
        else if hr3 : r.1 < 14 then
          if c.1 = r.1 - 2 then 1 else 0
        else
          let i : Fin 2 := ⟨r.1 - 14, by omega⟩
          if hc1 : c.1 < 4 then 2 * G1_w i ⟨c.1, hc1⟩ - (if c.1 = 2 + i.1 then 2 else 0)
          else if hc2 : c.1 < 8 then 2 * G1_w i ⟨c.1 - 4, by omega⟩ + (if c.1 - 4 = 2 + i.1 then 1 else 0)
          else if c.1 = 10 + i.1 then -1
          else 0
    have hCM : M16 = C * M12 := by decide
    -- And M12 has explicit 20×12 right inverse B12 (verified by decide)!
    -- Wait: rows 0..3 = E0; rows 4..5 = 2*E0[0..1] + G1(E1+E2); rows 6..7 = 2*E0[2..3] + G1(E3+E4);
    --       rows 8..9 = G1(N11+N12+E1); rows 10..11 = G1(N11+N12+E3)!
    -- So on block 2 (cols 8..9), [1,0,0,0] and [-1,1,0,0] give rows 4..5 (killing U_w 0 and U_w 2);
    -- on block 4 (cols 16..17), [1,0,0,0] and [-1,1,0,0] give rows 6..7;
    -- on block 1 (cols 4..5) minus block 2 (cols 8..9), give rows 8..9 (U_w 0) while killing N12;
    -- on block 3 (cols 12..13) minus block 4 (cols 16..17), give rows 10..11 (U_w 2) while killing N12!
    let w : Fin 12 → Fin 20 → F10007 := fun c =>
      match c.1 with
      | 4 => fun r => if r.1 = 8 then 1 else 0
      | 5 => fun r => if r.1 = 8 then -1 else if r.1 = 9 then 1 else 0
      | 6 => fun r => if r.1 = 16 then 1 else 0
      | 7 => fun r => if r.1 = 16 then -1 else if r.1 = 17 then 1 else 0
      | 8 => fun r => if r.1 = 4 then 1 else if r.1 = 8 then -1 else 0
      | 9 => fun r => if r.1 = 4 then -1 else if r.1 = 5 then 1 else if r.1 = 8 then 1 else if r.1 = 9 then -1 else 0
      | 10 => fun r => if r.1 = 12 then 1 else if r.1 = 16 then -1 else 0
      | 11 => fun r => if r.1 = 12 then -1 else if r.1 = 13 then 1 else if r.1 = 16 then 1 else if r.1 = 17 then -1 else 0
      | _ => fun _ => 0
    -- For c ∈ 4..7, M12 * w c has 1 at row c, 0 on rows 0..7 \ {c}, and G1[:, c-4] on rows 8..9 and 10..11!
    -- So subtract G1[0, c-4]*w8 + G1[1, c-4]*w9 + G1[0, c-4]*w10 + G1[1, c-4]*w11!
    let w' : Fin 12 → Fin 20 → F10007 := fun c =>
      if h : 4 ≤ c.1 ∧ c.1 < 8 then
        let j : Fin 4 := ⟨c.1 - 4, by omega⟩
        fun r => w c r - G1_w 0 j * (w 8 r + w 10 r) - G1_w 1 j * (w 9 r + w 11 r)
      else w c
    let B12 : Matrix (Fin 20) (Fin 12) F10007 := fun r c =>
      if h : c.1 < 4 then
        let j : Fin 4 := ⟨c.1, h⟩
        (if r.1 = c.1 then 1 else 0) - 2 * w' ⟨4 + c.1, by omega⟩ r -
          3 * G1_w 0 j * (w 8 r + w 10 r) - 3 * G1_w 1 j * (w 9 r + w 11 r)
      else w' c r
    have hM12_dim : rowDim M12 = 12 := rowDim_eq_of_right_inv M12 B12 (by decide)
    -- Show span(M16) = span(M12)!
    have hspan_eq : Submodule.span F10007 (Set.range (fun i : Fin 16 => M16 i)) =
        Submodule.span F10007 (Set.range (fun i : Fin 12 => M12 i)) := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have hrow : M16 i = ∑ k : Fin 12, C i k • M12 k := by
          funext j; rw [hCM]; simp [Matrix.mul_apply]
        dsimp only; rw [hrow]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have : ∃ j : Fin 16, M16 j = M12 i := by
          by_cases h10 : i.1 < 10
          · exact ⟨⟨i.1, by omega⟩, by rw [hCM]; funext col; revert i h10 col; decide⟩
          · exact ⟨⟨i.1 + 2, by omega⟩, by rw [hCM]; funext col; revert i h10 col; decide⟩
        rcases this with ⟨j, hj⟩
        dsimp only; rw [← hj]
        exact Submodule.subset_span ⟨j, rfl⟩
    unfold rowDim at hM12_dim ⊢; rwa [hspan_eq]
  -- Part (d): Relay-1 Round-2 privacy for all ℓ ∈ Fin 4:
  have h4 : ∀ ℓ : Fin 4,
      rowDim (stack2 N11_w (stack2 N12_w (stack2 N13_w (U_w ℓ)))) = 14 ∧ rowDim (U_w ℓ) = 2 := by
    intro ℓ
    have h14 : rowDim (stack2 N11_w (stack2 N12_w (stack2 N13_w (U_w ℓ)))) = 14 := by
      fin_cases ℓ
      · exact rowDim_eq_of_right_inv _ B_rel0 (by decide)
      · exact rowDim_eq_of_right_inv _ B_rel1 (by decide)
      · exact rowDim_eq_of_right_inv _ B_rel2 (by decide)
      · exact rowDim_eq_of_right_inv _ B_rel3 (by decide)
    have hU2 : rowDim (U_w ℓ) = 2 := by
      let B_U : Matrix (Fin 20) (Fin 2) F10007 := fun r c =>
        match ℓ.1 with
        | 0 => B_rel0 r ⟨12 + c.1, by omega⟩
        | 1 => B_rel1 r ⟨12 + c.1, by omega⟩
        | 2 => B_rel2 r ⟨12 + c.1, by omega⟩
        | _ => B_rel3 r ⟨12 + c.1, by omega⟩
      exact rowDim_eq_of_right_inv (U_w ℓ) B_U (by fin_cases ℓ <;> decide)
    exact ⟨h14, hU2⟩
  -- Part (e): Server Round-2 privacy for all ℓ ∈ Fin 4:
  have h5 : ∀ ℓ : Fin 4,
      let N_Al := N11_w + N12_w + E_w ⟨ℓ.1 + 1, by omega⟩
      rowDim (stack2 N_Al (stack2 (N11_w + N12_w) (stack2 (E_w 1) (stack2 (E_w 2) (stack2 (E_w 3) (E_w 4)))))) = 20 ∧
      rowDim N_Al = 4 := by
    intro ℓ
    dsimp only
    let N_Al := N11_w + N12_w + E_w ⟨ℓ.1 + 1, by omega⟩
    let M20 := stack2 (N11_w + N12_w) (stack2 (E_w 1) (stack2 (E_w 2) (stack2 (E_w 3) (E_w 4))))
    have hM20 : rowDim M20 = 20 := by
      have h01 := h2 {0, 1} (by decide)
      simpa only [M20, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
        Fin.reduceEq, or_self, add_zero] using h01
    have h20 : rowDim (stack2 N_Al M20) = 20 := by
      apply le_antisymm
      · calc rowDim (stack2 N_Al M20)
            ≤ Module.finrank F10007 (Fin 20 → F10007) := Submodule.finrank_le _
          _ = 20 := Module.finrank_fin_fun F10007
      · calc 20 = rowDim M20 := hM20.symm
          _ ≤ rowDim (stack2 N_Al M20) := by
            refine Submodule.finrank_mono (Submodule.span_mono ?_)
            rintro _ ⟨i, rfl⟩
            refine ⟨⟨4 + i.1, by omega⟩, ?_⟩
            funext j; simp [stack2]
    have hN4 : rowDim N_Al = 4 := by
      -- On columns 0..3, N_Al = 3 * I_4, so 3336 • (E_w 0)ᵀ is an exact right inverse (3 * 3336 = 10008 ≡ 1 mod 10007)!
      let B4 : Matrix (Fin 20) (Fin 4) F10007 := fun r c => if r.1 = c.1 then 3336 else 0
      exact rowDim_eq_of_right_inv N_Al B4 (by fin_cases ℓ <;> decide)
    exact ⟨h20, hN4⟩
  exact ⟨h1, h2, h3, h4, h5⟩

end Witness52320

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
