import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.RadoAchievability
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulMain
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.ShearerConverse
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Feasibility
import Mathlib.Data.Nat.Log

/-!
# Symmetric Joint Capacity Region, High-`S` Achievability, Blocklength Bounds, and Exact Budgeted Regions

This module formalizes:
- **Theorem 5 Part 1 closure (`thm_rado_achievability_closure`)**: real-budget closure of
  Rado's polytope into `JointCapacityRegion H U T`.
- **Theorem 3 Part 2 (`thm_koszul_scheme_part2_*`)**: high-`S` polynomial achievability at
  `L = (M / gcd(M, n * d)) * d`, the field-independent lower bound under conventions (a) and (b),
  and the exact pre-fixed-field minimum `2 * ⌈log_q(K - 1)⌉` at `(K, 2, 0, K)`.
- **Theorem 1 (`thm_sym_joint`)**: exact 3D `JointCommonCapacityRegion`, exact 2D
  `CommCapacityRegion`, and exact minimum total source key rate for `K_K^{(S)}`.
- **Proposition 1 (`prop_exact_budgeted`)**: exact full budgeted regions for graphs at
  `U = K - 1, T ∈ {K - 3, K - 2}` (plus the reusable `bipartition_cut_bound`).
-/

open scoped BigOperators Polynomial
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

section SymmetricCapacity

lemma I2Cond_comp_left_le {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (f : Ω → α) (φ : α → δ) (g : Ω → β) (h : Ω → γ) :
    I2Cond P (φ ∘ f) g h ≤ I2Cond P f g h := by
  rw [I2Cond_comm, I2Cond_comm P f, I2Cond_eq_sub, I2Cond_eq_sub]
  have hle := H2Cond_comp_right_le P g (fun ω => (f ω, h ω)) (fun p => (φ p.1, p.2))
  have heq : ((fun p : α × γ => (φ p.1, p.2)) ∘ fun ω => (f ω, h ω)) = fun ω => ((φ ∘ f) ω, h ω) := rfl
  rw [heq] at hle
  linarith

lemma H2Cond_unit_right {Ω α : Type*} [Fintype Ω] [Fintype α] (P : ProbDist Ω) (f : Ω → α) :
    H2Cond P f (fun _ => ()) = H2 P f := by
  unfold H2Cond H2
  have h1 : shannonEntropy (P.map (fun ω => (f ω, ()))) = shannonEntropy (P.map f) := by
    have hcomp : (fun ω => (f ω, ())) = (Equiv.prodPUnit α).symm ∘ f := rfl
    rw [hcomp, ← map_comp_eq, shannonEntropy_map_equiv]
  have h2 : shannonEntropy (P.map (fun _ : Ω => ())) = 0 := by
    have hle := shannonEntropy_le_log2_card (P.map (fun _ : Ω => ()))
    have hge := shannonEntropy_nonneg (P.map (fun _ : Ω => ()))
    simp [log2] at hle
    linarith
  linarith

lemma I2Cond_eq_add_sub {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    I2Cond P f g h = H2Cond P f h + H2Cond P g h - H2Cond P (fun ω => (f ω, g ω)) h := by
  unfold I2Cond H2Cond
  have e := H2_comp_equiv P (fun ω => ((f ω, g ω), h ω)) (Equiv.prodAssoc _ _ _)
  change H2 P _ + H2 P _ - H2 P _ - H2 P _ = (H2 P _ - H2 P _) + (H2 P _ - H2 P _) - (H2 P _ - H2 P _)
  have e' : H2 P (fun ω => (f ω, g ω, h ω)) = H2 P (fun ω => ((f ω, g ω), h ω)) := e
  linarith

lemma Hq_nonneg {Ω α : Type*} [Fintype Ω] [Fintype α] (q : ℕ) (hq : 2 ≤ q) (P : ProbDist Ω) (f : Ω → α) :
    0 ≤ Hq q P f :=
  div_nonneg (H2_nonneg P f) (le_of_lt (log2_pos_of_two_le hq))

lemma H2Cond_sub_of_sum_zero {Ω β G : Type*} [Fintype Ω] [Fintype β] [Fintype G] [AddCommGroup G]
    (P : ProbDist Ω) (f g : Ω → G) (h : Ω → β) (hsum : H2Cond P (fun ω => f ω + g ω) h = 0) :
    H2Cond P f (fun ω => (g ω, h ω)) = 0 := by
  have h1 : H2Cond P (fun ω => f ω + g ω) (fun ω => (g ω, h ω)) = 0 := by
    have hle := H2Cond_comp_right_le P (fun ω => f ω + g ω) (fun ω => (g ω, h ω)) Prod.snd
    exact le_antisymm (hle.trans (le_of_eq hsum)) (H2Cond_nonneg _ _ _)
  have hcomp : f = (fun p : G × (G × β) => p.1 - p.2.1) ∘ (fun ω => (f ω + g ω, (g ω, h ω))) := by
    funext ω; simp
  have h0 : H2Cond P ((fun p : G × (G × β) => p.1 - p.2.1) ∘ (fun ω => (f ω + g ω, (g ω, h ω))))
      (fun ω => (f ω + g ω, (g ω, h ω))) = 0 := H2Cond_zero_of_func P _ _
  rw [← hcomp] at h0
  exact H2Cond_zero_of_trans P f (fun ω => f ω + g ω) (fun ω => (g ω, h ω)) h0 h1

/-! ### 0. Reusable Bipartition Cut Key-Rate Bound -/

set_option maxHeartbeats 800000 in
/-- Bipartition cut bound (from Theorem 4 proof): for any valid scheme on `H`, coalition `|C| ≤ T`,
    survivor set `|A| ≥ U`, and nontrivial bipartition `P ⊔ Q = A \ C`, the crossing edges
    `J := {e ∈ E_C : e ∩ P ≠ ∅ ∧ e ∩ Q ≠ ∅}` satisfy `∑_{e ∈ J} H_q(Z_e) ≥ L`. -/
lemma bipartition_cut_bound {K U T : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U T) (hvalid : sch.IsValid)
    (C : Finset (Fin K)) (hCT : C.card ≤ T) (A : Finset (Fin K)) (hA : U ≤ A.card)
    (P Q : Finset (Fin K)) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hdisj : Disjoint P Q) (hPQ : P ∪ Q = A \ C) :
    (sch.L : ℝ) ≤
      ∑ e ∈ (Finset.univ : Finset ↥H.edges).filter
        (fun e => Disjoint e.1 C ∧ ¬ Disjoint e.1 P ∧ ¬ Disjoint e.1 Q),
        Hq sch.q sch.dist (sch.Z e) := by
  classical
  have hq_posR : (0 : ℝ) < (sch.q : ℝ) := by exact_mod_cast (show 0 < sch.q by have := sch.two_le_q; omega)
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hPsub : P ⊆ A \ C := by rw [← hPQ]; exact Finset.subset_union_left
  have hQsub : Q ⊆ A \ C := by rw [← hPQ]; exact Finset.subset_union_right
  have hPC : Disjoint P C := Disjoint.mono_left hPsub disjoint_sdiff_self_left
  have hQC : Disjoint Q C := Disjoint.mono_left hQsub disjoint_sdiff_self_left
  have hPA : P ⊆ A := hPsub.trans Finset.sdiff_subset
  have hQA : Q ⊆ A := hQsub.trans Finset.sdiff_subset
  let J : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ ¬ Disjoint e.1 P ∧ ¬ Disjoint e.1 Q
  let eP : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ ¬ Disjoint e.1 P ∧ Disjoint e.1 Q
  let eQ : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ Disjoint e.1 P ∧ ¬ Disjoint e.1 Q
  let pIdx : Finset (PrimIdx H) := P.image Sum.inl ∪ eP.image Sum.inr
  let qIdx : Finset (PrimIdx H) := Q.image Sum.inl ∪ eQ.image Sum.inr
  let cIdx : Finset (PrimIdx H) := SecAggScheme.DIdx H C ∪ J.image Sum.inr
  have hsep : pIdx ∩ qIdx ⊆ cIdx := by
    intro idx hidx
    rcases Finset.mem_inter.mp hidx with ⟨hp, hq⟩
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨v, hv, heq⟩
      exact absurd (Sum.inl.inj heq ▸ hu) (Finset.disjoint_left.mp hdisj.symm hv)
    · rcases Finset.mem_image.mp hp with ⟨_, _, h1⟩
      rcases Finset.mem_image.mp hq with ⟨_, _, h2⟩
      exact absurd (h1.trans h2.symm) Sum.inl_ne_inr
    · rcases Finset.mem_image.mp hp with ⟨_, _, h1⟩
      rcases Finset.mem_image.mp hq with ⟨_, _, h2⟩
      exact absurd (h1.trans h2.symm) Sum.inr_ne_inl
    · rcases Finset.mem_image.mp hp with ⟨e1, he1, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨e2, he2, heq⟩
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp (Sum.inr.inj heq ▸ he2)).2
      exact absurd h2.2.1 h1.2.1
  -- Conditional independence of `(Σ_P, X_P, Y_P^A)` and `(Σ_Q, X_Q, Y_Q^A)` given `(D_C, Z_J)`!
  let projP : (∀ i : ↥(pIdx ∪ cIdx), sch.PrimCoord i.1) →
      (Fin sch.L → sch.F) × (∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1) :=
    fun r =>
      (fun l => ∑ k ∈ P.attach, r ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩ l,
       fun k => sch.enc1 k.1 (r ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩)
         (fun e => r ⟨Sum.inr e.1, by
           by_cases hC : Disjoint e.1.1 C
           · by_cases hQ' : Disjoint e.1.1 Q
             · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩, hQ'⟩)))
             · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩, hQ'⟩)))
           · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
               (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩))))⟩),
       fun k => sch.enc2 A hA k.1 (hPA k.2)
         (r ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩)
         (fun e => r ⟨Sum.inr e.1, by
           by_cases hC : Disjoint e.1.1 C
           · by_cases hQ' : Disjoint e.1.1 Q
             · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩, hQ'⟩)))
             · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩, hQ'⟩)))
           · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
               (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩))))⟩))
  let projQ : (∀ i : ↥(qIdx ∪ cIdx), sch.PrimCoord i.1) →
      (Fin sch.L → sch.F) × (∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1) :=
    fun r =>
      (fun l => ∑ k ∈ Q.attach, r ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩ l,
       fun k => sch.enc1 k.1 (r ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩)
         (fun e => r ⟨Sum.inr e.1, by
           by_cases hC : Disjoint e.1.1 C
           · by_cases hP' : Disjoint e.1.1 P
             · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hP', Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩⟩)))
             · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hP', Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩⟩)))
           · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
               (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩))))⟩),
       fun k => sch.enc2 A hA k.1 (hQA k.2)
         (r ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩)
         (fun e => r ⟨Sum.inr e.1, by
           by_cases hC : Disjoint e.1.1 C
           · by_cases hP' : Disjoint e.1.1 P
             · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hP', Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩⟩)))
             · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hP', Finset.not_disjoint_iff.mpr ⟨k.1, e.2, k.2⟩⟩)))
           · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
               (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩))))⟩))
  let VP (ω : sch.Omega) := (sch.XSet P ω, fun k : ↥P => sch.Y A hA k.1 (hPA k.2) ω)
  let VQ (ω : sch.Omega) := (sch.XSet Q ω, fun k : ↥Q => sch.Y A hA k.1 (hQA k.2) ω)
  let CZ (ω : sch.Omega) := restrictTuple (fun i ω => ω i) cIdx ω
  have hind : I2Cond sch.dist (fun ω => (sch.Sigma P ω, VP ω)) (fun ω => (sch.Sigma Q ω, VQ ω)) CZ = 0 := by
    have h1 := I2Cond_piDist_eq_zero (D := sch.primDist) (S₁ := pIdx ∪ cIdx) (S₂ := qIdx ∪ cIdx)
      (S₃ := cIdx) (by
        intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h2 with h2 | h2
          · exact hsep (Finset.mem_inter.mpr ⟨h1, h2⟩)
          · exact h2
        · exact h1) projP projQ
    have hp : (fun ω => projP (restrictTuple (fun i ω => ω i) (pIdx ∪ cIdx) ω)) = fun ω => (sch.Sigma P ω, VP ω) := by
      funext ω; ext
      · dsimp only [projP, SecAggScheme.Sigma, SecAggScheme.W, restrictTuple]
        exact Finset.sum_attach P (fun k => ω (Sum.inl k) _)
      · rfl
      · rfl
    have hq : (fun ω => projQ (restrictTuple (fun i ω => ω i) (qIdx ∪ cIdx) ω)) = fun ω => (sch.Sigma Q ω, VQ ω) := by
      funext ω; ext
      · dsimp only [projQ, SecAggScheme.Sigma, SecAggScheme.W, restrictTuple]
        exact Finset.sum_attach Q (fun k => ω (Sum.inl k) _)
      · rfl
      · rfl
    simpa [SecAggScheme.dist_eq_piDist, hp, hq, CZ] using h1
  -- Hence `I2Cond sch.dist (sch.Sigma P) (sch.Sigma Q) (fun ω => (VP ω, VQ ω, CZ ω)) = 0`!
  have hind_sig : I2Cond sch.dist (sch.Sigma P) (sch.Sigma Q) (fun ω => (VP ω, VQ ω, CZ ω)) = 0 := by
    have h1 : I2Cond sch.dist (sch.Sigma P) (sch.Sigma Q) (fun ω => (VP ω, VQ ω, CZ ω)) ≤
        I2Cond sch.dist (fun ω => (sch.Sigma P ω, VP ω)) (fun ω => (sch.Sigma Q ω, VQ ω)) CZ := by
      have ha : H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, CZ ω)) ≤
          H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, CZ ω)) :=
        H2Cond_comp_right_le sch.dist _ (fun ω => (VP ω, VQ ω, CZ ω)) (fun p => (p.1, p.2.2))
      have hb : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, (VP ω, VQ ω, CZ ω))) =
          H2Cond sch.dist (sch.Sigma P) (fun ω => ((sch.Sigma Q ω, VQ ω), (VP ω, CZ ω))) := by
        unfold H2Cond
        have e1 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma P ω, (sch.Sigma Q ω, (VP ω, VQ ω, CZ ω))))
          { toFun := fun p => (p.1, ((p.2.1, p.2.2.2.1), (p.2.2.1, p.2.2.2.2)))
            invFun := fun p => (p.1, (p.2.1.1, (p.2.2.1, p.2.1.2, p.2.2.2)))
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have e2 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma Q ω, (VP ω, VQ ω, CZ ω)))
          { toFun := fun p => ((p.1, p.2.2.1), (p.2.1, p.2.2.2))
            invFun := fun p => (p.1.1, (p.2.1, p.1.2, p.2.2))
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
        rw [← e1, ← e2]; rfl
      have hc : I2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, VQ ω)) (fun ω => (VP ω, CZ ω)) ≤
          I2Cond sch.dist (fun ω => (sch.Sigma P ω, VP ω)) (fun ω => (sch.Sigma Q ω, VQ ω)) CZ := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (fun ω => (sch.Sigma P ω, VP ω)), I2Cond_eq_sub, I2Cond_eq_sub]
        have hle1 : H2Cond sch.dist (fun ω => (sch.Sigma Q ω, VQ ω)) (fun ω => (VP ω, CZ ω)) ≤
            H2Cond sch.dist (fun ω => (sch.Sigma Q ω, VQ ω)) CZ :=
          H2Cond_comp_right_le sch.dist _ _ Prod.snd
        have heq2 : H2Cond sch.dist (fun ω => (sch.Sigma Q ω, VQ ω)) (fun ω => (sch.Sigma P ω, (VP ω, CZ ω))) =
            H2Cond sch.dist (fun ω => (sch.Sigma Q ω, VQ ω)) (fun ω => ((sch.Sigma P ω, VP ω), CZ ω)) := by
          unfold H2Cond
          have e1 := H2_comp_equiv sch.dist (fun ω => ((sch.Sigma Q ω, VQ ω), (sch.Sigma P ω, (VP ω, CZ ω))))
            { toFun := fun p => (p.1, ((p.2.1, p.2.2.1), p.2.2.2))
              invFun := fun p => (p.1, (p.2.1.1, (p.2.1.2, p.2.2)))
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have e2 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma P ω, (VP ω, CZ ω)))
            { toFun := fun p => ((p.1, p.2.1), p.2.2)
              invFun := fun p => (p.1.1, (p.1.2, p.2))
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
          rw [← e1, ← e2]; rfl
        linarith
      have hd : I2Cond sch.dist (sch.Sigma P) (sch.Sigma Q) (fun ω => (VP ω, VQ ω, CZ ω)) ≤
          I2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, VQ ω)) (fun ω => (VP ω, CZ ω)) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]; linarith
      linarith
    exact le_antisymm (h1.trans (le_of_eq hind)) (I2Cond_nonneg _ _ _ _)
  -- Also `H2Cond (Σ_P + Σ_Q) (VP, VQ, CZ) = 0` by decodability on `A, A` (since `CZ` contains `D_C`, which determines `X_C, Y_C^A, W_C`)!
  have hdec0 : H2Cond sch.dist (fun ω => fun l => sch.Sigma P ω l + sch.Sigma Q ω l) (fun ω => (VP ω, VQ ω, CZ ω)) = 0 := by
    have hdec := hvalid.1 A A hA Finset.Subset.rfl hA
    unfold HqCond at hdec
    have hdec2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) = 0 :=
      (div_eq_zero_iff.mp hdec).resolve_right (ne_of_gt hqpos)
    -- `Σ_A = Σ_P + Σ_Q + Σ_{A ∩ C}`, and `(VP, VQ, CZ)` determines `(X_A, Y_A^A)` and `Σ_{A ∩ C}`!
    let getXY : ((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) ×
        ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) ×
        (∀ i : ↥cIdx, sch.PrimCoord i.1) →
        (∀ k : ↥A, sch.XType k.1) × (∀ k : ↥A, sch.YType A hA k.1) :=
      fun p =>
        (fun k =>
          if hkC : k.1 ∈ C then
            sch.enc1 k.1 (p.2.2 ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkC))⟩)
              (fun e => p.2.2 ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, hkC⟩⟩)))⟩)
          else if hkP : k.1 ∈ P then p.1.1 ⟨k.1, hkP⟩
          else p.2.1.1 ⟨k.1, (Finset.mem_union.mp (hPQ.symm ▸ Finset.mem_sdiff.mpr ⟨k.2, hkC⟩)).resolve_left hkP⟩,
         fun k =>
          if hkC : k.1 ∈ C then
            sch.enc2 A hA k.1 k.2 (p.2.2 ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkC))⟩)
              (fun e => p.2.2 ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, hkC⟩⟩)))⟩)
          else if hkP : k.1 ∈ P then p.1.2 ⟨k.1, hkP⟩
          else p.2.1.2 ⟨k.1, (Finset.mem_union.mp (hPQ.symm ▸ Finset.mem_sdiff.mpr ⟨k.2, hkC⟩)).resolve_left hkP⟩)
    have hcomp_XY : (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) = getXY ∘ (fun ω => (VP ω, VQ ω, CZ ω)) := by
      funext ω; ext k
      · dsimp only [Function.comp, getXY, SecAggScheme.XSet, SecAggScheme.X, VP, VQ, CZ, restrictTuple]
        split_ifs <;> rfl
      · dsimp only [Function.comp, getXY, SecAggScheme.YSet, SecAggScheme.Y, VP, VQ, CZ, restrictTuple]
        split_ifs <;> rfl
    have hSigA0 : H2Cond sch.dist (sch.Sigma A) (fun ω => (VP ω, VQ ω, CZ ω)) = 0 := by
      have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A) (fun ω => (VP ω, VQ ω, CZ ω)) getXY
      rw [← hcomp_XY] at hle
      exact le_antisymm (hle.trans (le_of_eq hdec2)) (H2Cond_nonneg _ _ _)
    -- `Σ_P + Σ_Q = Σ_A - Σ_{A ∩ C}` is a function of `(Σ_A, (VP, VQ, CZ))`!
    have hsum_eq : (fun ω => fun l => sch.Sigma P ω l + sch.Sigma Q ω l) =
        (fun p : (Fin sch.L → sch.F) × _ => fun l => p.1 l - ∑ k ∈ (A ∩ C).attach,
          p.2.2.2 ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp k.2).2))⟩ l) ∘
        (fun ω => (sch.Sigma A ω, (VP ω, VQ ω, CZ ω))) := by
      funext ω l
      dsimp only [Function.comp, SecAggScheme.Sigma, CZ, restrictTuple]
      have hA_split : ∑ k ∈ A, sch.W k ω l = (∑ k ∈ P, sch.W k ω l) + (∑ k ∈ Q, sch.W k ω l) + ∑ k ∈ A ∩ C, sch.W k ω l := by
        have hEqA : A = (P ∪ Q) ∪ (A ∩ C) := by
          rw [hPQ]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hdisj_AC : Disjoint (P ∪ Q) (A ∩ C) := by
          rw [hPQ]; exact Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
        conv_lhs => rw [hEqA]
        rw [Finset.sum_union hdisj_AC, Finset.sum_union hdisj]
      have hatt : ∑ k ∈ (A ∩ C).attach, ω (Sum.inl k.1) l = ∑ k ∈ A ∩ C, sch.W k ω l := by
        simpa [SecAggScheme.W] using Finset.sum_attach (A ∩ C) (fun k => sch.W k ω l)
      rw [hA_split, hatt]; ring
    exact H2Cond_zero_of_trans sch.dist (fun ω => fun l => sch.Sigma P ω l + sch.Sigma Q ω l)
      (sch.Sigma A) (fun ω => (VP ω, VQ ω, CZ ω))
      (by
        rw [hsum_eq]
        exact H2Cond_zero_of_func sch.dist (fun ω => (sch.Sigma A ω, (VP ω, VQ ω, CZ ω))) _)
      hSigA0
  -- Since `Σ_P ⊥ Σ_Q | (VP, VQ, CZ)` and `Σ_P + Σ_Q` is deterministic given `(VP, VQ, CZ)`, `H2Cond Σ_P (VP, VQ, CZ) = 0`!
  have hSigP_zero : H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, CZ ω)) = 0 := by
    have hdetQ : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, (VP ω, VQ ω, CZ ω))) = 0 :=
      H2Cond_sub_of_sum_zero sch.dist (sch.Sigma P) (sch.Sigma Q) (fun ω => (VP ω, VQ ω, CZ ω)) hdec0
    rw [I2Cond_eq_sub] at hind_sig
    linarith
  -- On the other hand, by security (`hvalid.2`), `H_q(Σ_P | VP, VQ, D_C) ≥ H_q(Σ_P | X_all, Y_A^A, Σ_{A \ C}, D_C) = L`!
  have hSigP_sec : (sch.L : ℝ) * log2 sch.q ≤ H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, sch.D C ω)) := by
    have hsec := hvalid.2 A C hA hCT
    unfold IqCond at hsec
    have hsec2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
        (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
        (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 :=
      (div_eq_zero_iff.mp hsec).resolve_right (ne_of_gt hqpos)
    have hI0 : I2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω)) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 := by
      have hle1 : I2Cond sch.dist (sch.Sigma P) (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
          (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
            (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
            (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
        have hcomp : sch.Sigma P = (fun w : ∀ _ : ↥(Hypergraph.honestUsers C), Fin sch.L → sch.F =>
            fun l => ∑ k ∈ P.attach, w ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hPC k.2⟩⟩ l) ∘
            sch.WSet (Hypergraph.honestUsers C) := by
          funext ω l; dsimp only [Function.comp, SecAggScheme.Sigma, SecAggScheme.WSet]
          exact (Finset.sum_attach P (fun k => sch.W k ω l)).symm
        rw [hcomp]; exact I2Cond_comp_left_le _ _ _ _ _
      have hle2 : I2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω)) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
          I2Cond sch.dist (sch.Sigma P) (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
            (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
        have hcomp : (fun ω => (VP ω, VQ ω)) =
            (fun p : (∀ k, sch.XType k) × (∀ k : ↥A, sch.YType A hA k.1) =>
              ((fun k : ↥P => p.1 k.1, fun k : ↥P => p.2 ⟨k.1, hPA k.2⟩),
               (fun k : ↥Q => p.1 k.1, fun k : ↥Q => p.2 ⟨k.1, hQA k.2⟩))) ∘
            (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω)) := by funext ω; rfl
        rw [hcomp, I2Cond_comm, I2Cond_comm sch.dist (sch.Sigma P)]
        exact I2Cond_comp_left_le _ _ _ _ _
      exact le_antisymm (hle2.trans (hle1.trans (le_of_eq hsec2))) (I2Cond_nonneg _ _ _ _)
    -- `H(Σ_P | Σ_{A \ C}, D_C) = L` because `Σ_P` and `Σ_Q` are independent uniform given `D_C`!
    have hSig_PQ : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = (sch.L : ℝ) * log2 sch.q := by
      have hPQ_bij : H2Cond sch.dist (fun ω => (sch.Sigma P ω, sch.Sigma (A \ C) ω)) (sch.D C) =
          H2Cond sch.dist (fun ω => (sch.Sigma P ω, sch.Sigma Q ω)) (sch.D C) := by
        unfold H2Cond
        let e : (Fin sch.L → sch.F) × (Fin sch.L → sch.F) ≃ (Fin sch.L → sch.F) × (Fin sch.L → sch.F) :=
          { toFun := fun p => (p.1, fun l => p.2 l - p.1 l)
            invFun := fun p => (p.1, fun l => p.1 l + p.2 l)
            left_inv := fun p => by ext l <;> simp
            right_inv := fun p => by ext l <;> simp }
        have hcomp : (fun ω => ((sch.Sigma P ω, sch.Sigma Q ω), sch.D C ω)) =
            (Equiv.prodCongr e (Equiv.refl _)) ∘ (fun ω => ((sch.Sigma P ω, sch.Sigma (A \ C) ω), sch.D C ω)) := by
          funext ω
          refine Prod.ext (Prod.ext rfl ?_) rfl
          funext l
          change sch.Sigma Q ω l = sch.Sigma (A \ C) ω l - sch.Sigma P ω l
          dsimp only [SecAggScheme.Sigma]; rw [← hPQ, Finset.sum_union hdisj]; ring
        rw [hcomp, H2_comp_equiv]
      have hP_D : H2Cond sch.dist (sch.Sigma P) (sch.D C) = (sch.L : ℝ) * log2 sch.q := by
        have h := sch.HqCond_Sigma_D C P hP hPC; unfold HqCond at h; exact (div_eq_iff (ne_of_gt hqpos)).mp h
      have hQ_D : H2Cond sch.dist (sch.Sigma Q) (sch.D C) = (sch.L : ℝ) * log2 sch.q := by
        have h := sch.HqCond_Sigma_D C Q hQ hQC; unfold HqCond at h; exact (div_eq_iff (ne_of_gt hqpos)).mp h
      have hAC_D : H2Cond sch.dist (sch.Sigma (A \ C)) (sch.D C) = (sch.L : ℝ) * log2 sch.q := by
        have h := sch.HqCond_Sigma_D C (A \ C) (by rw [← hPQ]; exact hP.mono Finset.subset_union_left) disjoint_sdiff_self_left
        unfold HqCond at h; exact (div_eq_iff (ne_of_gt hqpos)).mp h
      have hPQ_D : H2Cond sch.dist (fun ω => (sch.Sigma P ω, sch.Sigma Q ω)) (sch.D C) = 2 * (sch.L : ℝ) * log2 sch.q := by
        have h1 := I2Cond_piDist_eq_zero (D := sch.primDist) (S₁ := P.image Sum.inl) (S₂ := Q.image Sum.inl)
          (S₃ := SecAggScheme.DIdx H C) (by
            intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
            rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨v, hv, heq⟩
            exact absurd (Sum.inl.inj heq ▸ hu) (Finset.disjoint_left.mp hdisj.symm hv))
          (fun r l => ∑ k ∈ P.attach, r ⟨Sum.inl k.1, Finset.mem_image_of_mem _ k.2⟩ l)
          (fun r l => ∑ k ∈ Q.attach, r ⟨Sum.inl k.1, Finset.mem_image_of_mem _ k.2⟩ l)
        -- Explicit bijection between `restrictTuple (DIdx H C)` and `D C`:
        let dEquiv : (∀ i : ↥(SecAggScheme.DIdx H C), sch.PrimCoord i.1) ≃
            ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) :=
          { toFun := fun r =>
              (fun c => r ⟨Sum.inl c.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ c.2)⟩,
               fun e => r ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩))⟩)
            invFun := fun d i => match h : i.1 with
              | Sum.inl k => d.1 ⟨k, by
                  rcases Finset.mem_union.mp i.2 with h1 | h1
                  · rcases Finset.mem_image.mp h1 with ⟨c, hc, h2⟩; exact (Sum.inl.inj (h2.trans h)) ▸ hc
                  · rcases Finset.mem_image.mp h1 with ⟨_, _, h2⟩; exact absurd (h2.trans h) Sum.inr_ne_inl⟩
              | Sum.inr e => d.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, by
                  rcases Finset.mem_union.mp i.2 with h1 | h1
                  · rcases Finset.mem_image.mp h1 with ⟨_, _, h2⟩; exact absurd (h2.trans h) Sum.inl_ne_inr
                  · rcases Finset.mem_image.mp h1 with ⟨e', he', h2⟩
                    exact (Sum.inr.inj (h2.trans h)) ▸ (Finset.mem_filter.mp he').2⟩⟩
            left_inv := fun r => by funext ⟨i_val, hi⟩; cases i_val <;> rfl
            right_inv := fun d => by ext <;> rfl }
        have hdEquiv_eq : sch.D C = dEquiv ∘ restrictTuple (fun i ω => ω i) (SecAggScheme.DIdx H C) := by
          funext ω; rfl
        have hI_D : I2Cond sch.dist (sch.Sigma P) (sch.Sigma Q) (sch.D C) = 0 := by
          rw [sch.dist_eq_piDist]
          let fP : sch.Omega → Fin sch.L → sch.F := fun ω l => ∑ k ∈ P.attach, ω (Sum.inl k.1) l
          let fQ : sch.Omega → Fin sch.L → sch.F := fun ω l => ∑ k ∈ Q.attach, ω (Sum.inl k.1) l
          let fD : sch.Omega → ∀ i : ↥(SecAggScheme.DIdx H C), sch.PrimCoord i.1 :=
            restrictTuple (fun i ω => ω i) (SecAggScheme.DIdx H C)
          have hP_eq : sch.Sigma P = fP := by
            funext ω l; dsimp only [fP, SecAggScheme.Sigma, SecAggScheme.W]; exact (Finset.sum_attach P _).symm
          have hQ_eq : sch.Sigma Q = fQ := by
            funext ω l; dsimp only [fQ, SecAggScheme.Sigma, SecAggScheme.W]; exact (Finset.sum_attach Q _).symm
          have hD_eq : sch.D C = dEquiv ∘ fD := hdEquiv_eq
          rw [hP_eq, hQ_eq, hD_eq]
          unfold I2Cond
          have ha1 : H2 (piDist sch.primDist) (fun ω => (fP ω, (dEquiv ∘ fD) ω)) =
              H2 (piDist sch.primDist) (fun ω => (fP ω, fD ω)) :=
            H2_comp_equiv (piDist sch.primDist) (fun ω => (fP ω, fD ω)) (Equiv.prodCongr (Equiv.refl _) dEquiv)
          have ha2 : H2 (piDist sch.primDist) (fun ω => (fQ ω, (dEquiv ∘ fD) ω)) =
              H2 (piDist sch.primDist) (fun ω => (fQ ω, fD ω)) :=
            H2_comp_equiv (piDist sch.primDist) (fun ω => (fQ ω, fD ω)) (Equiv.prodCongr (Equiv.refl _) dEquiv)
          have ha3 : H2 (piDist sch.primDist) (fun ω => (fP ω, fQ ω, (dEquiv ∘ fD) ω)) =
              H2 (piDist sch.primDist) (fun ω => (fP ω, fQ ω, fD ω)) :=
            H2_comp_equiv (piDist sch.primDist) (fun ω => (fP ω, fQ ω, fD ω))
              (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) dEquiv))
          have ha4 : H2 (piDist sch.primDist) (dEquiv ∘ fD) = H2 (piDist sch.primDist) fD :=
            H2_comp_equiv (piDist sch.primDist) fD dEquiv
          rw [ha1, ha2, ha3, ha4]
          exact h1
        rw [I2Cond_eq_sub] at hI_D
        have hch := H2Cond_pair_left sch.dist (sch.Sigma P) (sch.Sigma Q) (sch.D C)
        linarith
      have hchain := H2Cond_pair_left sch.dist (sch.Sigma P) (sch.Sigma (A \ C)) (sch.D C)
      linarith
    have hle_drop : H2Cond sch.dist (sch.Sigma P) (fun ω => ((VP ω, VQ ω), (sch.Sigma (A \ C) ω, sch.D C ω))) ≤
        H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, sch.D C ω)) :=
      H2Cond_comp_right_le sch.dist (sch.Sigma P) (fun ω => ((VP ω, VQ ω), (sch.Sigma (A \ C) ω, sch.D C ω)))
        (fun p => (p.1.1, p.1.2, p.2.2))
    rw [I2Cond_eq_sub] at hI0
    linarith
  -- Finally, `∑_{e ∈ J} H2(Z_e) ≥ H2(Z_J) ≥ H2Cond Σ_P (VP, VQ, D_C) - H2Cond Σ_P (VP, VQ, D_C, Z_J) = L * log2 q`!
  have hCZ_eq : H2Cond sch.dist (sch.Sigma P) (fun ω => ((VP ω, VQ ω, sch.D C ω), fun e : ↥J => sch.Z e.1 ω)) = 0 := by
    let toCZ : (((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) ×
        ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) ×
        ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1))) ×
        (∀ e : ↥J, sch.KeyType e.1) →
        ((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) ×
        ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) ×
        (∀ i : ↥cIdx, sch.PrimCoord i.1) :=
      fun p => (p.1.1, p.1.2.1, fun i => match h : i.1 with
        | Sum.inl k => p.1.2.2.1 ⟨k, by
            rcases Finset.mem_union.mp i.2 with h1 | h1
            · rcases Finset.mem_union.mp h1 with h2 | h2
              · rcases Finset.mem_image.mp h2 with ⟨c, hc, h3⟩; exact (Sum.inl.inj (h3.trans h)) ▸ hc
              · rcases Finset.mem_image.mp h2 with ⟨_, _, h3⟩; exact absurd (h3.trans h) Sum.inr_ne_inl
            · rcases Finset.mem_image.mp h1 with ⟨_, _, h3⟩; exact absurd (h3.trans h) Sum.inr_ne_inl⟩
        | Sum.inr e =>
            if hC : ¬ Disjoint e.1 C then p.1.2.2.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, hC⟩⟩
            else p.2 ⟨e, by
              rcases Finset.mem_union.mp i.2 with h1 | h1
              · rcases Finset.mem_union.mp h1 with h2 | h2
                · rcases Finset.mem_image.mp h2 with ⟨_, _, h3⟩; exact absurd (h3.trans h) Sum.inl_ne_inr
                · rcases Finset.mem_image.mp h2 with ⟨e', he', h3⟩
                  exact absurd ((Sum.inr.inj (h3.trans h)) ▸ (Finset.mem_filter.mp he').2) hC
              · rcases Finset.mem_image.mp h1 with ⟨e', he', h3⟩; exact (Sum.inr.inj (h3.trans h)) ▸ he'⟩)
    have hcomp : (fun ω => (VP ω, VQ ω, CZ ω)) =
        toCZ ∘ (fun ω => ((VP ω, VQ ω, sch.D C ω), fun e : ↥J => sch.Z e.1 ω)) := by
      funext ω
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext ⟨i_val, hi⟩
      cases i_val with
      | inl k => rfl
      | inr e =>
        change sch.Z e ω = if hC : ¬ Disjoint e.1 C then sch.Z e ω else sch.Z e ω
        split_ifs <;> rfl
    have hle := H2Cond_comp_right_le sch.dist (sch.Sigma P)
      (fun ω => ((VP ω, VQ ω, sch.D C ω), fun e : ↥J => sch.Z e.1 ω)) toCZ
    rw [← hcomp] at hle
    exact le_antisymm (hle.trans (le_of_eq hSigP_zero)) (H2Cond_nonneg _ _ _)
  have hZJ_ge : (sch.L : ℝ) * log2 sch.q ≤ H2 sch.dist (fun ω => fun e : ↥J => sch.Z e.1 ω) := by
    have h1 : H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, sch.D C ω)) -
        H2Cond sch.dist (sch.Sigma P) (fun ω => ((VP ω, VQ ω, sch.D C ω), fun e : ↥J => sch.Z e.1 ω)) ≤
        H2Cond sch.dist (fun ω => fun e : ↥J => sch.Z e.1 ω) (fun ω => (VP ω, VQ ω, sch.D C ω)) := by
      have hI : H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, sch.D C ω)) -
          H2Cond sch.dist (sch.Sigma P) (fun ω => ((VP ω, VQ ω, sch.D C ω), fun e : ↥J => sch.Z e.1 ω)) =
          I2Cond sch.dist (sch.Sigma P) (fun ω => fun e : ↥J => sch.Z e.1 ω) (fun ω => (VP ω, VQ ω, sch.D C ω)) := by
        rw [I2Cond_eq_sub]; congr 1
        unfold H2Cond
        have e1 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma P ω, ((VP ω, VQ ω, sch.D C ω), fun e : ↥J => sch.Z e.1 ω)))
          { toFun := fun p => (p.1, (p.2.2, p.2.1)), invFun := fun p => (p.1, (p.2.2, p.2.1)),
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have e2 := H2_comp_equiv sch.dist (fun ω => ((VP ω, VQ ω, sch.D C ω), fun e : ↥J => sch.Z e.1 ω))
          (Equiv.prodComm _ _)
        change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
        rw [← e1, ← e2]; rfl
      rw [hI, I2Cond_comm, I2Cond_eq_sub]
      linarith [H2Cond_nonneg sch.dist (fun ω => fun e : ↥J => sch.Z e.1 ω)
        (fun ω => (sch.Sigma P ω, (VP ω, VQ ω, sch.D C ω)))]
    have h2 := H2Cond_le sch.dist (fun ω => fun e : ↥J => sch.Z e.1 ω) (fun ω => (VP ω, VQ ω, sch.D C ω))
    linarith
  have hsubadd : H2 sch.dist (fun ω => fun e : ↥J => sch.Z e.1 ω) ≤ ∑ e ∈ J, H2 sch.dist (sch.Z e) := by
    have h1 := H2Cond_restrict_le_sum sch.dist (fun (e : ↥H.edges) ω => sch.Z e ω) (fun _ => ()) J
    have h2 : H2Cond sch.dist (restrictTuple (fun (e : ↥H.edges) ω => sch.Z e ω) J) (fun _ => ()) =
        H2 sch.dist (fun ω => fun e : ↥J => sch.Z e.1 ω) := by
      rw [H2Cond_unit_right]; rfl
    have h3 : ∑ e ∈ J, H2Cond sch.dist (sch.Z e) (fun _ => ()) = ∑ e ∈ J, H2 sch.dist (sch.Z e) :=
      Finset.sum_congr rfl fun e _ => H2Cond_unit_right _ _
    linarith
  have hsum_Hq : ∑ e ∈ J, Hq sch.q sch.dist (sch.Z e) = (∑ e ∈ J, H2 sch.dist (sch.Z e)) / log2 sch.q := by
    unfold Hq; rw [Finset.sum_div]
  rw [hsum_Hq, le_div_iff₀ hqpos]
  linarith

/-! ### 1. Theorem 5 Part 1 Closure: Real Budgets in `radoPolytope` -/

/-- **Theorem 5 Part 1 (Closure)**: Every real budget `Re ∈ radoPolytope H U T a` lies in
    the closure `JointCapacityRegion H U T` at `(1, 1 / (U - T), Re)`. -/
theorem thm_rado_achievability_closure {K U T p : ℕ} [Fact p.Prime] {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (hmin : ∀ e ∈ H.edges, K - U + 1 ≤ e.card)
    (a : Fin K → (ZMod p)ˣ) (ha : Function.Injective a)
    (Re : ↥H.edges → ℝ) (hRe : Re ∈ radoPolytope H U T a) :
    ((1 : ℝ), (1 : ℝ) / ((U - T : ℕ) : ℝ), Re) ∈ JointCapacityRegion H U T := by
  rw [JointCapacityRegion, Metric.mem_closure_iff]
  intro ε hε
  let d : ℕ := U - T
  have hd_pos : 0 < d := by omega
  obtain ⟨B, hB_gt⟩ := exists_nat_gt (1 / (ε * (d : ℝ)))
  let B' : ℕ := max 1 B
  have hB'_pos : 0 < B' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 B)
  have hB'_ge : (1 : ℝ) / (ε * (d : ℝ)) < (B' : ℝ) :=
    lt_of_lt_of_le hB_gt (by exact_mod_cast le_max_right 1 B)
  have hinv_lt : (1 : ℝ) / ((B' * d : ℕ) : ℝ) < ε := by
    rw [Nat.cast_mul, div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε * (d : ℝ))).mp hB'_ge
    linarith
  let r : ↥H.edges → ℕ := fun e => Nat.ceil (((B' * d : ℕ) : ℝ) * Re e)
  let Re' : ↥H.edges → ℝ := fun e => (r e : ℝ) / ((B' * d : ℕ) : ℝ)
  have hRe_le : ∀ e, Re e ≤ Re' e := by
    intro e; dsimp only [Re', r]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((B' * d : ℕ) : ℝ)), mul_comm]
    exact Nat.le_ceil _
  have hRe_diff : ∀ e, Re' e - Re e < ε := by
    intro e
    have hnonneg : 0 ≤ ((B' * d : ℕ) : ℝ) * Re e := mul_nonneg (by positivity) (hRe.1 e)
    have hceil : (r e : ℝ) < ((B' * d : ℕ) : ℝ) * Re e + 1 := Nat.ceil_lt_add_one hnonneg
    have hBd_pos : (0 : ℝ) < ((B' * d : ℕ) : ℝ) := by positivity
    have h1 : Re' e - Re e < 1 / ((B' * d : ℕ) : ℝ) := by
      dsimp only [Re']
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hBd_pos]
      have h2 : (1 / ((B' * d : ℕ) : ℝ) + Re e) * ((B' * d : ℕ) : ℝ) =
          1 + ((B' * d : ℕ) : ℝ) * Re e := by field_simp [ne_of_gt hBd_pos]
      linarith
    exact lt_trans h1 hinv_lt
  have hRe'_mem : Re' ∈ radoPolytope H U T a := by
    refine ⟨fun e => le_trans (hRe.1 e) (hRe_le e), fun C hC F hF => ?_⟩
    exact le_trans (hRe.2 C hC F hF) (Finset.sum_le_sum fun e _ => hRe_le e)
  have hr_eq : ∀ e, (r e : ℝ) = ((B' * (U - T) : ℕ) : ℝ) * Re' e := by
    intro e; dsimp only [Re', d]
    have hBd_ne : (((B' * (U - T) : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hBd_ne]
  obtain ⟨F, _, _, _, t, _, ls, _, _, _, _, _, _, hach⟩ :=
    thm_rado_achievability hTU hUK hmin a ha Re' hRe'_mem B' (le_max_left 1 B) r hr_eq
  refine ⟨(1, 1 / ((U - T : ℕ) : ℝ), Re'), ⟨ls.toSecAggScheme, hach⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, dist_self,
      max_eq_right dist_nonneg, dist_pi_lt_iff hε]
  intro e
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hRe_le e))]
  exact hRe_diff e

/-! ### 2. Symmetric Rate Membership in `radoPolytope` (Double-Counting Proof) -/

/-- Existence of a prime `p > K` and an injective map `Fin K → (ZMod p)ˣ`. -/
lemma exists_prime_eval_points (K : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (a : Fin K → (ZMod p)ˣ), Function.Injective a := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (K + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hunit : K ≤ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]; omega
  let e := (Fintype.equivFin (ZMod p)ˣ).symm
  refine ⟨p, ⟨hp_prime⟩, fun i => e ⟨i.1, by omega⟩, ?_⟩
  intro i j hij
  exact Fin.ext (by simpa using congrArg Fin.val (e.injective hij))

/-- Double-counting lemma: for `K - U + 1 ≤ S ≤ K - T`, the symmetric rate `S / a` lies in
    `radoPolytope (Hypergraph.completeUniform K S _) U T aPt`. -/
theorem symmetric_mem_radoPolytope {K U T S p : ℕ} [Fact p.Prime]
    (hTU : T < U) (hUK : U < K) (hS_low : K - U + 1 ≤ S) (hS_high : S ≤ K - T)
    (aPt : Fin K → (ZMod p)ˣ) (haPt : Function.Injective aPt) :
    let H := Hypergraph.completeUniform K S (by omega)
    let a := Nat.choose (K - T - 1) (S - 1)
    (fun _ : ↥H.edges => (S : ℝ) / (a : ℝ)) ∈ radoPolytope H U T aPt := by
  classical
  intro H a
  let n : ℕ := K - T
  let d : ℕ := U - T
  have hd_pos : 0 < d := by omega
  have ha_pos : 0 < a := Nat.choose_pos (by omega)
  haveI hfin_deg : Module.Finite (ZMod p) (Polynomial.degreeLT (ZMod p) U) := by
    let φ : Polynomial.degreeLT (ZMod p) U →ₗ[ZMod p] (Fin U → ZMod p) :=
      { toFun := fun q j => q.1.coeff j.1, map_add' := fun _ _ => by funext _; simp,
        map_smul' := fun _ _ => by funext _; simp }
    exact Module.Finite.of_injective φ (fun x y h => Subtype.ext (Polynomial.ext fun j => by
      by_cases hj : j < U
      · exact congrFun h ⟨j, hj⟩
      · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp x.2) (by exact_mod_cast not_lt.mp hj)),
            Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp y.2) (by exact_mod_cast not_lt.mp hj))]))
  refine ⟨fun _ => by positivity, fun C hCT F hF => ?_⟩
  let HC := Hypergraph.honestUsers C
  have hHC_card : HC.card = n := by
    dsimp only [HC, Hypergraph.honestUsers, n]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCT]
  let EC : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C
  have hinc_card : ∀ i ∈ HC, (EC.filter fun e : ↥H.edges => i ∈ e.1).card = a := by
    intro i hi
    have hbij : (EC.filter fun e : ↥H.edges => i ∈ e.1).card = ((HC.erase i).powersetCard (S - 1)).card := by
      refine Finset.card_bij (fun e _ => e.1.erase i) ?_ ?_ ?_
      · intro e he
        have he1 := Finset.mem_filter.mp he
        have heDisj := (Finset.mem_filter.mp he1.1).2
        have heCard := (Finset.mem_powersetCard.mp e.2).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem he1.2, heCard]⟩
        have hx1 := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp heDisj hx1.2⟩⟩
      · intro e1 he1 e2 he2 heq
        apply Subtype.ext
        rw [← Finset.insert_erase (Finset.mem_filter.mp he1).2, ← Finset.insert_erase (Finset.mem_filter.mp he2).2, heq]
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hi_not : i ∉ s := fun h => (Finset.mem_erase.mp (hs.1 h)).1 rfl
        have hmemH : insert i s ∈ H.edges :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi_not, hs.2]; omega⟩
        have hdisj : Disjoint (insert i s) C := by
          rw [Finset.disjoint_left]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact (Finset.mem_sdiff.mp hi).2
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hs.1 hxs)).2).2
        refine ⟨⟨insert i s, hmemH⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩,
          Finset.mem_insert_self _ _⟩, Finset.erase_insert hi_not⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi, hHC_card]
  have hsum_edges : (EC \ F).card * S = ∑ i ∈ HC, (a - (F.filter fun e : ↥H.edges => i ∈ e.1).card) := by
    have h1 : (EC \ F).card * S = ∑ e ∈ EC \ F, (HC.filter fun i => i ∈ e.1).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun e he => ?_
      have heDisj : Disjoint e.1 C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
      have hsub : e.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp heDisj hx⟩
      have heq : HC.filter (fun i => i ∈ e.1) = e.1 := by ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [heq, (Finset.mem_powersetCard.mp e.2).2]
    rw [h1]
    have h2 : ∑ e ∈ EC \ F, (HC.filter fun i => i ∈ e.1).card =
        ∑ e ∈ EC \ F, ∑ i ∈ HC, if i ∈ e.1 then 1 else 0 :=
      Finset.sum_congr rfl fun e _ => Finset.card_filter _ _
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.card_filter]
    have hdiff : (EC \ F).filter (fun e => i ∈ e.1) =
        (EC.filter fun e => i ∈ e.1) \ (F.filter fun e => i ∈ e.1) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hsub : (F.filter fun e : ↥H.edges => i ∈ e.1) ⊆ EC.filter (fun e => i ∈ e.1) :=
      fun e he => Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
    rw [hdiff, Finset.card_sdiff_of_subset hsub, hinc_card i hi]
  -- Step 2: For each `i ∈ HC`, prove `|F_i| * d ≤ a * finrank (⨆_{e ∈ F_i} radoV aPt U e.1)`.
  have hper_i : ∀ i ∈ HC,
      let Fi := F.filter (fun e : ↥H.edges => i ∈ e.1)
      let SFi := ⨆ e ∈ Fi, radoV aPt U e.1
      Fi.card * d ≤ a * Module.finrank (ZMod p) SFi := by
    intro i hi Fi SFi
    let H' := HC.erase i
    have hH'_card : H'.card = n - 1 := by rw [Finset.card_erase_of_mem hi, hHC_card]
    let Bs := H'.powersetCard d
    let lagPoly (B : Finset (Fin K)) (b : Fin K) : (ZMod p)[X] := vanishPoly aPt (C ∪ B.erase b)
    have hlag_memW : ∀ B ∈ Bs, ∀ b ∈ B, lagPoly B b ∈ radoW aPt U C := by
      intro B hB b hb
      have hBsub := (Finset.mem_powersetCard.mp hB).1
      have hBcard := (Finset.mem_powersetCard.mp hB).2
      have hdisj : Disjoint C (B.erase b) := Finset.disjoint_left.mpr fun c hc hx =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hBsub (Finset.mem_erase.mp hx).2)).2).2 hc
      have hdeg : (C ∪ B.erase b).card < U := by
        rw [Finset.card_union_of_disjoint hdisj, hCT, Finset.card_erase_of_mem hb, hBcard]; omega
      refine ⟨?_, fun c hc => (vanishPoly_eval_eq_zero_iff haPt _ c).mpr (Finset.mem_union_left _ hc)⟩
      rw [Polynomial.mem_degreeLT]
      exact lt_of_eq_of_lt (by rw [Polynomial.degree_eq_natDegree (vanishPoly_ne_zero aPt _), vanishPoly_natDegree])
        (by exact_mod_cast hdeg)
    have hlag_memV : ∀ B ∈ Bs, ∀ b ∈ B, ∀ e ∈ Fi, HC \ e.1 ⊆ B.erase b → lagPoly B b ∈ radoV aPt U e.1 := by
      intro B hB b hb e he hsub
      have hW := hlag_memW B hB b hb
      refine ⟨hW.1, fun j hj => ?_⟩
      by_cases hjC : j ∈ C
      · exact hW.2 j hjC
      · exact (vanishPoly_eval_eq_zero_iff haPt _ j).mpr (Finset.mem_union_right _
          (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjC⟩, hj⟩)))
    have hlag_li : ∀ B ∈ Bs, LinearIndependent (ZMod p) (fun b : ↥B => lagPoly B b.1) := by
      intro B hB
      rw [Fintype.linearIndependent_iff]
      intro g hg b0
      have hBsub := (Finset.mem_powersetCard.mp hB).1
      have h0 := congrArg (fun q : (ZMod p)[X] => q.eval (aPt b0.1 : ZMod p)) hg
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum] at h0
      rw [Finset.sum_eq_single b0] at h0
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul] at h0
        have hnz : (lagPoly B b0.1).eval (aPt b0.1 : ZMod p) ≠ 0 := by
          rw [ne_eq, vanishPoly_eval_eq_zero_iff haPt]
          intro hmem
          rcases Finset.mem_union.mp hmem with hC | hBe
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hBsub b0.2)).2).2 hC
          · exact (Finset.mem_erase.mp hBe).1 rfl
        exact (mul_eq_zero.mp h0).resolve_right hnz
      · intro b _ hne
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
        have hne' : b0.1 ≠ b.1 := fun h => hne (Subtype.ext h.symm)
        rw [(vanishPoly_eval_eq_zero_iff haPt _ b0.1).mpr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne', b0.2⟩)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ b0) h
    have hSB_le : ∀ B ∈ Bs,
        (B.filter fun b => ∃ e ∈ Fi, HC \ e.1 ⊆ B.erase b).card ≤ Module.finrank (ZMod p) SFi := by
      intro B hB
      let SB := B.filter fun b => ∃ e ∈ Fi, HC \ e.1 ⊆ B.erase b
      have hsub_SFi : ∀ b : ↥SB, lagPoly B b.1 ∈ SFi := by
        intro b
        rcases (Finset.mem_filter.mp b.2).2 with ⟨e, he, hsub⟩
        exact Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem he (hlag_memV B hB b.1 (Finset.mem_filter.mp b.2).1 e he hsub))
      let f : ↥SB → ↥SFi := fun b => ⟨lagPoly B b.1, hsub_SFi b⟩
      have hf_li : LinearIndependent (ZMod p) f := by
        have hcomp : ((SFi.subtype) ∘ f) = (fun b : ↥B => lagPoly B b.1) ∘ (fun b : ↥SB => ⟨b.1, (Finset.mem_filter.mp b.2).1⟩) := rfl
        have hli' : LinearIndependent (ZMod p) ((SFi.subtype) ∘ f) := by
          rw [hcomp]
          exact (hlag_li B hB).comp _ (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
        exact LinearIndependent.of_comp SFi.subtype hli'
      have hSFi_le : SFi ≤ Polynomial.degreeLT (ZMod p) U := iSup₂_le fun e _ _ hp => hp.1
      haveI : Module.Finite (ZMod p) SFi :=
        Module.Finite.of_injective (Submodule.inclusion hSFi_le) (Submodule.inclusion_injective hSFi_le)
      have hcard := hf_li.fintype_card_le_finrank
      rw [Fintype.card_coe] at hcard; exact hcard
    let c1 : ℕ := (d - 1).choose (n - S)
    have hupper_Bb : ∀ B ∈ Bs, ∀ b ∈ B, (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card ≤ c1 := by
      intro B hB b hb
      have hBcard := (Finset.mem_powersetCard.mp hB).2
      have hcard_le : (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card ≤ ((B.erase b).powersetCard (n - S)).card := by
        refine Finset.card_le_card_of_injOn (fun e : ↥H.edges => HC \ e.1) ?_ ?_
        · intro e he
          have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          have hdisj := (Finset.mem_filter.mp (hF (Finset.mem_filter.mp he'.1).1)).2
          have hsubHC : e.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          exact ⟨he'.2, by rw [Finset.card_sdiff_of_subset hsubHC, hHC_card, (Finset.mem_powersetCard.mp e.2).2]⟩
        · intro e1 he1 e2 he2 heq
          have h1 := (Finset.mem_filter.mp (hF (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).1).1)).2
          have h2 := (Finset.mem_filter.mp (hF (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).1).1)).2
          have hsub1 : e1.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp h1 hx⟩
          have hsub2 : e2.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp h2 hx⟩
          apply Subtype.ext
          change e1.1 = e2.1
          dsimp only at heq
          rw [← sdiff_sdiff_eq_self hsub1, heq, sdiff_sdiff_eq_self hsub2]
      rwa [Finset.card_powersetCard, Finset.card_erase_of_mem hb, hBcard] at hcard_le
    have hupper : ∑ B ∈ Bs, ∑ b ∈ B, (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card ≤
        Bs.card * Module.finrank (ZMod p) SFi * c1 := by
      calc ∑ B ∈ Bs, ∑ b ∈ B, (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card
          ≤ ∑ B ∈ Bs, (Module.finrank (ZMod p) SFi * c1) := by
            refine Finset.sum_le_sum fun B hB => ?_
            have hfilt : ∑ b ∈ B, (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card =
                ∑ b ∈ B.filter (fun b => ∃ e ∈ Fi, HC \ e.1 ⊆ B.erase b),
                  (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card := by
              rw [← Finset.sum_subset (Finset.filter_subset (fun b => ∃ e ∈ Fi, HC \ e.1 ⊆ B.erase b) B)]
              intro b hb hnot
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hsub; exact hnot (Finset.mem_filter.mpr ⟨hb, e, he, hsub⟩)
            rw [hfilt]
            calc _ ≤ ∑ _b ∈ B.filter (fun b => ∃ e ∈ Fi, HC \ e.1 ⊆ B.erase b), c1 :=
                  Finset.sum_le_sum fun b hb => hupper_Bb B hB b (Finset.mem_filter.mp hb).1
              _ = (B.filter (fun b => ∃ e ∈ Fi, HC \ e.1 ⊆ B.erase b)).card * c1 := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ Module.finrank (ZMod p) SFi * c1 := Nat.mul_le_mul_right c1 (hSB_le B hB)
        _ = Bs.card * Module.finrank (ZMod p) SFi * c1 := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    let c2 : ℕ := (S - 1) * (S - 2).choose (d - 1 - (n - S))
    have hcount_e : ∀ e ∈ EC.filter (fun e : ↥H.edges => i ∈ e.1),
        (∑ B ∈ Bs, (B.filter fun b => HC \ e.1 ⊆ B.erase b).card) = c2 := by
      intro e he
      have heDisj : Disjoint e.1 C := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hie : i ∈ e.1 := (Finset.mem_filter.mp he).2
      have hsubHC : e.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp heDisj hx⟩
      have he_er_sub : e.1.erase i ⊆ H' := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hsubHC (Finset.mem_erase.mp hx).2⟩
      have hHe_sub : HC \ e.1 ⊆ H' := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hie), (Finset.mem_sdiff.mp hx).1⟩
      have hswap : ∑ B ∈ Bs, (B.filter fun b => HC \ e.1 ⊆ B.erase b).card =
          ∑ b ∈ e.1.erase i, (Bs.filter fun B => b ∈ B ∧ HC \ e.1 ⊆ B.erase b).card := by
        have h1 : ∀ B ∈ Bs, (B.filter fun b => HC \ e.1 ⊆ B.erase b).card =
            ∑ b ∈ e.1.erase i, if b ∈ B ∧ HC \ e.1 ⊆ B.erase b then 1 else 0 := by
          intro B hB
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b; simp only [Finset.mem_filter]
          constructor
          · intro ⟨hbB, hsub⟩
            have hbH' : b ∈ H' := (Finset.mem_powersetCard.mp hB).1 hbB
            have hb_ne_i : b ≠ i := (Finset.mem_erase.mp hbH').1
            have hb_in_e : b ∈ e.1 := by
              by_contra hnot
              exact (Finset.mem_erase.mp (hsub (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hbH').2, hnot⟩))).1 rfl
            exact ⟨Finset.mem_erase.mpr ⟨hb_ne_i, hb_in_e⟩, hbB, hsub⟩
          · intro ⟨_, hbB, hsub⟩; exact ⟨hbB, hsub⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [Finset.card_filter]
      rw [hswap]
      have hper_b : ∀ b ∈ e.1.erase i,
          (Bs.filter fun B => b ∈ B ∧ HC \ e.1 ⊆ B.erase b).card = (S - 2).choose (d - 1 - (n - S)) := by
        intro b hb
        let rem := (e.1.erase i).erase b
        have hrem_card : rem.card = S - 2 := by
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem hie, (Finset.mem_powersetCard.mp e.2).2]; omega
        have hbij : (Bs.filter fun B => b ∈ B ∧ HC \ e.1 ⊆ B.erase b).card =
            (rem.powersetCard (d - 1 - (n - S))).card := by
          refine Finset.card_bij (fun B _ => (B.erase b) \ (HC \ e.1)) ?_ ?_ ?_
          · intro B hB
            have hB1 := Finset.mem_filter.mp hB
            have hBsub := (Finset.mem_powersetCard.mp hB1.1).1
            have hBcard := (Finset.mem_powersetCard.mp hB1.1).2
            rw [Finset.mem_powersetCard]
            refine ⟨fun x hx => ?_, ?_⟩
            · have hx1 := Finset.mem_sdiff.mp hx
              have hx2 := Finset.mem_erase.mp hx1.1
              have hxH' := hBsub hx2.2
              have hxe : x ∈ e.1 := by
                by_contra hnot; exact hx1.2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hxH').2, hnot⟩)
              exact Finset.mem_erase.mpr ⟨hx2.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxH').1, hxe⟩⟩
            · rw [Finset.card_sdiff_of_subset hB1.2.2, Finset.card_erase_of_mem hB1.2.1, hBcard,
                  Finset.card_sdiff_of_subset hsubHC, hHC_card, (Finset.mem_powersetCard.mp e.2).2]
          · intro B1 hB1 B2 hB2 heq
            have h1 := (Finset.mem_filter.mp hB1).2
            have h2 := (Finset.mem_filter.mp hB2).2
            have hU : B1.erase b = B2.erase b := by
              rw [← Finset.sdiff_union_of_subset h1.2, ← Finset.sdiff_union_of_subset h2.2, heq]
            rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, hU]
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            let B := insert b (s ∪ (HC \ e.1))
            have hb_not_s : b ∉ s := fun h => (Finset.mem_erase.mp (hs.1 h)).1 rfl
            have hb_not_He : b ∉ HC \ e.1 := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_erase.mp hb).2
            have hdisj_s : Disjoint s (HC \ e.1) := Finset.disjoint_left.mpr fun x hxs hxHe =>
              (Finset.mem_sdiff.mp hxHe).2 (Finset.mem_erase.mp (Finset.mem_erase.mp (hs.1 hxs)).2).2
            have hB_mem : B ∈ Bs := by
              rw [Finset.mem_powersetCard]
              refine ⟨fun x hx => ?_, ?_⟩
              · rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact he_er_sub hb
                · rcases Finset.mem_union.mp hx' with hxs | hxHe
                  · exact he_er_sub (Finset.mem_erase.mp (hs.1 hxs)).2
                  · exact hHe_sub hxHe
              · rw [Finset.card_insert_of_notMem (by simp [hb_not_s, hb_not_He]),
                    Finset.card_union_of_disjoint hdisj_s, hs.2,
                    Finset.card_sdiff_of_subset hsubHC, hHC_card, (Finset.mem_powersetCard.mp e.2).2]
                omega
            refine ⟨B, Finset.mem_filter.mpr ⟨hB_mem, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
            · rw [Finset.erase_insert (by simp [hb_not_s, hb_not_He])]; exact Finset.subset_union_right
            · rw [Finset.erase_insert (by simp [hb_not_s, hb_not_He]), Finset.union_sdiff_cancel_right hdisj_s]
        rw [hbij, Finset.card_powersetCard, hrem_card]
      rw [Finset.sum_congr rfl hper_b, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hie, (Finset.mem_powersetCard.mp e.2).2]
    have hlower : Fi.card * c2 = ∑ B ∈ Bs, ∑ b ∈ B, (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card := by
      have hFi_sub : Fi ⊆ EC.filter (fun e : ↥H.edges => i ∈ e.1) :=
        fun e he => Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
      calc Fi.card * c2 = ∑ _e ∈ Fi, c2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ e ∈ Fi, ∑ B ∈ Bs, (B.filter fun b => HC \ e.1 ⊆ B.erase b).card :=
            Finset.sum_congr rfl fun e he => (hcount_e e (hFi_sub he)).symm
        _ = ∑ B ∈ Bs, ∑ e ∈ Fi, ∑ b ∈ B, if HC \ e.1 ⊆ B.erase b then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
        _ = ∑ B ∈ Bs, ∑ b ∈ B, (Fi.filter fun e => HC \ e.1 ⊆ B.erase b).card := by
            refine Finset.sum_congr rfl fun B _ => by rw [Finset.sum_comm]; simp_rw [Finset.card_filter]
    have htot_id : a * c2 = Bs.card * d * c1 := by
      let Ei := EC.filter (fun e : ↥H.edges => i ∈ e.1)
      have hLHS : a * c2 = ∑ B ∈ Bs, ∑ b ∈ B, (Ei.filter fun e => HC \ e.1 ⊆ B.erase b).card := by
        rw [← hinc_card i hi, ← smul_eq_mul, ← Finset.sum_const]
        calc ∑ e ∈ Ei, c2 = ∑ e ∈ Ei, ∑ B ∈ Bs, (B.filter fun b => HC \ e.1 ⊆ B.erase b).card :=
              Finset.sum_congr rfl fun e he => (hcount_e e he).symm
          _ = ∑ B ∈ Bs, ∑ e ∈ Ei, ∑ b ∈ B, if HC \ e.1 ⊆ B.erase b then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
          _ = ∑ B ∈ Bs, ∑ b ∈ B, (Ei.filter fun e => HC \ e.1 ⊆ B.erase b).card := by
              refine Finset.sum_congr rfl fun B _ => by rw [Finset.sum_comm]; simp_rw [Finset.card_filter]
      rw [hLHS]
      have hper_Bb : ∀ B ∈ Bs, ∀ b ∈ B, (Ei.filter fun e => HC \ e.1 ⊆ B.erase b).card = c1 := by
        intro B hB b hb
        have hBsub := (Finset.mem_powersetCard.mp hB).1
        have hBcard := (Finset.mem_powersetCard.mp hB).2
        have hbij : (Ei.filter fun e => HC \ e.1 ⊆ B.erase b).card = ((B.erase b).powersetCard (n - S)).card := by
          refine Finset.card_bij (fun e _ => HC \ e.1) ?_ ?_ ?_
          · intro e he
            have he' := Finset.mem_filter.mp he
            have hdisj := (Finset.mem_filter.mp (Finset.mem_filter.mp he'.1).1).2
            have hsubHC : e.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩
            rw [Finset.mem_powersetCard]
            exact ⟨he'.2, by rw [Finset.card_sdiff_of_subset hsubHC, hHC_card, (Finset.mem_powersetCard.mp e.2).2]⟩
          · intro e1 he1 e2 he2 heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).1).2
            have hsub1 : e1.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp h1 hx⟩
            have hsub2 : e2.1 ⊆ HC := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp h2 hx⟩
            apply Subtype.ext
            rw [← Finset.sdiff_sdiff_eq_self hsub1, ← Finset.sdiff_sdiff_eq_self hsub2, heq]
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            have hs_subHC : s ⊆ HC := fun x hx => (Finset.mem_erase.mp (hBsub (Finset.mem_erase.mp (hs.1 hx)).2)).2
            have hi_not_s : i ∉ s := fun h => (Finset.mem_erase.mp (hBsub (Finset.mem_erase.mp (hs.1 h)).2)).1 rfl
            let eSet := HC \ s
            have heSet_mem : eSet ∈ H.edges :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_sdiff_of_subset hs_subHC, hHC_card, hs.2]; omega⟩
            have heSet_disj : Disjoint eSet C := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
            have hi_in : i ∈ eSet := Finset.mem_sdiff.mpr ⟨hi, hi_not_s⟩
            refine ⟨⟨eSet, heSet_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, heSet_disj⟩, hi_in⟩, ?_⟩, Finset.sdiff_sdiff_eq_self hs_subHC⟩
            rw [Finset.sdiff_sdiff_eq_self hs_subHC]; exact hs.1
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hb, hBcard]
      calc ∑ B ∈ Bs, ∑ b ∈ B, (Ei.filter fun e => HC \ e.1 ⊆ B.erase b).card
          = ∑ B ∈ Bs, ∑ _b ∈ B, c1 := Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun b hb => hper_Bb B hB b hb
        _ = ∑ B ∈ Bs, d * c1 := Finset.sum_congr rfl fun B hB => by
            rw [Finset.sum_const, smul_eq_mul, (Finset.mem_powersetCard.mp hB).2]
        _ = Bs.card * d * c1 := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hc2_pos : 0 < c2 := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    have hmul : Fi.card * d * c2 ≤ a * Module.finrank (ZMod p) SFi * c2 := by
      calc Fi.card * d * c2 = (Fi.card * c2) * d := by ring
        _ ≤ (Bs.card * Module.finrank (ZMod p) SFi * c1) * d := Nat.mul_le_mul_right d (hlower ▸ hupper)
        _ = (Bs.card * d * c1) * Module.finrank (ZMod p) SFi := by ring
        _ = (a * c2) * Module.finrank (ZMod p) SFi := by rw [htot_id]
        _ = a * Module.finrank (ZMod p) SFi * c2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul hc2_pos
  -- Step 3: Sum over `i ∈ HC` and divide by `a * d`!
  haveI hfin_W : Module.Finite (ZMod p) (radoW aPt U C) :=
    Module.Finite.of_injective (Submodule.inclusion (fun _ hp => hp.1)) (Submodule.inclusion_injective _)
  have hle_d_all : ∀ i ∈ HC,
      Module.finrank (ZMod p) ↥(⨆ e ∈ F.filter (fun e : ↥H.edges => i ∈ e.1), radoV aPt U e.1) ≤ d := by
    intro i _
    have hsubW : (⨆ e ∈ F.filter (fun e : ↥H.edges => i ∈ e.1), radoV aPt U e.1) ≤ radoW aPt U C :=
      iSup₂_le fun e he => radoV_le_radoW aPt U (Finset.mem_filter.mp (hF (Finset.mem_filter.mp he).1)).2
    have hdimW : Module.finrank (ZMod p) (radoW aPt U C) = d := by
      rw [finrank_radoW haPt (by omega : C.card ≤ U), hCT]
    rw [← hdimW]
    exact Submodule.finrank_mono hsubW
  have hsum_nat : ∑ i ∈ HC, (d - Module.finrank (ZMod p) ↥(⨆ e ∈ F.filter (fun e : ↥H.edges => i ∈ e.1), radoV aPt U e.1)) * a ≤
      (EC \ F).card * S * d := by
    rw [hsum_edges, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := hper_i i hi
    have hle_a : (F.filter (fun e : ↥H.edges => i ∈ e.1)).card ≤ a := by
      rw [← hinc_card i hi]
      exact Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
    have hle_d := hle_d_all i hi
    zify [hle_a, hle_d] at h1 ⊢
    nlinarith
  have hsum_R : (∑ i ∈ HC, ((d : ℝ) - (Module.finrank (ZMod p) ↥(⨆ e ∈ F.filter (fun e : ↥H.edges => i ∈ e.1), radoV aPt U e.1) : ℝ))) * (a : ℝ) ≤
      ((EC \ F).card : ℝ) * (S : ℝ) * (d : ℝ) := by
    have hcast : ((∑ i ∈ HC, (d - Module.finrank (ZMod p) ↥(⨆ e ∈ F.filter (fun e : ↥H.edges => i ∈ e.1), radoV aPt U e.1)) * a : ℕ) : ℝ) ≤
        (((EC \ F).card * S * d : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    push_cast at hcast
    rw [Finset.sum_mul]
    refine le_trans (le_of_eq ?_) hcast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (hle_d_all i hi)]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hRHS_eq : ((EC \ F).card : ℝ) * ((S : ℝ) / (a : ℝ)) =
      (((EC \ F).card : ℝ) * (S : ℝ) * (d : ℝ)) / ((a : ℝ) * (d : ℝ)) := by
    field_simp [ne_of_gt ha_posR, ne_of_gt hd_posR]
  rw [ge_iff_le, hRHS_eq, le_div_iff₀ (mul_pos ha_posR hd_posR)]
  have hLHS_eq : (1 / ((U - T : ℕ) : ℝ)) *
      (∑ i ∈ HC, (((U - T : ℕ) : ℝ) - (Module.finrank (ZMod p) ↥(⨆ e ∈ F.filter (fun e : ↥H.edges => i ∈ e.1), radoV aPt U e.1) : ℝ))) *
      ((a : ℝ) * (d : ℝ)) =
      (∑ i ∈ HC, ((d : ℝ) - (Module.finrank (ZMod p) ↥(⨆ e ∈ F.filter (fun e : ↥H.edges => i ∈ e.1), radoV aPt U e.1) : ℝ))) * (a : ℝ) := by
    dsimp only [d] at hd_posR ⊢; field_simp [ne_of_gt hd_posR]
  rw [hLHS_eq]
  exact hsum_R

/-! ### 3. Theorem 3 Part 2: High-`S` Achievability, Field-Independent & Pre-Fixed-Field Blocklength Bounds -/

/-- **Theorem 3 Part 2a (Achievability)**: For `K - U + 1 ≤ S ≤ K - T`, there exists a
    linear polynomial scheme over a finite extension field `F` at blocklength
    `L = (M / gcd(M, n * d)) * d` with uniform `F`-vector symbols achieving
    `(1, 1 / (U - T), S / a)` and exact total source key rate `K.choose S * (S / a)`. -/
theorem thm_koszul_scheme_part2_achievability {K U T S : ℕ}
    (hTU : T < U) (hUK : U < K) (hS_low : K - U + 1 ≤ S) (hS_high : S ≤ K - T) :
    let H := Hypergraph.completeUniform K S (by omega)
    let n := K - T
    let d := U - T
    let M := Nat.choose n S
    let a := Nat.choose (n - 1) (S - 1)
    let Ldiv := (M / Nat.gcd M (n * d)) * d
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (ls : LinearSecAgg F H U T),
      ls.L = Ldiv ∧
      (∀ k, ls.xDim k = Ldiv) ∧
      (∀ A hA k, ls.yDim A hA k = Ldiv / d) ∧
      (∀ e, ls.keyDim e = (n * Ldiv) / M) ∧
      ls.toSecAggScheme.AchievesCommonRates 1 (1 / (d : ℝ)) ((S : ℝ) / (a : ℝ)) ∧
      ls.toSecAggScheme.totalKeyRate = (Nat.choose K S : ℝ) * ((S : ℝ) / (a : ℝ)) := by
  intro H n d M a Ldiv
  obtain ⟨p, hp, aPt, haPt⟩ := exists_prime_eval_points K
  haveI : Fact p.Prime := hp
  have hM_pos : 0 < M := Nat.choose_pos (by omega)
  have hd_pos : 0 < d := by omega
  have ha_pos : 0 < a := Nat.choose_pos (by omega)
  have hgcd_pos : 0 < Nat.gcd M (n * d) := Nat.gcd_pos_of_pos_left _ hM_pos
  have hgcd_dvd_M : Nat.gcd M (n * d) ∣ M := Nat.gcd_dvd_left M (n * d)
  have hgcd_dvd_nd : Nat.gcd M (n * d) ∣ n * d := Nat.gcd_dvd_right M (n * d)
  let B : ℕ := M / Nat.gcd M (n * d)
  have hB_pos : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd hM_pos hgcd_dvd_M) hgcd_pos
  have hM_dvd : M ∣ B * (n * d) := by
    have h1 : B * (n * d) = (M / Nat.gcd M (n * d)) * (Nat.gcd M (n * d) * (n * d / Nat.gcd M (n * d))) := by
      rw [Nat.mul_div_cancel' hgcd_dvd_nd]
    rw [h1, ← mul_assoc, Nat.div_mul_cancel hgcd_dvd_M]
    exact dvd_mul_right M _
  have hM_dvd_nL : M ∣ n * Ldiv := by
    have : n * Ldiv = B * (n * d) := by dsimp only [Ldiv, B]; ring
    rw [this]; exact hM_dvd
  have hna : n * a = M * S := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (S - 1)
    rw [show n - 1 + 1 = n by omega, show S - 1 + 1 = S by omega] at h1
    exact h1
  let r : ↥H.edges → ℕ := fun _ => (n * Ldiv) / M
  have hr_eq : ∀ e : ↥H.edges, (r e : ℝ) = ((B * (U - T) : ℕ) : ℝ) * ((S : ℝ) / (a : ℝ)) := by
    intro e; dsimp only [r]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnaR : (n : ℝ) * (a : ℝ) = (M : ℝ) * (S : ℝ) := by exact_mod_cast hna
    have hdivR : ((n * Ldiv / M : ℕ) : ℝ) = ((n * Ldiv : ℕ) : ℝ) / (M : ℝ) := Nat.cast_div hM_dvd_nL hM_ne
    rw [hdivR]
    have hLdiv_eq : Ldiv = B * d := rfl
    rw [hLdiv_eq]; push_cast
    field_simp [hM_ne, ha_ne]; nlinarith [hnaR]
  have hmem := symmetric_mem_radoPolytope hTU hUK hS_low hS_high aPt haPt
  obtain ⟨F, hF1, hF2, hF3, t, _, ls, _, hL, hx, hy, hk, hval, hach⟩ :=
    thm_rado_achievability hTU hUK
      (fun e he => by rw [(Finset.mem_powersetCard.mp he).2]; exact hS_low)
      aPt haPt (fun _ => (S : ℝ) / (a : ℝ)) hmem B hB_pos r hr_eq
  refine ⟨F, hF1, hF2, hF3, ls, hL, hx, fun A hA k => ?_, hk, hach, ?_⟩
  · rw [hy A hA k]; dsimp only [Ldiv, B]; exact (Nat.mul_div_cancel _ hd_pos).symm
  · have hle_tot : ls.toSecAggScheme.totalKeyRate ≤ (Nat.choose K S : ℝ) * ((S : ℝ) / (a : ℝ)) := by
      unfold SecAggScheme.totalKeyRate; rw [Finset.sum_div]
      refine (Finset.sum_le_sum fun e _ => hach.2.2.2 e).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      simp [H, Hypergraph.completeUniform]
    have hge_tot := (thm_shearer_symmetric_converses (by omega) hTU hUK hS_high ls.toSecAggScheme hach).2.2.2
    have hb0 : bVal (K - T) (U - T) S = 0 := by dsimp only [bVal]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hb0, Nat.cast_zero, sub_zero] at hge_tot
    exact le_antisymm hle_tot hge_tot

/-- **Theorem 3 Part 2b (Field-Independent Blocklength Lower Bound)**:
    Under convention (b) (integral base-`q` entropies `H_q(Y_k^{U_1}), H_q(Z_e) ∈ ℕ`, which
    subsumes convention (a) and every linear scheme), any valid scheme achieving
    `(1, 1 / d, S / a)` satisfies `L ≥ (M / gcd(M, n * d)) * d`. -/
theorem thm_koszul_scheme_part2_blocklength_lower {K U T S : ℕ}
    (hTU : T < U) (hUK : U < K) (hS_low : K - U + 1 ≤ S) (hS_high : S ≤ K - T)
    (sch : SecAggScheme (Hypergraph.completeUniform K S (by omega)) U T)
    (hach : sch.AchievesCommonRates 1 (1 / ((U - T : ℕ) : ℝ))
      ((S : ℝ) / ((Nat.choose (K - T - 1) (S - 1) : ℕ) : ℝ)))
    (hintY : ∀ (U1 : Finset (Fin K)) (hU1 : U ≤ U1.card) (k : Fin K) (hk : k ∈ U1),
      ∃ m : ℕ, Hq sch.q sch.dist (sch.Y U1 hU1 k hk) = (m : ℝ))
    (hintZ : ∀ e : ↥(Hypergraph.completeUniform K S (by omega)).edges,
      ∃ m : ℕ, Hq sch.q sch.dist (sch.Z e) = (m : ℝ)) :
    let n := K - T
    let d := U - T
    let M := Nat.choose n S
    (M / Nat.gcd M (n * d)) * d ≤ sch.L := by
  classical
  intro n d M
  let a := Nat.choose (n - 1) (S - 1)
  have hd_pos : 0 < d := by omega
  have hM_pos : 0 < M := Nat.choose_pos (by omega)
  have ha_pos : 0 < a := Nat.choose_pos (by omega)
  have hL_posR : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hq_posR : (0 : ℝ) < (sch.q : ℝ) := by exact_mod_cast (show 0 < sch.q by have := sch.two_le_q; omega)
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hna : n * a = M * S := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (S - 1)
    rw [show n - 1 + 1 = n by omega, show S - 1 + 1 = S by omega] at h1
    exact h1
  obtain ⟨C, _, hCT⟩ := Finset.exists_subset_card_eq (show T ≤ (Finset.univ : Finset (Fin K)).card by simp; omega)
  have hHC_card : (Hypergraph.honestUsers C).card = n := by
    dsimp only [Hypergraph.honestUsers, n]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCT]
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (show d ≤ (Hypergraph.honestUsers C).card by omega)
  have hdisjCB : Disjoint C B' := Finset.disjoint_left.mpr fun c hc hb => (Finset.mem_sdiff.mp (hB'sub hb)).2 hc
  let U1 := C ∪ B'
  have hU1_card : U ≤ U1.card := by rw [Finset.card_union_of_disjoint hdisjCB, hCT, hB'card]; omega
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
  -- 1) Show `H_q(Y_{k0}^{U1}) = L / d`, hence `d ∣ sch.L`:
  have hR2_eq : Hq sch.q sch.dist (sch.Y U1 hU1_card k0 (Finset.mem_union_right _ hk0)) = (sch.L : ℝ) / (d : ℝ) := by
    have hsum_ge : (sch.L : ℝ) ≤ ∑ k : ↥B', Hq sch.q sch.dist (sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2)) := by
      have hsigL : H2Cond sch.dist (sch.Sigma B') (fun ω => (sch.XAll ω, sch.D C ω)) = (sch.L : ℝ) * log2 sch.q := by
        have hpriv := (sch.lem_prelim_round1_privacy hach.1 hTU hUK C (le_of_eq hCT)).1
        unfold IqCond at hpriv
        have hpriv2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) = 0 :=
          (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
        have hI0 : I2Cond sch.dist (sch.Sigma B') sch.XAll (sch.D C) = 0 := by
          have hcomp : sch.Sigma B' = (fun w : ∀ _ : ↥(Hypergraph.honestUsers C), Fin sch.L → sch.F =>
              fun l => ∑ k ∈ B'.attach, w ⟨k.1, hB'sub k.2⟩ l) ∘ sch.WSet (Hypergraph.honestUsers C) := by
            funext ω l; dsimp only [Function.comp, SecAggScheme.Sigma, SecAggScheme.WSet]
            exact (Finset.sum_attach B' (fun k => sch.W k ω l)).symm
          have hle : I2Cond sch.dist (sch.Sigma B') sch.XAll (sch.D C) ≤
              I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) := by
            rw [hcomp]
            exact I2Cond_comp_left_le sch.dist (sch.WSet (Hypergraph.honestUsers C)) _ sch.XAll (sch.D C)
          exact le_antisymm (hle.trans (le_of_eq hpriv2)) (I2Cond_nonneg _ _ _ _)
        have hH_D : H2Cond sch.dist (sch.Sigma B') (sch.D C) = (sch.L : ℝ) * log2 sch.q := by
          have h := sch.HqCond_Sigma_D C B' ⟨k0, hk0⟩ hdisjCB.symm
          unfold HqCond at h; exact (div_eq_iff (ne_of_gt hqpos)).mp h
        rw [I2Cond_eq_sub] at hI0; linarith
      have hdec0 : H2Cond sch.dist (sch.Sigma B')
          (fun ω => ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)) = 0 := by
        have hdec := hach.1.1 U1 U1 hU1_card Finset.Subset.rfl hU1_card
        unfold HqCond at hdec
        have hdec2 : H2Cond sch.dist (sch.Sigma U1) (fun ω => (sch.XSet U1 ω, sch.YSet U1 U1 hU1_card Finset.Subset.rfl ω)) = 0 :=
          (div_eq_zero_iff.mp hdec).resolve_right (ne_of_gt hqpos)
        let getXY : (((∀ k, sch.XType k) ×
            ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥(Hypergraph.completeUniform K S (by omega)).edges // e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1))) ×
            (∀ k : ↥B', sch.YType U1 hU1_card k.1)) →
            (∀ k : ↥U1, sch.XType k.1) × (∀ k : ↥U1, sch.YType U1 hU1_card k.1) :=
          fun p => (fun k => p.1.1 k.1, fun k =>
            if hkC : k.1 ∈ C then
              sch.enc2 U1 hU1_card k.1 k.2 (p.1.2.1 ⟨k.1, hkC⟩)
                (fun e => p.1.2.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, Finset.not_disjoint_iff.mpr ⟨k.1, e.2, hkC⟩⟩⟩)
            else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hkC⟩)
        have hcomp : (fun ω => (sch.XSet U1 ω, sch.YSet U1 U1 hU1_card Finset.Subset.rfl ω)) =
            getXY ∘ (fun ω => ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)) := by
          funext ω; ext k
          · rfl
          · dsimp only [Function.comp, getXY, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.D,
              SecAggScheme.WSet, SecAggScheme.ZEdges, SecAggScheme.ZUser]
            split_ifs <;> rfl
        have h1 : H2Cond sch.dist (sch.Sigma U1)
            (fun ω => ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)) = 0 := by
          have hle := H2Cond_comp_right_le sch.dist (sch.Sigma U1)
            (fun ω => ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)) getXY
          rw [← hcomp] at hle; exact le_antisymm (hle.trans (le_of_eq hdec2)) (H2Cond_nonneg _ _ _)
        have hsum_eq : sch.Sigma B' =
            (fun p : (Fin sch.L → sch.F) × (((∀ k, sch.XType k) ×
              ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥(Hypergraph.completeUniform K S (by omega)).edges // e.1 ∈ (Hypergraph.completeUniform K S (by omega)).colludingEdges C}, sch.KeyType e.1))) ×
              (∀ k : ↥B', sch.YType U1 hU1_card k.1)) =>
              fun l => p.1 l - ∑ c : ↥C, p.2.1.2.1 c l) ∘
            (fun ω => (sch.Sigma U1 ω, ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω))) := by
          funext ω l
          dsimp only [Function.comp, SecAggScheme.Sigma, SecAggScheme.D, SecAggScheme.WSet, U1]
          rw [Finset.sum_union hdisjCB, Finset.sum_coe_sort C (fun c => sch.W c ω l)]; ring
        exact H2Cond_zero_of_trans sch.dist _ (sch.Sigma U1) _
          (by rw [hsum_eq]; exact H2Cond_zero_of_func sch.dist _ _) h1
      have hchain : (sch.L : ℝ) * log2 sch.q ≤
          H2 sch.dist (fun ω => fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω) := by
        have hI : H2Cond sch.dist (sch.Sigma B') (fun ω => (sch.XAll ω, sch.D C ω)) -
            H2Cond sch.dist (sch.Sigma B')
              (fun ω => ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)) =
            I2Cond sch.dist (sch.Sigma B')
              (fun ω => fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)
              (fun ω => (sch.XAll ω, sch.D C ω)) := by
          rw [I2Cond_eq_sub]; congr 1; unfold H2Cond
          have e1 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma B' ω, ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)))
            { toFun := fun p => (p.1, (p.2.2, p.2.1)), invFun := fun p => (p.1, (p.2.2, p.2.1)), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have e2 := H2_comp_equiv sch.dist (fun ω => ((sch.XAll ω, sch.D C ω), fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω))
            (Equiv.prodComm _ _)
          change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
          rw [← e1, ← e2]; rfl
        rw [I2Cond_comm, I2Cond_eq_sub] at hI
        have h2 := H2Cond_le sch.dist (fun ω => fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)
          (fun ω => (sch.XAll ω, sch.D C ω))
        have hge := H2Cond_nonneg sch.dist (fun ω => fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)
          (fun ω => (sch.Sigma B' ω, (sch.XAll ω, sch.D C ω)))
        linarith
      have hsubadd : H2 sch.dist (fun ω => fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω) ≤
          ∑ k : ↥B', H2 sch.dist (sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2)) := by
        have h1 := H2Cond_restrict_le_sum sch.dist (fun (k : ↥B') ω => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω)
          (fun _ => ()) Finset.univ
        rw [H2Cond_unit_right] at h1
        have h2 : H2 sch.dist (restrictTuple (fun (k : ↥B') ω => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω) Finset.univ) =
            H2 sch.dist (fun ω => fun k : ↥B' => sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2) ω) := by
          let eU : (∀ k : ↥(Finset.univ : Finset ↥B'), sch.YType U1 hU1_card k.1.1) ≃ (∀ k : ↥B', sch.YType U1 hU1_card k.1) :=
            { toFun := fun f k => f ⟨k, Finset.mem_univ k⟩, invFun := fun f k => f k.1,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          exact (H2_comp_equiv sch.dist _ eU).symm
        have h3 : ∑ k : ↥B', H2Cond sch.dist (sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2)) (fun _ => ()) =
            ∑ k : ↥B', H2 sch.dist (sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2)) :=
          Finset.sum_congr rfl fun k _ => H2Cond_unit_right _ _
        linarith
      have hsum_Hq : ∑ k : ↥B', Hq sch.q sch.dist (sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2)) =
          (∑ k : ↥B', H2 sch.dist (sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2))) / log2 sch.q := by
        unfold Hq; rw [Finset.sum_div]
      rw [hsum_Hq, le_div_iff₀ hqpos]; linarith
    have hterm_le : ∀ k : ↥B', Hq sch.q sch.dist (sch.Y U1 hU1_card k.1 (Finset.mem_union_right _ k.2)) ≤ (sch.L : ℝ) / (d : ℝ) := by
      intro k
      have h := hach.2.2.1 U1 hU1_card k.1 (Finset.mem_union_right _ k.2)
      rw [div_le_iff₀ hL_posR] at h
      linarith [show (1 / (d : ℝ)) * (sch.L : ℝ) = (sch.L : ℝ) / (d : ℝ) by ring]
    by_contra hne
    have hlt : Hq sch.q sch.dist (sch.Y U1 hU1_card k0 (Finset.mem_union_right _ hk0)) < (sch.L : ℝ) / (d : ℝ) :=
      lt_of_le_of_ne (hterm_le ⟨k0, hk0⟩) hne
    have hstrict := Finset.sum_lt_sum (fun k _ => hterm_le k) ⟨⟨k0, hk0⟩, Finset.mem_univ _, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hB'card] at hstrict
    have hEq : (d : ℝ) * ((sch.L : ℝ) / (d : ℝ)) = (sch.L : ℝ) := by field_simp [ne_of_gt (Nat.cast_pos.mpr hd_pos)]
    linarith
  obtain ⟨mY, hmY⟩ := hintY U1 hU1_card k0 (Finset.mem_union_right _ hk0)
  have hd_dvd : d ∣ sch.L := by
    have h1 : (mY : ℝ) * (d : ℝ) = (sch.L : ℝ) := by
      rw [← hmY, hR2_eq]; exact div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hd_pos))
    have h2 : mY * d = sch.L := by exact_mod_cast h1
    exact ⟨mY, by linarith⟩
  -- 2) Show `M ∣ n * sch.L`:
  have hEC_nonempty : ((Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
      (fun e => Disjoint e.1 C)).Nonempty := by
    obtain ⟨eSet, heSub, heCard⟩ := Finset.exists_subset_card_eq (show S ≤ (Hypergraph.honestUsers C).card by omega)
    exact ⟨⟨eSet, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, heCard⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (heSub hx)).2⟩⟩
  obtain ⟨e0, he0⟩ := hEC_nonempty
  have hEC_card : ((Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
      (fun e => Disjoint e.1 C)).card = M := by
    have hbij : ((Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
        (fun e => Disjoint e.1 C)).card = ((Hypergraph.honestUsers C).powersetCard S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; rw [Finset.mem_powersetCard]
        exact ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hx⟩,
          (Finset.mem_powersetCard.mp e.2).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro s hs; rw [Finset.mem_powersetCard] at hs
        exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hs.1 hx)).2⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, hHC_card]
  have hZ_eq : Hq sch.q sch.dist (sch.Z e0) = ((n * sch.L : ℕ) : ℝ) / (M : ℝ) := by
    have hcoal := (thm_shearer_symmetric_converses (by omega) hTU hUK hS_high sch hach).2.1 C hCT
    have hb0 : bVal (K - T) (U - T) S = 0 := by dsimp only [bVal]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hb0, Nat.cast_zero, sub_zero] at hcoal
    have hnaR : (n : ℝ) * (a : ℝ) = (M : ℝ) * (S : ℝ) := by exact_mod_cast hna
    have hSa_eq : (S : ℝ) / (a : ℝ) = (n : ℝ) / (M : ℝ) := by
      field_simp [ne_of_gt (Nat.cast_pos.mpr ha_pos), ne_of_gt (Nat.cast_pos.mpr hM_pos)]; linarith
    have hsum_ge : (n : ℝ) * (sch.L : ℝ) ≤
        ∑ e ∈ (Finset.univ : Finset ↥(Hypergraph.completeUniform K S (by omega)).edges).filter
          (fun e => Disjoint e.1 C), Hq sch.q sch.dist (sch.Z e) := by
      rw [le_div_iff₀ hL_posR] at hcoal
      have h1 : (M : ℝ) * ((S : ℝ) / (a : ℝ)) * (sch.L : ℝ) = (n : ℝ) * (sch.L : ℝ) := by
        rw [hSa_eq]; field_simp [ne_of_gt (Nat.cast_pos.mpr hM_pos)]
      dsimp only [aVal, n, M, a] at hcoal h1 ⊢; linarith
    have hterm_le : ∀ e : ↥(Hypergraph.completeUniform K S (by omega)).edges,
        Hq sch.q sch.dist (sch.Z e) ≤ ((n * sch.L : ℕ) : ℝ) / (M : ℝ) := by
      intro e
      have h := hach.2.2.2 e
      rw [div_le_iff₀ hL_posR, hSa_eq] at h
      push_cast; linarith [show (n : ℝ) / (M : ℝ) * (sch.L : ℝ) = (n : ℝ) * (sch.L : ℝ) / (M : ℝ) by ring]
    by_contra hne
    have hlt : Hq sch.q sch.dist (sch.Z e0) < ((n * sch.L : ℕ) : ℝ) / (M : ℝ) := lt_of_le_of_ne (hterm_le e0) hne
    have hstrict := Finset.sum_lt_sum (fun e _ => hterm_le e) ⟨e0, he0, hlt⟩
    rw [Finset.sum_const, nsmul_eq_mul, hEC_card] at hstrict
    have hEq : (M : ℝ) * (((n * sch.L : ℕ) : ℝ) / (M : ℝ)) = (n : ℝ) * (sch.L : ℝ) := by
      push_cast; exact mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hM_pos))
    linarith
  obtain ⟨mZ, hmZ⟩ := hintZ e0
  have hM_dvd : M ∣ n * sch.L := by
    have h1 : (mZ : ℝ) * (M : ℝ) = ((n * sch.L : ℕ) : ℝ) := by
      rw [← hmZ, hZ_eq]; exact div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hM_pos))
    have h2 : mZ * M = n * sch.L := by exact_mod_cast h1
    exact ⟨mZ, by linarith⟩
  rcases hd_dvd with ⟨B0, hB0⟩
  have hB0_pos : 0 < B0 := by
    by_contra h0; push Not at h0
    have : B0 = 0 := by omega
    rw [this, mul_zero] at hB0; exact absurd hB0 (by have := sch.hL; omega)
  have hM_dvd2 : M ∣ B0 * (n * d) := by
    have heq : B0 * (n * d) = n * sch.L := by rw [hB0]; ring
    rw [heq]; exact hM_dvd
  let g := Nat.gcd M (n * d)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hM_pos
  have hcop : Nat.Coprime (M / g) ((n * d) / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_B0 : (M / g) ∣ B0 := by
    have h1 : g * (M / g) ∣ g * (B0 * ((n * d) / g)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have h2 : g * (B0 * ((n * d) / g)) = B0 * (g * ((n * d) / g)) := by ring
      rw [h2, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]; exact hM_dvd2
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)
  have hle_B0 : M / g ≤ B0 := Nat.le_of_dvd hB0_pos hdvd_B0
  rw [hB0, mul_comm]; exact Nat.mul_le_mul_left d hle_B0

/-- **Theorem 3 Part 2c (Pre-Fixed-Field Minimum at `(K, 2, 0, K)` — Achievability)**:
    Over any fixed finite field `F` of size `q`, for `K ≥ 3`, setting `h := Nat.clog q (K - 1)`,
    there is an explicit projective-line `LinearSecAgg F` at blocklength `L = 2 * h` achieving
    `(1, 1 / 2, K)` with `xDim = 2 * h`, `yDim = h`, `keyDim = 2 * K * h`. -/
theorem thm_koszul_scheme_part2_prefixed_achievability {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {K : ℕ} (hK : 3 ≤ K) :
    let H := Hypergraph.completeUniform K K (by omega)
    let q := Fintype.card F
    let h := Nat.clog q (K - 1)
    ∃ ls : LinearSecAgg F H 2 0,
      ls.L = 2 * h ∧
      (∀ k, ls.xDim k = 2 * h) ∧
      (∀ A hA k, ls.yDim A hA k = h) ∧
      (∀ e, ls.keyDim e = 2 * K * h) ∧
      ls.toSecAggScheme.AchievesCommonRates 1 (1 / 2 : ℝ) (K : ℝ) := by
  classical
  intro H q h
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hh_pos : 1 ≤ h := Nat.clog_pos (by omega) (by omega)
  have hqh : K - 1 ≤ q ^ h := Nat.le_pow_clog (by omega) (K - 1)
  let f : F[X] := Polynomial.X ^ (q ^ h) - Polynomial.X
  let FQ : Type := Polynomial.SplittingField f
  have hchar_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨r, hr_pos, hcard_r⟩ := FiniteField.card F (ringChar F)
  have hq_eq : q = (ringChar F) ^ (r : ℕ) := by rw [← hcard_r]
  have hqh_eq : q ^ h = (ringChar F) ^ ((r : ℕ) * h) := by rw [hq_eq, pow_mul]
  have hqh_ge2 : 2 ≤ q ^ h := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hnatdeg : f.natDegree = q ^ h := by
    dsimp only [f]
    have hlt : (Polynomial.X : F[X]).natDegree < (Polynomial.X ^ (q ^ h) : F[X]).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hnatdeg; omega
  have hsep : f.Separable := by
    rw [Polynomial.Separable]
    have hderiv : f.derivative = -1 := by
      dsimp only [f]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hchar0 : ((q ^ h : ℕ) : F) = 0 := by
        rw [hqh_eq, Nat.cast_pow, CharP.cast_eq_zero F (ringChar F), zero_pow (by positivity)]
      rw [hchar0]; simp
    rw [hderiv]; exact isCoprime_one_right.neg_right
  have hroots_eq : ∀ x : FQ, x ^ (q ^ h) = x := by
    haveI : Fact (ringChar F).Prime := ⟨hchar_prime⟩
    haveI : CharP FQ (ringChar F) := (RingHom.charP_iff_charP (algebraMap F FQ) (ringChar F)).mp (ringChar.charP F)
    let S : Subalgebra F FQ :=
      { carrier := {x : FQ | x ^ (q ^ h) = x}
        mul_mem' := fun {x y} hx hy => by dsimp at hx hy ⊢; rw [mul_pow, hx, hy]
        one_mem' := by simp
        add_mem' := fun {x y} hx hy => by dsimp at hx hy ⊢; rw [hqh_eq, add_pow_char_pow, ← hqh_eq, hx, hy]
        zero_mem' := by dsimp; rw [zero_pow (by positivity)]
        algebraMap_mem' := fun c => by
          dsimp; rw [← map_pow]; congr 1
          have hc : c ^ q = c := FiniteField.pow_card c
          clear * - hc
          induction h with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ih, hc] }
    have hgen : Algebra.adjoin F (f.rootSet FQ) = ⊤ := Polynomial.SplittingField.adjoin_rootSet f
    have hle : Algebra.adjoin F (f.rootSet FQ) ≤ S := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Polynomial.mem_rootSet_of_ne hf_ne] at hy
      simp only [f, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, sub_eq_zero] at hy
      exact hy
    intro x
    have hx : x ∈ Algebra.adjoin F (f.rootSet FQ) := by rw [hgen]; trivial
    exact hle hx
  haveI : Finite FQ := Set.finite_univ_iff.mp ((Finset.finite_toSet (f.map (algebraMap F FQ)).roots.toFinset).subset fun x _ => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne)]
    simp only [f, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, sub_eq_zero]
    exact hroots_eq x)
  letI : Fintype FQ := Fintype.ofFinite FQ
  have hcard_FQ : Fintype.card FQ = q ^ h := by
    have huniv : (Finset.univ : Finset FQ) = (f.map (algebraMap F FQ)).roots.toFinset := by
      ext x
      simp only [Finset.mem_univ, true_iff, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne),
        f, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, sub_eq_zero]
      exact hroots_eq x
    rw [← Finset.card_univ, huniv, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map)]
    have hs := Polynomial.SplittingField.splits f
    rw [Polynomial.splits_iff_card_roots] at hs
    rw [hs, Polynomial.natDegree_map, hnatdeg]
  haveI : Module.Finite F FQ := ⟨⟨Finset.univ, by simp⟩⟩
  have hfinrank_FQ : Module.finrank F FQ = h := by
    have hcard_pow := Module.card_eq_pow_finrank (K := F) (V := FQ)
    rw [hcard_FQ] at hcard_pow
    exact (Nat.pow_right_injective (by omega : 2 ≤ q)) hcard_pow.symm
  let eFQ : FQ ≃ₗ[F] (Fin h → F) :=
    (Module.finBasis F FQ).equivFun.trans (LinearEquiv.funCongrLeft F F (finCongr hfinrank_FQ.symm))
  let ePair : (Fin (2 * h) → F) ≃ₗ[F] (FQ × FQ) :=
    { toFun := fun v => (eFQ.symm (fun j => v ⟨j.1, by omega⟩), eFQ.symm (fun j => v ⟨h + j.1, by omega⟩))
      invFun := fun p idx => if hlt : idx.1 < h then eFQ p.1 ⟨idx.1, hlt⟩ else eFQ p.2 ⟨idx.1 - h, by omega⟩
      map_add' := fun u v => by ext <;> simp only [Prod.fst_add, Prod.snd_add, ← map_add] <;> congr 1
      map_smul' := fun c v => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, ← map_smul] <;> congr 1
      left_inv := fun v => by
        funext idx; dsimp only
        split_ifs with hlt
        · simp [eFQ.apply_symm_apply]
        · simp [eFQ.apply_symm_apply, show h + (idx.1 - h) = idx.1 by omega]
      right_inv := fun p => by
        ext
        · dsimp only; apply eFQ.injective; rw [eFQ.apply_symm_apply]; funext j; simp [j.2]
        · dsimp only; apply eFQ.injective; rw [eFQ.apply_symm_apply]; funext j
          have hnot : ¬(h + j.1 < h) := by omega
          simp [hnot] }
  let eqFQ : Fin (q ^ h) ≃ FQ := (Fintype.equivFinOfCardEq hcard_FQ).symm
  let vDir : Fin K → FQ × FQ := fun k =>
    if hk : k.1 < K - 1 then (1, eqFQ ⟨k.1, by omega⟩) else (0, 1)
  have hdet_ne : ∀ i j : Fin K, i ≠ j → (vDir i).1 * (vDir j).2 - (vDir i).2 * (vDir j).1 ≠ 0 := by
    intro i j hij; dsimp only [vDir]
    split_ifs with hi hj hj
    · simp only [one_mul, mul_one, sub_ne_zero]
      intro h'; exact hij (Fin.ext (by simpa using congrArg Fin.val (eqFQ.injective h'))).symm
    · simp
    · simp
    · exact absurd (Fin.ext (by omega)) hij
  have heAll_mem : (Finset.univ : Finset (Fin K)) ∈ H.edges :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  let eAll : ↥H.edges := ⟨Finset.univ, heAll_mem⟩
  let maskN (z : Fin (2 * K * h) → F) (k : Fin K) : FQ × FQ :=
    ePair (fun idx => z ⟨k.1 * (2 * h) + idx.1, by
      have hk' := k.2; have hi' := idx.2
      calc k.1 * (2 * h) + idx.1 < k.1 * (2 * h) + 2 * h := Nat.add_lt_add_left hi' _
        _ = (k.1 + 1) * (2 * h) := by ring
        _ ≤ K * (2 * h) := Nat.mul_le_mul_right _ hk'
        _ = 2 * K * h := by ring⟩)
  have hmaskN_add : ∀ z1 z2 k, maskN (z1 + z2) k = maskN z1 k + maskN z2 k := by
    intro z1 z2 k; dsimp only [maskN]; rw [← map_add]; congr 1
  let getZAll (k : Fin K) (z : ∀ e : {e : ↥H.edges // k ∈ e.1}, Fin (2 * K * h) → F) : Fin (2 * K * h) → F :=
    z ⟨eAll, Finset.mem_univ k⟩
  let ls : LinearSecAgg F H 2 0 :=
    { L := 2 * h
      hL := by omega
      keyDim := fun _ => 2 * K * h
      xDim := fun _ => 2 * h
      yDim := fun _ _ _ => h
      enc1 := fun k w z => ePair.symm (ePair w + maskN (getZAll k z) k)
      enc2 := fun A _ k _ _ z =>
        let sumN : FQ × FQ := ∑ i ∈ A, maskN (getZAll k z) i
        eFQ ((vDir k).1 * sumN.1 + (vDir k).2 * sumN.2)
      enc1_add := fun k w1 w2 z1 z2 => by
        dsimp only [getZAll]
        change ePair.symm (ePair (w1 + w2) + maskN (z1 ⟨eAll, Finset.mem_univ k⟩ + z2 ⟨eAll, Finset.mem_univ k⟩) k) =
          ePair.symm (ePair w1 + maskN (z1 ⟨eAll, Finset.mem_univ k⟩) k) +
          ePair.symm (ePair w2 + maskN (z2 ⟨eAll, Finset.mem_univ k⟩) k)
        rw [map_add, hmaskN_add, ← map_add]
        congr 1; ext <;> simp <;> ring
      enc2_add := fun A hA k hk w1 w2 z1 z2 => by
        dsimp only [getZAll]
        have hsum : ∑ i ∈ A, maskN (z1 ⟨eAll, Finset.mem_univ k⟩ + z2 ⟨eAll, Finset.mem_univ k⟩) i =
            (∑ i ∈ A, maskN (z1 ⟨eAll, Finset.mem_univ k⟩) i) + (∑ i ∈ A, maskN (z2 ⟨eAll, Finset.mem_univ k⟩) i) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hmaskN_add _ _ i
        change eFQ ((vDir k).1 * (∑ i ∈ A, maskN (z1 ⟨eAll, Finset.mem_univ k⟩ + z2 ⟨eAll, Finset.mem_univ k⟩) i).1 +
          (vDir k).2 * (∑ i ∈ A, maskN (z1 ⟨eAll, Finset.mem_univ k⟩ + z2 ⟨eAll, Finset.mem_univ k⟩) i).2) = _
        rw [hsum, Prod.fst_add, Prod.snd_add, mul_add, mul_add, ← map_add]
        congr 1; ring }
  have hdec : ls.toSecAggScheme.IsDecodable := by
    apply ls.isDecodable_of_kernel
    intro A U2 hA hsub hU2 w z hX hY
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < U2.card)
    have hXi : ∀ k ∈ A, ePair (w k) + maskN (z eAll) k = 0 := by
      intro k hk
      have h0 := hX k hk
      dsimp only [ls, getZAll] at h0
      exact ePair.symm.injective (h0.trans (map_zero _).symm)
    have hYi : ∀ k ∈ U2, (vDir k).1 * (∑ u ∈ A, maskN (z eAll) u).1 + (vDir k).2 * (∑ u ∈ A, maskN (z eAll) u).2 = 0 := by
      intro k hk
      have h0 := hY k hk
      dsimp only [ls, getZAll] at h0
      exact eFQ.injective (h0.trans (map_zero _).symm)
    set S1 := (∑ u ∈ A, maskN (z eAll) u).1
    set S2 := (∑ u ∈ A, maskN (z eAll) u).2
    have hi0 := hYi i hi; have hj0 := hYi j hj; have hdet := hdet_ne i j hij
    have hS1 : S1 = 0 := (mul_eq_zero.mp (by
      calc ((vDir i).1 * (vDir j).2 - (vDir i).2 * (vDir j).1) * S1
          = (vDir j).2 * ((vDir i).1 * S1 + (vDir i).2 * S2) - (vDir i).2 * ((vDir j).1 * S1 + (vDir j).2 * S2) := by ring
        _ = 0 := by rw [hi0, hj0]; ring)).resolve_left hdet
    have hS2 : S2 = 0 := (mul_eq_zero.mp (by
      calc ((vDir i).1 * (vDir j).2 - (vDir i).2 * (vDir j).1) * S2
          = (vDir i).1 * ((vDir j).1 * S1 + (vDir j).2 * S2) - (vDir j).1 * ((vDir i).1 * S1 + (vDir i).2 * S2) := by ring
        _ = 0 := by rw [hi0, hj0]; ring)).resolve_left hdet
    have hsumN : ∑ u ∈ A, maskN (z eAll) u = 0 := Prod.ext hS1 hS2
    have hsumW : ePair (fun l => ∑ u ∈ A, w u l) = 0 := by
      have h1 : ePair (fun l => ∑ u ∈ A, w u l) = ∑ u ∈ A, ePair (w u) := by
        rw [← map_sum]; congr 1; funext l; simp [Finset.sum_apply]
      rw [h1]
      have h2 : ∑ u ∈ A, (ePair (w u) + maskN (z eAll) u) = 0 := Finset.sum_eq_zero fun u hu => hXi u hu
      rw [Finset.sum_add_distrib, hsumN, add_zero] at h2; exact h2
    exact congrFun (ePair.injective (hsumW.trans (map_zero _).symm))
  have hsec : ls.toSecAggScheme.IsSecure := by
    apply ls.isSecure_of_keyShift_max (by omega) (by omega)
    intro A C hA hC Δw hΔwC hΔwSum
    have hC_empty : C = ∅ := Finset.card_eq_zero.mp hC
    let Δz : ∀ e : ↥H.edges, Fin (ls.keyDim e) → F := fun _ idx =>
      let k_nat := idx.1 / (2 * h)
      let r_nat := idx.1 % (2 * h)
      if hk : k_nat < K then -Δw ⟨k_nat, hk⟩ ⟨r_nat, Nat.mod_lt _ (by omega)⟩ else 0
    have hmask_eq : ∀ k : Fin K, maskN (Δz eAll) k = -ePair (Δw k) := by
      intro k; dsimp only [maskN]; rw [← map_neg]; congr 1; funext idx; dsimp only [Δz]
      have hdiv : (k.1 * (2 * h) + idx.1) / (2 * h) = k.1 := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt idx.2, add_zero]
      have hmod : (k.1 * (2 * h) + idx.1) % (2 * h) = idx.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.2]
      simp only [hdiv, hmod, k.2, ↓reduceDIte, Pi.neg_apply]; rfl
    refine ⟨Δz, fun e hnd => ?_, fun k => ?_, fun k hk => ?_⟩
    · rw [hC_empty] at hnd; exact absurd (Finset.disjoint_empty_right _) hnd
    · dsimp only [ls, getZAll]; rw [hmask_eq k, add_neg_cancel, map_zero]
    · dsimp only [ls, getZAll]
      have hsum : ∑ i ∈ A, maskN (Δz eAll) i = 0 := by
        rw [Finset.sum_congr rfl fun i _ => hmask_eq i, Finset.sum_neg_distrib, ← map_sum]
        have hA0 : ∑ i ∈ A, Δw i = 0 := by
          funext idx; have h := hΔwSum idx; rw [hC_empty, Finset.sdiff_empty] at h; simpa [Finset.sum_apply] using h
        rw [hA0, map_zero, neg_zero]
      rw [hsum]; simp
  refine ⟨ls, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
  show ls.toSecAggScheme.AchievesRates 1 (1 / 2 : ℝ) (fun _ => (K : ℝ))
  apply ls.achievesRates_of_valid ⟨hdec, hsec⟩
  · intro k; dsimp only [ls]; rw [div_self (by positivity)]
  · intro A hA k hk; dsimp only [ls]; push_cast
    have hh_ne : (h : ℝ) ≠ 0 := by positivity
    rw [show (h : ℝ) / (2 * (h : ℝ)) = 1 / 2 by field_simp [hh_ne]]
  · intro e; dsimp only [ls]; push_cast
    have hh_ne : (h : ℝ) ≠ 0 := by positivity
    rw [show 2 * (K : ℝ) * (h : ℝ) / (2 * (h : ℝ)) = (K : ℝ) by field_simp [hh_ne]]

set_option maxHeartbeats 800000 in
/-- **Theorem 3 Part 2c (Pre-Fixed-Field Minimum at `(K, 2, 0, K)` — Converse)**:
    Over any pre-fixed finite field `F` of size `q`, any valid scheme on `K_K^{(K)}` at
    `(K, 2, 0)` achieving `(1, 1 / 2, K)` under integral base-`q` entropies satisfies
    `2 * Nat.clog q (K - 1) ≤ sch.L`. -/
theorem thm_koszul_scheme_part2_prefixed_converse {K : ℕ} (hK : 3 ≤ K)
    (sch : SecAggScheme (Hypergraph.completeUniform K K (by omega)) 2 0)
    (hach : sch.AchievesCommonRates 1 (1 / 2 : ℝ) (K : ℝ))
    (hintY : ∀ (U1 : Finset (Fin K)) (hU1 : 2 ≤ U1.card) (k : Fin K) (hk : k ∈ U1),
      ∃ m : ℕ, Hq sch.q sch.dist (sch.Y U1 hU1 k hk) = (m : ℝ))
    (hintZ : ∀ e : ↥(Hypergraph.completeUniform K K (by omega)).edges,
      ∃ m : ℕ, Hq sch.q sch.dist (sch.Z e) = (m : ℝ)) :
    2 * Nat.clog sch.q (K - 1) ≤ sch.L := by
  classical
  have hq_posR : (0 : ℝ) < (sch.q : ℝ) := by exact_mod_cast (show 0 < sch.q by have := sch.two_le_q; omega)
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : Finset (Fin K) := Finset.univ
  have hA : 2 ≤ A.card := by simp [A]; omega
  -- Step 1: `H_q(Σ_A | X_all) = L`, `H_q(Y_k^A) = L / 2`, `H_q(Σ_A | X_all, Y_i^A, Y_j^A) = 0`.
  have hpriv : IqCond sch.q sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) = 0 :=
    (sch.lem_prelim_round1_privacy hach.1 (by omega) (by omega) ∅ (by simp)).1
  have hSig_X : H2Cond sch.dist (sch.Sigma A) sch.XAll = (sch.L : ℝ) * log2 sch.q := by
    unfold IqCond at hpriv
    have hpriv2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) = 0 :=
      (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
    have hI0 : I2Cond sch.dist (sch.Sigma A) sch.XAll (sch.D ∅) = 0 := by
      have hcomp : sch.Sigma A = (fun w : ∀ _ : ↥(Hypergraph.honestUsers (∅ : Finset (Fin K))), Fin sch.L → sch.F =>
          fun l => ∑ k : Fin K, w ⟨k, by simp [Hypergraph.honestUsers]⟩ l) ∘ sch.WSet (Hypergraph.honestUsers ∅) := by
        funext ω l; simp [SecAggScheme.Sigma, SecAggScheme.WSet, A]
      have hle : I2Cond sch.dist (sch.Sigma A) sch.XAll (sch.D ∅) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers ∅)) sch.XAll (sch.D ∅) := by
        rw [hcomp]; exact I2Cond_comp_left_le _ _ _ _ _
      exact le_antisymm (hle.trans (le_of_eq hpriv2)) (I2Cond_nonneg _ _ _ _)
    have hH_D : H2Cond sch.dist (sch.Sigma A) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
      have h := sch.HqCond_Sigma_D ∅ A (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (Finset.disjoint_empty_right _)
      unfold HqCond at h; exact (div_eq_iff (ne_of_gt hqpos)).mp h
    rw [I2Cond_eq_sub] at hI0
    have hle1 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XAll ω, sch.D ∅ ω)) ≤ H2Cond sch.dist (sch.Sigma A) sch.XAll :=
      H2Cond_comp_right_le _ _ _ Prod.fst
    have hle2 : H2Cond sch.dist (sch.Sigma A) sch.XAll ≤ H2 sch.dist (sch.Sigma A) := H2Cond_le _ _ _
    have hH_Sig : H2 sch.dist (sch.Sigma A) ≤ (sch.L : ℝ) * log2 sch.q := by
      have hle := H2_le_log2_card sch.dist (sch.Sigma A)
      have hcard : Fintype.card (Fin sch.L → sch.F) = sch.q ^ sch.L := by simp [SecAggScheme.q]
      rw [hcard, Nat.cast_pow, log2, Real.log_pow, mul_div_assoc] at hle
      exact hle
    linarith
  have hY_le : ∀ k : Fin K, H2 sch.dist (sch.Y A hA k (Finset.mem_univ k)) ≤ ((sch.L : ℝ) / 2) * log2 sch.q := by
    intro k
    have h := hach.2.2.1 A hA k (Finset.mem_univ k)
    unfold Hq at h
    rw [div_le_iff₀ (Nat.cast_pos.mpr sch.hL), div_le_iff₀ hqpos] at h
    linarith
  have hdec_pair : ∀ i j : Fin K, i ≠ j →
      H2Cond sch.dist (sch.Sigma A)
        (fun ω => (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))) = 0 := by
    intro i j hij
    let U2 : Finset (Fin K) := {i, j}
    have hU2 : 2 ≤ U2.card := by rw [Finset.card_pair hij]
    have hdec := hach.1.1 A U2 hA (Finset.subset_univ _) hU2
    unfold HqCond at hdec
    have hdec2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A U2 hA (Finset.subset_univ _) ω)) = 0 :=
      (div_eq_zero_iff.mp hdec).resolve_right (ne_of_gt hqpos)
    let fPair : (∀ k, sch.XType k) × (sch.YType A hA i × sch.YType A hA j) →
        (∀ k : ↥A, sch.XType k.1) × (∀ k : ↥U2, sch.YType A hA k.1) :=
      fun p => (fun k => p.1 k.1, fun k =>
        if hk : k.1 = i then hk ▸ p.2.1
        else (by
          have hkj : k.1 = j := Finset.mem_singleton.mp ((Finset.mem_insert.mp k.2).resolve_left hk)
          exact hkj ▸ p.2.2))
    have hcomp : (fun ω => (sch.XSet A ω, sch.YSet A U2 hA (Finset.subset_univ _) ω)) =
        fPair ∘ (fun ω => (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))) := by
      funext ω; ext k
      · rfl
      · dsimp only [Function.comp, fPair, SecAggScheme.YSet]
        rcases k with ⟨kv, hkv⟩
        split_ifs with hk
        · dsimp only at hk; subst hk; rfl
        · have hkj : kv = j := Finset.mem_singleton.mp ((Finset.mem_insert.mp hkv).resolve_left hk)
          subst hkj; rfl
    have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A)
      (fun ω => (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))) fPair
    rw [← hcomp] at hle
    exact le_antisymm (hle.trans (le_of_eq hdec2)) (H2Cond_nonneg _ _ _)
  have hY_eq : ∀ k : Fin K, Hq sch.q sch.dist (sch.Y A hA k (Finset.mem_univ k)) = (sch.L : ℝ) / 2 := by
    intro k
    let k' : Fin K := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : k ≠ k' := by
      dsimp only [k']; split_ifs with h0
      · intro h'; have := congrArg Fin.val h'; simp at this; omega
      · intro h'; exact h0 (congrArg Fin.val h')
    have hdec0 := hdec_pair k k' hne
    have h1 : (sch.L : ℝ) * log2 sch.q ≤ H2Cond sch.dist
        (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) sch.XAll := by
      have hI : H2Cond sch.dist (sch.Sigma A) sch.XAll -
          H2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))) =
          I2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) sch.XAll := by
        rw [I2Cond_eq_sub]; congr 1; unfold H2Cond
        have e1 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma A ω, (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))))
          { toFun := fun p => (p.1, (p.2.2, p.2.1)), invFun := fun p => (p.1, (p.2.2, p.2.1)), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have e2 := H2_comp_equiv sch.dist (fun ω => (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)))
          (Equiv.prodComm _ _)
        change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
        rw [← e1, ← e2]; rfl
      rw [I2Cond_comm, I2Cond_eq_sub] at hI
      linarith [H2Cond_nonneg sch.dist (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))
        (fun ω => (sch.Sigma A ω, sch.XAll ω))]
    have h2 : H2Cond sch.dist
        (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) sch.XAll ≤
        H2 sch.dist (sch.Y A hA k (Finset.mem_univ k)) + H2 sch.dist (sch.Y A hA k' (Finset.mem_univ k')) := by
      calc _ ≤ H2 sch.dist (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) := H2Cond_le _ _ _
        _ ≤ _ := by
          have hsub := H2Cond_subadd_pair sch.dist (sch.Y A hA k (Finset.mem_univ k)) (sch.Y A hA k' (Finset.mem_univ k')) (fun _ => ())
          rwa [H2Cond_unit_right, H2Cond_unit_right, H2Cond_unit_right] at hsub
    have hH2_eq : H2 sch.dist (sch.Y A hA k (Finset.mem_univ k)) = ((sch.L : ℝ) / 2) * log2 sch.q := by
      linarith [hY_le k, hY_le k']
    unfold Hq; rw [hH2_eq, mul_div_cancel_right₀ _ (ne_of_gt hqpos)]
  obtain ⟨h, hh⟩ := hintY A hA ⟨0, by omega⟩ (Finset.mem_univ _)
  have hL_eq : sch.L = 2 * h := by
    have h1 : (h : ℝ) = (sch.L : ℝ) / 2 := by rw [← hh, hY_eq]
    exact (show (2 * h : ℕ) = sch.L by exact_mod_cast (show (2 * h : ℝ) = (sch.L : ℝ) by linarith)).symm
  have hL2h : (sch.L : ℝ) = 2 * (h : ℝ) := by rw [hL_eq]; push_cast; ring
  have hY_cond_eq : ∀ k : Fin K, H2Cond sch.dist (sch.Y A hA k (Finset.mem_univ k)) sch.XAll = (h : ℝ) * log2 sch.q := by
    intro k
    let k' : Fin K := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : k ≠ k' := by
      dsimp only [k']; split_ifs with h0
      · intro h'; have := congrArg Fin.val h'; simp at this; omega
      · intro h'; exact h0 (congrArg Fin.val h')
    have hdec0 := hdec_pair k k' hne
    have h1 : (sch.L : ℝ) * log2 sch.q ≤ H2Cond sch.dist
        (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) sch.XAll := by
      have hI : H2Cond sch.dist (sch.Sigma A) sch.XAll -
          H2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))) =
          I2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) sch.XAll := by
        rw [I2Cond_eq_sub]; congr 1; unfold H2Cond
        have e1 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma A ω, (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))))
          { toFun := fun p => (p.1, (p.2.2, p.2.1)), invFun := fun p => (p.1, (p.2.2, p.2.1)), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have e2 := H2_comp_equiv sch.dist (fun ω => (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)))
          (Equiv.prodComm _ _)
        change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
        rw [← e1, ← e2]; rfl
      rw [I2Cond_comm, I2Cond_eq_sub] at hI
      linarith [H2Cond_nonneg sch.dist (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))
        (fun ω => (sch.Sigma A ω, sch.XAll ω))]
    have hsub := H2Cond_subadd_pair sch.dist (sch.Y A hA k (Finset.mem_univ k)) (sch.Y A hA k' (Finset.mem_univ k')) sch.XAll
    have hle1 : H2Cond sch.dist (sch.Y A hA k (Finset.mem_univ k)) sch.XAll ≤ (h : ℝ) * log2 sch.q := by
      have := hY_le k; rw [hL2h] at this; have hle := H2Cond_le sch.dist (sch.Y A hA k (Finset.mem_univ k)) sch.XAll; linarith
    have hle2 : H2Cond sch.dist (sch.Y A hA k' (Finset.mem_univ k')) sch.XAll ≤ (h : ℝ) * log2 sch.q := by
      have := hY_le k'; rw [hL2h] at this; have hle := H2Cond_le sch.dist (sch.Y A hA k' (Finset.mem_univ k')) sch.XAll; linarith
    rw [hL2h] at h1; linarith
  have hY_indep : ∀ i j : Fin K, i ≠ j →
      I2Cond sch.dist (sch.Y A hA i (Finset.mem_univ i)) (sch.Y A hA j (Finset.mem_univ j)) sch.XAll = 0 := by
    intro i j hij
    have hdec0 := hdec_pair i j hij
    have h1 : (sch.L : ℝ) * log2 sch.q ≤ H2Cond sch.dist
        (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) sch.XAll := by
      have hI : H2Cond sch.dist (sch.Sigma A) sch.XAll -
          H2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))) =
          I2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) sch.XAll := by
        rw [I2Cond_eq_sub]; congr 1; unfold H2Cond
        have e1 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma A ω, (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))))
          { toFun := fun p => (p.1, (p.2.2, p.2.1)), invFun := fun p => (p.1, (p.2.2, p.2.1)), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have e2 := H2_comp_equiv sch.dist (fun ω => (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)))
          (Equiv.prodComm _ _)
        change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
        rw [← e1, ← e2]; rfl
      rw [I2Cond_comm, I2Cond_eq_sub] at hI
      linarith [H2Cond_nonneg sch.dist (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))
        (fun ω => (sch.Sigma A ω, sch.XAll ω))]
    have hEq := I2Cond_eq_add_sub sch.dist (sch.Y A hA i (Finset.mem_univ i)) (sch.Y A hA j (Finset.mem_univ j)) sch.XAll
    have hge := I2Cond_nonneg sch.dist (sch.Y A hA i (Finset.mem_univ i)) (sch.Y A hA j (Finset.mem_univ j)) sch.XAll
    rw [hL2h] at h1; linarith [hY_cond_eq i, hY_cond_eq j]
  have hY_det_Sig : ∀ k : Fin K,
      H2Cond sch.dist (sch.Y A hA k (Finset.mem_univ k)) (fun ω => (sch.Sigma A ω, sch.XAll ω)) = 0 := by
    intro k
    let k' : Fin K := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : k ≠ k' := by
      dsimp only [k']; split_ifs with h0
      · intro h'; have := congrArg Fin.val h'; simp at this; omega
      · intro h'; exact h0 (congrArg Fin.val h')
    have hdec0 := hdec_pair k k' hne
    have hsub := H2Cond_subadd_pair sch.dist (sch.Y A hA k (Finset.mem_univ k)) (sch.Y A hA k' (Finset.mem_univ k')) sch.XAll
    have hI : H2Cond sch.dist (sch.Sigma A) sch.XAll -
        H2Cond sch.dist (sch.Sigma A)
          (fun ω => (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))) =
        H2Cond sch.dist
          (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) sch.XAll -
        H2Cond sch.dist
          (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))
          (fun ω => (sch.Sigma A ω, sch.XAll ω)) := by
      have h1 : H2Cond sch.dist (sch.Sigma A) sch.XAll -
          H2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))) =
          I2Cond sch.dist (sch.Sigma A)
            (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)) sch.XAll := by
        rw [I2Cond_eq_sub]; congr 1; unfold H2Cond
        have e1 := H2_comp_equiv sch.dist (fun ω => (sch.Sigma A ω, (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))))
          { toFun := fun p => (p.1, (p.2.2, p.2.1)), invFun := fun p => (p.1, (p.2.2, p.2.1)), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have e2 := H2_comp_equiv sch.dist (fun ω => (sch.XAll ω, (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω)))
          (Equiv.prodComm _ _)
        change H2 sch.dist _ - H2 sch.dist _ = H2 sch.dist _ - H2 sch.dist _
        rw [← e1, ← e2]; rfl
      rw [h1, I2Cond_comm, I2Cond_eq_sub]
    have hpair0 : H2Cond sch.dist
        (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))
        (fun ω => (sch.Sigma A ω, sch.XAll ω)) = 0 := by
      have hge := H2Cond_nonneg sch.dist
        (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))
        (fun ω => (sch.Sigma A ω, sch.XAll ω))
      have hSig_X' := hSig_X; rw [hL2h] at hSig_X'
      linarith [hY_cond_eq k, hY_cond_eq k']
    have hle := H2Cond_comp_left_le sch.dist
      (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Y A hA k' (Finset.mem_univ k') ω))
      Prod.fst (fun ω => (sch.Sigma A ω, sch.XAll ω))
    exact le_antisymm (hle.trans (le_of_eq hpair0)) (H2Cond_nonneg _ _ _)
  -- Step 2: Pick a positive-probability realization `x0` of `XAll`, and build `P0 : ProbDist sch.Omega`.
  let pX (x : ∀ k, sch.XType k) : ℝ := (sch.dist.map sch.XAll).pmf x
  have hpX_nonneg : ∀ x, 0 ≤ pX x := fun x => (sch.dist.map sch.XAll).nonneg x
  have hpX_sum : ∑ x, pX x = 1 := (sch.dist.map sch.XAll).sum_one
  have hex_x0 : ∃ x0, 0 < pX x0 := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ x, pX x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (hpX_nonneg x)
    linarith
  obtain ⟨x0, hx0_pos⟩ := hex_x0
  let condP (x : ∀ k, sch.XType k) (hx : 0 < pX x) : ProbDist sch.Omega :=
    { pmf := fun ω => if sch.XAll ω = x then sch.dist.pmf ω / pX x else 0
      nonneg := fun ω => by split_ifs; exact div_nonneg (sch.dist.nonneg ω) (le_of_lt hx); exact le_rfl
      sum_one := by
        rw [← Finset.sum_filter, ← Finset.sum_div]
        have hsum : ∑ ω ∈ Finset.univ.filter (fun ω => sch.XAll ω = x), sch.dist.pmf ω = pX x := by
          dsimp only [pX, ProbDist.map]
          convert Finset.sum_filter (s := Finset.univ) (p := fun ω => sch.XAll ω = x) (f := sch.dist.pmf)
        rw [hsum, div_self (ne_of_gt hx)] }
  let P0 : ProbDist sch.Omega := condP x0 hx0_pos
  -- Fiber decomposition of `H2Cond sch.dist f sch.XAll`:
  have hfiber_decomp : ∀ {α : Type} [Fintype α] (f : sch.Omega → α),
      H2Cond sch.dist f sch.XAll =
        ∑ x : ∀ k, sch.XType k, pX x * (if hx : 0 < pX x then H2 (condP x hx) f else 0) := by
    intro α _ f
    unfold H2Cond H2 shannonEntropy
    rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (∑ a : α, negPLogP ((sch.dist.map (fun ω => (f ω, sch.XAll ω))).pmf (a, x))) - negPLogP (pX x) = _
    by_cases hx : 0 < pX x
    · rw [dif_pos hx]
      have hterm : ∀ a : α,
          negPLogP ((sch.dist.map (fun ω => (f ω, sch.XAll ω))).pmf (a, x)) =
          pX x * negPLogP (((condP x hx).map f).pmf a) +
          (((condP x hx).map f).pmf a) * negPLogP (pX x) := by
        intro a
        have hpa : (sch.dist.map (fun ω => (f ω, sch.XAll ω))).pmf (a, x) = pX x * (((condP x hx).map f).pmf a) := by
          dsimp only [ProbDist.map, condP]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h1 : f ω = a <;> by_cases h2 : sch.XAll ω = x <;>
            simp [h1, h2, mul_div_cancel₀ _ (ne_of_gt hx)]
        rw [hpa]
        have h1 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → negPLogP (u * v) = u * negPLogP v + v * negPLogP u := by
          intro u v hu hv
          by_cases hu0 : u = 0
          · subst hu0; simp [negPLogP]
          · by_cases hv0 : v = 0
            · subst hv0; simp [negPLogP]
            · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
              have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
              unfold negPLogP log2
              rw [if_neg (not_le.mpr (mul_pos hu' hv')), if_neg (not_le.mpr hu'), if_neg (not_le.mpr hv'),
                  Real.log_mul hu0 hv0]; ring
        exact h1 _ _ (le_of_lt hx) (((condP x hx).map f).nonneg a)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ((condP x hx).map f).sum_one, one_mul, add_sub_cancel_right]
    · rw [dif_neg hx, mul_zero]
      have hpx0 : pX x = 0 := le_antisymm (not_lt.mp hx) (hpX_nonneg x)
      rw [hpx0]; simp only [negPLogP, le_refl, ↓reduceIte, sub_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : (sch.dist.map (fun ω => (f ω, sch.XAll ω))).pmf (a, x) = 0 := by
        refine le_antisymm ?_ ((sch.dist.map _).nonneg _)
        calc (sch.dist.map (fun ω => (f ω, sch.XAll ω))).pmf (a, x)
            ≤ pX x := by
              dsimp only [pX, ProbDist.map]
              refine Finset.sum_le_sum fun ω _ => ?_
              by_cases h1 : f ω = a <;> by_cases h2 : sch.XAll ω = x <;> simp [h1, h2, sch.dist.nonneg ω]
          _ = 0 := hpx0
      rw [h0]; simp [negPLogP]
  -- 1) `H2 P0 Σ_A = L * log2 q`, so `P0.map Σ_A = ProbDist.uniform`!
  have hP0_Sig : H2 P0 (sch.Sigma A) = (sch.L : ℝ) * log2 sch.q := by
    have hmax : ∀ x, (if hx : 0 < pX x then H2 (condP x hx) (sch.Sigma A) else 0) ≤ (sch.L : ℝ) * log2 sch.q := by
      intro x; split_ifs with hx
      · have hle := H2_le_log2_card (condP x hx) (sch.Sigma A)
        have hcard : Fintype.card (Fin sch.L → sch.F) = sch.q ^ sch.L := by simp [SecAggScheme.q]
        rw [hcard, Nat.cast_pow, log2, Real.log_pow, mul_div_assoc] at hle; exact hle
      · positivity
    have hEq := hSig_X; rw [hfiber_decomp (sch.Sigma A)] at hEq
    have hle_P0 : H2 P0 (sch.Sigma A) ≤ (sch.L : ℝ) * log2 sch.q := by have := hmax x0; rwa [dif_pos hx0_pos] at this
    by_contra hne
    have hlt : H2 P0 (sch.Sigma A) < (sch.L : ℝ) * log2 sch.q := lt_of_le_of_ne hle_P0 hne
    have hstrict := Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hmax x) (hpX_nonneg x))
      ⟨x0, Finset.mem_univ _, by rw [dif_pos hx0_pos]; exact mul_lt_mul_of_pos_left hlt hx0_pos⟩
    rw [← Finset.sum_mul, hpX_sum, one_mul] at hstrict
    linarith
  have hP0_Sig_unif : ∀ s : Fin sch.L → sch.F, (P0.map (sch.Sigma A)).pmf s = ((sch.q ^ sch.L : ℕ) : ℝ)⁻¹ := by
    have hcard : Fintype.card (Fin sch.L → sch.F) = sch.q ^ sch.L := by simp [SecAggScheme.q]
    have hEq : shannonEntropy (P0.map (sch.Sigma A)) = log2 (Fintype.card (Fin sch.L → sch.F) : ℝ) := by
      rw [hcard, Nat.cast_pow, log2, Real.log_pow, mul_div_assoc]; exact hP0_Sig
    have hunif := (shannonEntropy_eq_log2_card_iff (P0.map (sch.Sigma A))).mp hEq
    intro s; rw [hunif]; simp [ProbDist.uniform, hcard]
  -- 2) `H2Cond P0 Y_k Σ_A = 0` for every `k`:
  have hP0_Y_det : ∀ k : Fin K, H2Cond P0 (sch.Y A hA k (Finset.mem_univ k)) (sch.Sigma A) = 0 := by
    intro k
    have h0 : H2Cond sch.dist (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Sigma A ω)) sch.XAll -
        H2Cond sch.dist (sch.Sigma A) sch.XAll = 0 := by
      have h2 := hY_det_Sig k; unfold H2Cond at h2 ⊢
      have heq := H2_comp_equiv sch.dist (fun ω => ((sch.Y A hA k (Finset.mem_univ k) ω, sch.Sigma A ω), sch.XAll ω))
        (Equiv.prodAssoc _ _ _)
      have heq' : H2 sch.dist (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, (sch.Sigma A ω, sch.XAll ω))) =
          H2 sch.dist (fun ω => ((sch.Y A hA k (Finset.mem_univ k) ω, sch.Sigma A ω), sch.XAll ω)) := heq
      linarith
    rw [hfiber_decomp, hfiber_decomp, ← Finset.sum_sub_distrib] at h0
    have hterm_nn : ∀ x, 0 ≤ pX x * (if hx : 0 < pX x then H2 (condP x hx) (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Sigma A ω)) else 0) -
        pX x * (if hx : 0 < pX x then H2 (condP x hx) (sch.Sigma A) else 0) := by
      intro x; rw [← mul_sub]; apply mul_nonneg (hpX_nonneg x)
      split_ifs with hx; exact H2Cond_nonneg _ _ _; linarith
    have hx0_z := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm_nn x)).mp h0 x0 (Finset.mem_univ x0)
    rw [← mul_sub, dif_pos hx0_pos, dif_pos hx0_pos] at hx0_z
    exact (mul_eq_zero.mp hx0_z).resolve_left (ne_of_gt hx0_pos)
  -- 3) For every `i ≠ j`, `H2 P0 Y_i + H2 P0 Y_j = H2 P0 (Y_i, Y_j) = L * log2 q`:
  have hP0_indep : ∀ i j : Fin K, i ≠ j →
      H2 P0 (sch.Y A hA i (Finset.mem_univ i)) + H2 P0 (sch.Y A hA j (Finset.mem_univ j)) =
      H2 P0 (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) := by
    intro i j hij
    have h0 : H2Cond sch.dist (sch.Y A hA i (Finset.mem_univ i)) sch.XAll +
        H2Cond sch.dist (sch.Y A hA j (Finset.mem_univ j)) sch.XAll -
        H2Cond sch.dist (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) sch.XAll = 0 := by
      have h1 := hY_indep i j hij; rw [I2Cond_eq_add_sub] at h1; exact h1
    rw [hfiber_decomp, hfiber_decomp, hfiber_decomp, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at h0
    have hfac : ∀ a b c d : ℝ, a * b + a * c - a * d = a * (b + c - d) := fun _ _ _ _ => by ring
    have hterm_nn : ∀ x, 0 ≤ pX x * (if hx : 0 < pX x then H2 (condP x hx) (sch.Y A hA i (Finset.mem_univ i)) else 0) +
        pX x * (if hx : 0 < pX x then H2 (condP x hx) (sch.Y A hA j (Finset.mem_univ j)) else 0) -
        pX x * (if hx : 0 < pX x then H2 (condP x hx) (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) else 0) := by
      intro x; rw [hfac]; apply mul_nonneg (hpX_nonneg x)
      split_ifs with hx
      · have hsub := H2Cond_subadd_pair (condP x hx) (sch.Y A hA i (Finset.mem_univ i)) (sch.Y A hA j (Finset.mem_univ j)) (fun _ => ())
        rw [H2Cond_unit_right, H2Cond_unit_right, H2Cond_unit_right] at hsub; linarith
      · linarith
    have hx0_z := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm_nn x)).mp h0 x0 (Finset.mem_univ x0)
    rw [hfac, dif_pos hx0_pos, dif_pos hx0_pos, dif_pos hx0_pos] at hx0_z
    linarith [(mul_eq_zero.mp hx0_z).resolve_left (ne_of_gt hx0_pos)]
  have hP0_pair_eq : ∀ i j : Fin K, i ≠ j →
      H2 P0 (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) = (sch.L : ℝ) * log2 sch.q := by
    intro i j hij
    have hdecP0 : H2Cond P0 (sch.Sigma A) (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) = 0 := by
      have h0 : H2Cond sch.dist (fun ω => (sch.Sigma A ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))) sch.XAll -
          H2Cond sch.dist (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) sch.XAll = 0 := by
        have h2 := hdec_pair i j hij; unfold H2Cond at h2 ⊢
        have e1 := H2_comp_equiv sch.dist (fun ω => ((sch.Sigma A ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)), sch.XAll ω))
          { toFun := fun p => (p.1.1, (p.2, p.1.2)), invFun := fun p => ((p.1, p.2.2), p.2.1), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have e2 := H2_comp_equiv sch.dist (fun ω => ((sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω), sch.XAll ω))
          (Equiv.prodComm _ _)
        have e1' : H2 sch.dist (fun ω => (sch.Sigma A ω, (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)))) =
            H2 sch.dist (fun ω => ((sch.Sigma A ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)), sch.XAll ω)) := e1
        have e2' : H2 sch.dist (fun ω => (sch.XAll ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))) =
            H2 sch.dist (fun ω => ((sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω), sch.XAll ω)) := e2
        linarith
      rw [hfiber_decomp, hfiber_decomp, ← Finset.sum_sub_distrib] at h0
      have hterm_nn : ∀ x, 0 ≤ pX x * (if hx : 0 < pX x then H2 (condP x hx) (fun ω => (sch.Sigma A ω, (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))) else 0) -
          pX x * (if hx : 0 < pX x then H2 (condP x hx) (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) else 0) := by
        intro x; rw [← mul_sub]; apply mul_nonneg (hpX_nonneg x)
        split_ifs with hx; exact H2Cond_nonneg _ _ _; linarith
      have hx0_z := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm_nn x)).mp h0 x0 (Finset.mem_univ x0)
      rw [← mul_sub, dif_pos hx0_pos, dif_pos hx0_pos] at hx0_z
      exact (mul_eq_zero.mp hx0_z).resolve_left (ne_of_gt hx0_pos)
    have hdetP0 : H2Cond P0 (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω)) (sch.Sigma A) = 0 := by
      have hle := H2Cond_subadd_pair P0 (sch.Y A hA i (Finset.mem_univ i)) (sch.Y A hA j (Finset.mem_univ j)) (sch.Sigma A)
      rw [hP0_Y_det i, hP0_Y_det j, add_zero] at hle; exact le_antisymm hle (H2Cond_nonneg _ _ _)
    have hcomm := H2_pair_comm P0 (sch.Sigma A) (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))
    unfold H2Cond at hdecP0 hdetP0; linarith
  -- 4) Since `K ≥ 3`, `H2 P0 Y_k = h * log2 q` for every `k`:
  have hP0_Yk : ∀ k : Fin K, H2 P0 (sch.Y A hA k (Finset.mem_univ k)) = (h : ℝ) * log2 sch.q := by
    intro k
    have hcard : 2 ≤ (Finset.univ.erase k).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k1, hk1, k2, hk2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase k).card)
    have h1 : k ≠ k1 := (Finset.mem_erase.mp hk1).1.symm
    have h2 : k ≠ k2 := (Finset.mem_erase.mp hk2).1.symm
    have e1 := (hP0_indep k k1 h1).trans (hP0_pair_eq k k1 h1)
    have e2 := (hP0_indep k k2 h2).trans (hP0_pair_eq k k2 h2)
    have e3 := (hP0_indep k1 k2 h12).trans (hP0_pair_eq k1 k2 h12)
    rw [hL2h] at e1 e2 e3; linarith
  -- 5) Independence of `Y_i, Y_j` under `P0` via `mutualInfo_eq_zero_iff_indep`:
  have hindep_prod : ∀ (i j : Fin K), i ≠ j → ∀ (yi : sch.YType A hA i) (yj : sch.YType A hA j),
      (P0.map (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))).pmf (yi, yj) =
      (P0.map (sch.Y A hA i (Finset.mem_univ i))).pmf yi *
      (P0.map (sch.Y A hA j (Finset.mem_univ j))).pmf yj := by
    intro i j hij yi yj
    let Pij := P0.map (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))
    have hfst : Pij.fst = P0.map (sch.Y A hA i (Finset.mem_univ i)) := by
      dsimp only [Pij, ProbDist.fst, ProbDist.map]
      congr 1; funext yi'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hEq : sch.Y A hA i (Finset.mem_univ i) ω = yi'
      · rw [if_pos hEq, Finset.sum_eq_single (sch.Y A hA j (Finset.mem_univ j) ω)]
        · simp [hEq]
        · intro yj' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hEq]; refine Finset.sum_eq_zero fun yj' _ => ?_; simp [hEq]
    have hsnd : Pij.snd = P0.map (sch.Y A hA j (Finset.mem_univ j)) := by
      dsimp only [Pij, ProbDist.snd, ProbDist.map]
      congr 1; funext yj'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hEq : sch.Y A hA j (Finset.mem_univ j) ω = yj'
      · rw [if_pos hEq, Finset.sum_eq_single (sch.Y A hA i (Finset.mem_univ i) ω)]
        · simp [hEq]
        · intro yi' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hEq]; refine Finset.sum_eq_zero fun yi' _ => ?_; simp [hEq]
    have hmi0 : mutualInfo Pij = 0 := by
      unfold mutualInfo; rw [hfst, hsnd]; have := hP0_indep i j hij; unfold H2 at this; linarith
    have heq := (mutualInfo_eq_zero_iff_indep Pij).mp hmi0
    have hpmf := congrArg (fun D : ProbDist _ => D.pmf (yi, yj)) heq
    simpa [ProbDist.prod, hfst, hsnd] using hpmf
  -- 6) Deterministic functions `fk k : (Fin sch.L → sch.F) → sch.YType A hA k` on `P0`:
  have hqL_pos : (0 : ℝ) < ((sch.q ^ sch.L : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos (show 0 < sch.q by have := sch.two_le_q; omega) sch.L)
  have hdet_fn : ∀ k : Fin K, ∃ fk : (Fin sch.L → sch.F) → sch.YType A hA k,
      ∀ ω, 0 < P0.pmf ω → sch.Y A hA k (Finset.mem_univ k) ω = fk (sch.Sigma A ω) := by
    intro k
    have hex_ω : ∀ s : Fin sch.L → sch.F, ∃ ω : sch.Omega, 0 < P0.pmf ω ∧ sch.Sigma A ω = s := by
      intro s
      have hps : 0 < (P0.map (sch.Sigma A)).pmf s := by rw [hP0_Sig_unif s]; exact inv_pos.mpr hqL_pos
      by_contra hall; push Not at hall
      have hsum0 : (P0.map (sch.Sigma A)).pmf s = 0 := by
        dsimp only [ProbDist.map]
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with hEq
        · exact le_antisymm (not_lt.mp fun hpos => hall ω hpos hEq) (P0.nonneg ω)
        · rfl
      linarith
    choose ωs hωs_pos hωs_eq using hex_ω
    refine ⟨fun s => sch.Y A hA k (Finset.mem_univ k) (ωs s), fun ω hω => ?_⟩
    set s := sch.Sigma A ω
    set y1 := sch.Y A hA k (Finset.mem_univ k) ω
    set y2 := sch.Y A hA k (Finset.mem_univ k) (ωs s)
    by_contra hne
    have h0 := hP0_Y_det k
    let PYS := P0.map (fun ω => (sch.Y A hA k (Finset.mem_univ k) ω, sch.Sigma A ω))
    have hp1 : 0 < PYS.pmf (y1, s) := by
      dsimp only [PYS, ProbDist.map]
      have hle := Finset.single_le_sum
        (f := fun ω' : sch.Omega => if (sch.Y A hA k (Finset.mem_univ k) ω', sch.Sigma A ω') = (y1, s) then P0.pmf ω' else 0)
        (fun ω' _ => by split_ifs; exact P0.nonneg ω'; exact le_rfl) (Finset.mem_univ ω)
      have h1 : (if (sch.Y A hA k (Finset.mem_univ k) ω, sch.Sigma A ω) = (y1, s) then P0.pmf ω else 0) = P0.pmf ω := by
        simp [y1, s]
      have h2 : P0.pmf ω ≤ ∑ ω' : sch.Omega, if (sch.Y A hA k (Finset.mem_univ k) ω', sch.Sigma A ω') = (y1, s) then P0.pmf ω' else 0 := by
        linarith
      convert lt_of_lt_of_le hω h2
    have hp2 : 0 < PYS.pmf (y2, s) := by
      dsimp only [PYS, ProbDist.map]
      have hle := Finset.single_le_sum
        (f := fun ω' : sch.Omega => if (sch.Y A hA k (Finset.mem_univ k) ω', sch.Sigma A ω') = (y2, s) then P0.pmf ω' else 0)
        (fun ω' _ => by split_ifs; exact P0.nonneg ω'; exact le_rfl) (Finset.mem_univ (ωs s))
      have h1 : (if (sch.Y A hA k (Finset.mem_univ k) (ωs s), sch.Sigma A (ωs s)) = (y2, s) then P0.pmf (ωs s) else 0) = P0.pmf (ωs s) := by
        simp [y2, hωs_eq s]
      have h2 : P0.pmf (ωs s) ≤ ∑ ω' : sch.Omega, if (sch.Y A hA k (Finset.mem_univ k) ω', sch.Sigma A ω') = (y2, s) then P0.pmf ω' else 0 := by
        linarith
      convert lt_of_lt_of_le (hωs_pos s) h2
    have hps_sum : ∀ s', ∑ y : sch.YType A hA k, PYS.pmf (y, s') =
        (P0.map (sch.Sigma A)).pmf s' := by
      intro s'; dsimp only [PYS, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hEq : sch.Sigma A ω = s'
      · rw [if_pos hEq, Finset.sum_eq_single (sch.Y A hA k (Finset.mem_univ k) ω)]
        · simp [hEq]
        · intro y _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hEq]; refine Finset.sum_eq_zero fun y _ => ?_; simp [hEq]
    have hlt_s : PYS.pmf (y1, s) < (P0.map (sch.Sigma A)).pmf s := by
      rw [← hps_sum s]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y1, y2} : Finset _))
        (fun y _ _ => PYS.nonneg (y, s))
      rw [Finset.sum_pair hne] at hle; linarith
    have hneg_nn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ negPLogP u := by
      intro u hu hu1; unfold negPLogP log2
      by_cases h0 : u ≤ 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        have hpos : 0 < u := lt_of_not_ge h0
        have hlog : Real.log u ≤ 0 := Real.log_nonpos (le_of_lt hpos) hu1
        have hdiv : Real.log u / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog (le_of_lt hlog2_pos)
        nlinarith
    have hpos_H2 : 0 < H2Cond P0 (sch.Y A hA k (Finset.mem_univ k)) (sch.Sigma A) := by
      unfold H2Cond H2 shannonEntropy
      rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
      have hmul_neg : ∀ u v : ℝ, 0 < u → 0 ≤ v → negPLogP v = u * negPLogP (v / u) + (v / u) * negPLogP u := by
        intro u v hu hv
        by_cases hv0 : v = 0
        · subst hv0; simp [negPLogP]
        · have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
          unfold negPLogP log2
          rw [if_neg (not_le.mpr hv'), if_neg (not_le.mpr (div_pos hv' hu)), if_neg (not_le.mpr hu),
              Real.log_div hv0 (ne_of_gt hu)]; field_simp [ne_of_gt hu]; ring
      have hge0 : ∀ s' : Fin sch.L → sch.F,
          0 ≤ (∑ y : sch.YType A hA k, negPLogP (PYS.pmf (y, s'))) -
            negPLogP ((P0.map (sch.Sigma A)).pmf s') := by
        intro s'
        set ps' := (P0.map (sch.Sigma A)).pmf s'
        have hps'_pos : 0 < ps' := by dsimp only [ps']; rw [hP0_Sig_unif s']; positivity
        rw [Finset.sum_congr rfl (fun y _ => hmul_neg ps' (PYS.pmf (y, s')) hps'_pos (PYS.nonneg (y, s'))),
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
            hps_sum s', div_self (ne_of_gt hps'_pos), one_mul, add_sub_cancel_right]
        refine mul_nonneg (le_of_lt hps'_pos) (Finset.sum_nonneg fun y _ => ?_)
        have hle1 : PYS.pmf (y, s') / ps' ≤ 1 := by
          rw [div_le_one hps'_pos]; dsimp only [ps']; rw [← hps_sum s']
          exact Finset.single_le_sum (f := fun y' => PYS.pmf (y', s')) (fun y' _ => PYS.nonneg (y', s')) (Finset.mem_univ y)
        exact hneg_nn _ (div_nonneg (PYS.nonneg (y, s')) (le_of_lt hps'_pos)) hle1
      have hgt_s : 0 < (∑ y : sch.YType A hA k, negPLogP (PYS.pmf (y, s))) -
          negPLogP ((P0.map (sch.Sigma A)).pmf s) := by
        set ps := (P0.map (sch.Sigma A)).pmf s
        have hps_pos : 0 < ps := lt_trans hp1 hlt_s
        rw [Finset.sum_congr rfl (fun y _ => hmul_neg ps (PYS.pmf (y, s)) hps_pos (PYS.nonneg (y, s))),
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
            hps_sum s, div_self (ne_of_gt hps_pos), one_mul, add_sub_cancel_right]
        apply mul_pos hps_pos
        refine Finset.sum_pos' (fun y _ => hneg_nn _ (div_nonneg (PYS.nonneg (y, s)) (le_of_lt hps_pos))
          ((div_le_one hps_pos).mpr (by dsimp only [ps]; rw [← hps_sum s]; exact Finset.single_le_sum (f := fun y' => PYS.pmf (y', s)) (fun y' _ => PYS.nonneg (y', s)) (Finset.mem_univ y)))) ?_
        refine ⟨y1, Finset.mem_univ _, ?_⟩
        unfold negPLogP log2
        have hpos1 : 0 < PYS.pmf (y1, s) / ps := div_pos hp1 hps_pos
        have hlt1 : PYS.pmf (y1, s) / ps < 1 := (div_lt_one hps_pos).mpr hlt_s
        rw [if_neg (not_le.mpr hpos1)]
        have hlog_neg : Real.log (PYS.pmf (y1, s) / ps) < 0 :=
          Real.log_neg hpos1 hlt1
        have : Real.log (PYS.pmf (y1, s) / ps) / Real.log 2 < 0 :=
          div_neg_of_neg_of_pos hlog_neg hlog2_pos
        nlinarith
      exact Finset.sum_pos' (fun s' _ => hge0 s') ⟨s, Finset.mem_univ _, hgt_s⟩
    linarith
  choose fk hfk using hdet_fn
  -- 7) Translate `P0` probabilities into uniform counting on `SigSpace = Fin sch.L → sch.F`:
  let SigSpace := Fin sch.L → sch.F
  have hSig_card : Fintype.card SigSpace = sch.q ^ sch.L := by simp [SigSpace, SecAggScheme.q]
  have hpush_fk : ∀ (k : Fin K) (y : sch.YType A hA k),
      (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y =
      ((Finset.univ.filter fun s : SigSpace => fk k s = y).card : ℝ) / ((sch.q ^ sch.L : ℕ) : ℝ) := by
    intro k y
    have h1 : (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y =
        ∑ s ∈ Finset.univ.filter (fun s : SigSpace => fk k s = y), (P0.map (sch.Sigma A)).pmf s := by
      dsimp only [ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hpos : 0 < P0.pmf ω
      · have heq := hfk k ω hpos
        by_cases hEq : fk k (sch.Sigma A ω) = y
        · rw [if_pos (heq.trans hEq), Finset.sum_eq_single (sch.Sigma A ω)]
          · simp
          · intro s _ hne; simp [Ne.symm hne]
          · intro h; exact absurd ((Finset.mem_filter (p := fun s : SigSpace => fk k s = y)).mpr ⟨Finset.mem_univ _, hEq⟩) h
        · rw [if_neg (fun h => hEq (heq.symm.trans h))]
          exact (Finset.sum_eq_zero fun s hs => by
            have hne : sch.Sigma A ω ≠ s := fun h => hEq (h ▸ (Finset.mem_filter.mp hs).2)
            simp [hne]).symm
      · have h0 : P0.pmf ω = 0 := le_antisymm (not_lt.mp hpos) (P0.nonneg ω)
        simp [h0]
    rw [h1]; simp_rw [hP0_Sig_unif, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hpush_pair : ∀ (i j : Fin K) (yi : sch.YType A hA i) (yj : sch.YType A hA j),
      (P0.map (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))).pmf (yi, yj) =
      ((Finset.univ.filter fun s : SigSpace => fk i s = yi ∧ fk j s = yj).card : ℝ) / ((sch.q ^ sch.L : ℕ) : ℝ) := by
    intro i j yi yj
    have h1 : (P0.map (fun ω => (sch.Y A hA i (Finset.mem_univ i) ω, sch.Y A hA j (Finset.mem_univ j) ω))).pmf (yi, yj) =
        ∑ s ∈ Finset.univ.filter (fun s : SigSpace => fk i s = yi ∧ fk j s = yj), (P0.map (sch.Sigma A)).pmf s := by
      dsimp only [ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hpos : 0 < P0.pmf ω
      · have heqi := hfk i ω hpos; have heqj := hfk j ω hpos
        by_cases hEq : fk i (sch.Sigma A ω) = yi ∧ fk j (sch.Sigma A ω) = yj
        · rw [if_pos (Prod.ext (heqi.trans hEq.1) (heqj.trans hEq.2)), Finset.sum_eq_single (sch.Sigma A ω)]
          · simp
          · intro s _ hne; simp [Ne.symm hne]
          · intro h; exact absurd ((Finset.mem_filter (p := fun s : SigSpace => fk i s = yi ∧ fk j s = yj)).mpr ⟨Finset.mem_univ _, hEq⟩) h
        · rw [if_neg (fun h => hEq ⟨heqi.symm.trans (Prod.ext_iff.mp h).1, heqj.symm.trans (Prod.ext_iff.mp h).2⟩)]
          exact (Finset.sum_eq_zero fun s hs => by
            have hne : sch.Sigma A ω ≠ s := fun h => hEq (h ▸ (Finset.mem_filter.mp hs).2)
            simp [hne]).symm
      · have h0 : P0.pmf ω = 0 := le_antisymm (not_lt.mp hpos) (P0.nonneg ω)
        simp [h0]
    rw [h1]; simp_rw [hP0_Sig_unif, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  -- 8) For each `k : Fin K`, `|(Finset.univ.image (fk k))| ≥ sch.q ^ h`:
  have himg_ge : ∀ k : Fin K, sch.q ^ h ≤ (Finset.univ.image (fk k)).card := by
    intro k
    let img := Finset.univ.image (fk k)
    have hsub_supp : ∀ y, y ∉ img → (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y = 0 := by
      intro y hy; rw [hpush_fk k y]
      have h0 : (Finset.univ.filter fun s : SigSpace => fk k s = y).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ hEq; exact hy (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hEq⟩)
      rw [h0]; simp
    -- Restrict `P0.map Y_k` to `↥img` and apply `shannonEntropy_le_log2_card`!
    let Pimg : ProbDist ↥img :=
      { pmf := fun y => (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1
        nonneg := fun y => (P0.map _).nonneg y.1
        sum_one := by
          rw [Finset.sum_coe_sort img (fun y => (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y),
              ← (P0.map (sch.Y A hA k (Finset.mem_univ k))).sum_one]
          exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hsub_supp y hy }
    have hEnt_eq : shannonEntropy Pimg = H2 P0 (sch.Y A hA k (Finset.mem_univ k)) := by
      unfold shannonEntropy H2
      rw [Finset.sum_coe_sort img (fun y => negPLogP ((P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y))]
      exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by rw [hsub_supp y hy]; simp [negPLogP]
    haveI : Nonempty ↥img := ⟨⟨fk k (fun _ => 0), Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩⟩⟩
    have hle := shannonEntropy_le_log2_card Pimg
    rw [hEnt_eq, hP0_Yk k, Fintype.card_coe] at hle
    have hq_h_pos : (0 : ℝ) < ((sch.q ^ h : ℕ) : ℝ) := by
      exact_mod_cast (pow_pos (show 0 < sch.q by have := sch.two_le_q; omega) h)
    have hlog_le : Real.log ((sch.q ^ h : ℕ) : ℝ) ≤ Real.log (img.card : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      unfold log2 at hle
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlog2_pos] at hle
      exact hle
    have himg_pos : 0 < img.card := Finset.card_pos.mpr (Finset.image_nonempty.mpr ⟨fun _ => 0, Finset.mem_univ _⟩)
    exact_mod_cast (Real.log_le_log_iff hq_h_pos (Nat.cast_pos.mpr himg_pos)).mp hlog_le
  -- 9) Elementary linear independence in `SigSpace → ℝ` gives `1 + K * (q^h - 1) ≤ q^(2*h)`!
  let img (k : Fin K) : Finset (sch.YType A hA k) := Finset.univ.image (fk k)
  let y0 (k : Fin K) : sch.YType A hA k := fk k (fun _ => 0)
  have hy0_mem : ∀ k, y0 k ∈ img k := fun k => Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩
  let Idx := Option ((k : Fin K) × ↥((img k).erase (y0 k)))
  let vec : Idx → (SigSpace → ℝ)
    | none => fun _ => 1
    | some ⟨k, y⟩ => fun s =>
        (if fk k s = y.1 then (1 : ℝ) else 0) -
        (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_zero : ∀ (k : Fin K) (y : ↥((img k).erase (y0 k))), ∑ s : SigSpace, vec (some ⟨k, y⟩) s = 0 := by
      intro k y; dsimp only [vec]
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hSig_card, hpush_fk k y.1]
      have hne : ((sch.q ^ sch.L : ℕ) : ℝ) ≠ 0 := ne_of_gt hqL_pos
      field_simp [hne]; ring
    have hc_none : c none = 0 := by
      have h0 : ∑ s : SigSpace, (∑ idx : Idx, c idx • vec idx) s = 0 := by rw [hc]; simp
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_comm] at h0; simp_rw [← Finset.mul_sum] at h0; rw [Fintype.sum_option] at h0
      have hrest : ∑ p : (k : Fin K) × ↥((img k).erase (y0 k)), c (some p) * ∑ s : SigSpace, vec (some p) s = 0 :=
        Finset.sum_eq_zero fun p _ => by rw [hsum_zero p.1 p.2, mul_zero]
      rw [hrest, add_zero] at h0
      have h1 : ∑ _s : SigSpace, vec none _s = ((sch.q ^ sch.L : ℕ) : ℝ) := by simp [vec, hSig_card]
      rw [h1] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hqL_pos)
    have hsum_cross : ∀ (k k' : Fin K), k ≠ k' → ∀ (y' : sch.YType A hA k) (y : ↥((img k').erase (y0 k'))),
        ∑ s ∈ Finset.univ.filter (fun s : SigSpace => fk k s = y'), vec (some ⟨k', y⟩) s = 0 := by
      intro k k' hne y' y; dsimp only [vec]
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun s : SigSpace => fk k s = y').filter (fun s => fk k' s = y.1) =
          Finset.univ.filter (fun s : SigSpace => fk k s = y' ∧ fk k' s = y.1) := by ext s; simp
      rw [hfilt]
      have hind := hindep_prod k k' hne y' y.1
      rw [hpush_pair k k' y' y.1, hpush_fk k y', hpush_fk k' y.1] at hind
      have hqL_ne : ((sch.q ^ sch.L : ℕ) : ℝ) ≠ 0 := ne_of_gt hqL_pos
      have hcard_eq : ((Finset.univ.filter fun s : SigSpace => fk k s = y' ∧ fk k' s = y.1).card : ℝ) =
          ((Finset.univ.filter fun s : SigSpace => fk k s = y').card : ℝ) *
          ((Finset.univ.filter fun s : SigSpace => fk k' s = y.1).card : ℝ) / ((sch.q ^ sch.L : ℕ) : ℝ) := by
        field_simp [hqL_ne] at hind ⊢; linarith
      rw [hcard_eq, hpush_fk k' y.1]; ring
    have hc_some : ∀ (k : Fin K) (y : ↥((img k).erase (y0 k))), c (some ⟨k, y⟩) = 0 := by
      intro k
      have hfiber_k : ∀ y' ∈ img k,
          (∑ y : ↥((img k).erase (y0 k)), c (some ⟨k, y⟩) *
            ((if y.1 = y' then (1 : ℝ) else 0) - (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1)) = 0 := by
        intro y' hy'
        have h0 : ∑ s ∈ Finset.univ.filter (fun s : SigSpace => fk k s = y'), (∑ idx : Idx, c idx • vec idx) s = 0 := by
          rw [hc]; simp
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
        rw [Finset.sum_comm] at h0; simp_rw [← Finset.mul_sum] at h0
        rw [Fintype.sum_option, hc_none, zero_mul, zero_add, Fintype.sum_sigma] at h0
        rw [Finset.sum_eq_single k] at h0
        · have hterm : ∀ y : ↥((img k).erase (y0 k)),
              ∑ s ∈ Finset.univ.filter (fun s : SigSpace => fk k s = y'), vec (some ⟨k, y⟩) s =
              ((Finset.univ.filter fun s : SigSpace => fk k s = y').card : ℝ) *
                ((if y.1 = y' then (1 : ℝ) else 0) - (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1) := by
            intro y; dsimp only [vec]
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            by_cases heq : y.1 = y'
            · rw [if_pos heq]
              have h1 : ∑ s ∈ Finset.univ.filter (fun s : SigSpace => fk k s = y'), (if fk k s = y.1 then (1 : ℝ) else 0) =
                  ((Finset.univ.filter fun s : SigSpace => fk k s = y').card : ℝ) := by
                rw [Finset.sum_congr rfl fun s hs => by rw [if_pos ((Finset.mem_filter.mp hs).2.trans heq.symm)],
                    Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [h1]; ring
            · rw [if_neg heq]
              have h1 : ∑ s ∈ Finset.univ.filter (fun s : SigSpace => fk k s = y'), (if fk k s = y.1 then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun s hs => by rw [if_neg (fun h => heq (h.symm.trans (Finset.mem_filter.mp hs).2))]
              rw [h1]; ring
          simp_rw [hterm] at h0
          have hfac : ∑ y : ↥((img k).erase (y0 k)), c (some ⟨k, y⟩) *
              (((Finset.univ.filter fun s : SigSpace => fk k s = y').card : ℝ) *
                ((if y.1 = y' then (1 : ℝ) else 0) - (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1)) =
              ((Finset.univ.filter fun s : SigSpace => fk k s = y').card : ℝ) *
              ∑ y : ↥((img k).erase (y0 k)), c (some ⟨k, y⟩) *
                ((if y.1 = y' then (1 : ℝ) else 0) - (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hfac] at h0
          have hcard_pos : 0 < ((Finset.univ.filter fun s : SigSpace => fk k s = y').card : ℝ) := by
            obtain ⟨s0, _, hs0⟩ := Finset.mem_image.mp hy'
            exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩)
          exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hcard_pos)
        · intro k' _ hne; exact Finset.sum_eq_zero fun y _ => by rw [hsum_cross k k' hne.symm y' y, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ k) h'
      have havg0 : ∑ y : ↥((img k).erase (y0 k)), c (some ⟨k, y⟩) *
          (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1 = 0 := by
        have h := hfiber_k (y0 k) (hy0_mem k)
        have hsimp : ∀ y : ↥((img k).erase (y0 k)),
            c (some ⟨k, y⟩) * ((if y.1 = y0 k then (1 : ℝ) else 0) - (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1) =
            -(c (some ⟨k, y⟩) * (P0.map (sch.Y A hA k (Finset.mem_univ k))).pmf y.1) := by
          intro y; rw [if_neg (Finset.mem_erase.mp y.2).1]; ring
        simp_rw [hsimp, Finset.sum_neg_distrib, neg_eq_zero] at h; exact h
      intro y
      have h := hfiber_k y.1 (Finset.mem_erase.mp y.2).2
      simp_rw [mul_sub, Finset.sum_sub_distrib, havg0, sub_zero] at h
      rw [Finset.sum_eq_single y] at h
      · simpa using h
      · intro y2 _ hne; have : y2.1 ≠ y.1 := fun h => hne (Subtype.ext h); simp [this]
      · intro h'; exact absurd (Finset.mem_univ y) h'
    intro idx; cases idx with
    | none => exact hc_none
    | some p => exact hc_some p.1 p.2
  have hcard_le : Fintype.card Idx ≤ Fintype.card SigSpace := by
    have h1 := hli.fintype_card_le_finrank
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
         Module.finrank_self, mul_one] at h1
  have hIdx_ge : 1 + K * (sch.q ^ h - 1) ≤ Fintype.card Idx := by
    dsimp only [Idx]; rw [Fintype.card_option, Fintype.card_sigma]
    have hsum_ge : K * (sch.q ^ h - 1) ≤ ∑ k : Fin K, Fintype.card ↥((img k).erase (y0 k)) := by
      calc K * (sch.q ^ h - 1) = ∑ _k : Fin K, (sch.q ^ h - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun k _ => by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (hy0_mem k)]
            exact Nat.sub_le_sub_right (himg_ge k) 1
    omega
  rw [hSig_card, hL_eq] at hcard_le
  have hq2 := sch.two_le_q
  have hh_pos : 1 ≤ h := by have := sch.hL; omega
  have hqh_ge2 : 2 ≤ sch.q ^ h := le_trans hq2 (Nat.le_self_pow (by omega) sch.q)
  have hK_le : K - 1 ≤ sch.q ^ h := by
    have hpow2 : sch.q ^ (2 * h) = sch.q ^ h * sch.q ^ h := by rw [two_mul, pow_add]
    have h1 : 1 + K * (sch.q ^ h - 1) ≤ sch.q ^ h * sch.q ^ h := by rw [← hpow2]; omega
    have h2 : (K - 1) * (sch.q ^ h - 1) ≤ sch.q ^ h * (sch.q ^ h - 1) := by
      zify [show 1 ≤ K by omega, show 1 ≤ sch.q ^ h by omega] at h1 ⊢; nlinarith
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hclog_le : Nat.clog sch.q (K - 1) ≤ h := (Nat.clog_le_iff_le_pow (by omega)).mpr hK_le
  omega

/-! ### 4. Theorem 1: Exact 3D Joint Capacity Region for Symmetric Groupwise Keys -/

/-- **Theorem 1 (`thm:sym-joint`)**: Exact 3D `JointCommonCapacityRegion`, exact 2D
    `CommCapacityRegion`, and exact minimum total source key rate for `K_K^{(S)}`. -/
theorem thm_sym_joint {K U T S : ℕ} (hK : 3 ≤ K) (hU2 : 2 ≤ U) (hTU : T < U) (hUK : U < K)
    (hS2 : 2 ≤ S) (hSKT : S ≤ K - T) :
    let H := Hypergraph.completeUniform K S (by omega)
    let a : ℝ := (Nat.choose (K - T - 1) (S - 1) : ℝ)
    let b : ℝ := (Nat.choose (K - U - 1) (S - 1) : ℝ)
    JointCommonCapacityRegion H U T =
      {p : ℝ × ℝ × ℝ | a / (a - b) ≤ p.1 ∧ (1 : ℝ) / ((U - T : ℕ) : ℝ) ≤ p.2.1 ∧ (S : ℝ) / (a - b) ≤ p.2.2} ∧
    CommCapacityRegion H U T =
      {p : ℝ × ℝ | a / (a - b) ≤ p.1 ∧ (1 : ℝ) / ((U - T : ℕ) : ℝ) ≤ p.2} ∧
    (∀ (sch : SecAggScheme H U T), sch.IsValid →
      (Nat.choose K S : ℝ) * ((S : ℝ) / (a - b)) ≤ sch.totalKeyRate) ∧
    (∃ sch : SecAggScheme H U T,
      sch.AchievesCommonRates (a / (a - b)) ((1 : ℝ) / ((U - T : ℕ) : ℝ)) ((S : ℝ) / (a - b)) ∧
      sch.totalKeyRate = (Nat.choose K S : ℝ) * ((S : ℝ) / (a - b))) := by
  classical
  intro H a b
  have hab_pos : 0 < a - b := by
    have hlt : bVal (K - T) (U - T) S < aVal (K - T) S :=
      bVal_lt_aVal (by omega) (by omega) (by omega) hS2 hSKT
    have hltR : (bVal (K - T) (U - T) S : ℝ) < (aVal (K - T) S : ℝ) := by exact_mod_cast hlt
    have hb_eq : bVal (K - T) (U - T) S = Nat.choose (K - U - 1) (S - 1) := by dsimp only [bVal]; congr 1; omega
    rw [hb_eq] at hltR; dsimp only [aVal, a, b] at hltR ⊢; linarith
  have hcorner : ∃ sch : SecAggScheme H U T,
      sch.AchievesCommonRates (a / (a - b)) ((1 : ℝ) / ((U - T : ℕ) : ℝ)) ((S : ℝ) / (a - b)) ∧
      sch.totalKeyRate = (Nat.choose K S : ℝ) * ((S : ℝ) / (a - b)) := by
    by_cases hS_low : S ≤ K - U
    · obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max K (min (U - T - 1) (S - 1)) + 1)
      haveI : Fact p.Prime := ⟨hp_prime⟩
      have hq : K < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
      have hchar : min (U - T - 1) (S - 1) < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
      obtain ⟨sch, _, _, hach⟩ := thm_koszul_scheme_part1 (F := ZMod p) hTU hUK hS2 hS_low hq hchar
      have hle_nat : Nat.choose (K - U - 1) (S - 1) ≤ Nat.choose (K - T - 1) (S - 1) :=
        Nat.choose_le_choose _ (by omega)
      have hsub_cast : (((Nat.choose (K - T - 1) (S - 1) - Nat.choose (K - U - 1) (S - 1) : ℕ) : ℝ)) = a - b := by
        rw [Nat.cast_sub hle_nat]
      rw [hsub_cast] at hach
      refine ⟨sch, hach, ?_⟩
      have hle_tot : sch.totalKeyRate ≤ (Nat.choose K S : ℝ) * ((S : ℝ) / (a - b)) := by
        unfold SecAggScheme.totalKeyRate; rw [Finset.sum_div]
        refine (Finset.sum_le_sum fun e _ => hach.2.2.2 e).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        simp [H, Hypergraph.completeUniform]
      have hge_tot := (thm_shearer_symmetric_converses hS2 hTU hUK hSKT sch hach).2.2.2
      have hb_eq : bVal (K - T) (U - T) S = Nat.choose (K - U - 1) (S - 1) := by dsimp only [bVal]; congr 1; omega
      rw [hb_eq] at hge_tot
      exact le_antisymm hle_tot hge_tot
    · have hS_hi : K - U + 1 ≤ S := by omega
      have hb0 : b = 0 := by dsimp only [b]; exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      obtain ⟨F, _, _, _, ls, _, _, _, _, hach, htot⟩ :=
        thm_koszul_scheme_part2_achievability hTU hUK hS_hi hSKT
      have ha_div : a / (a - b) = 1 := by rw [hb0, sub_zero, div_self (by linarith)]
      rw [ha_div, hb0, sub_zero]
      exact ⟨ls.toSecAggScheme, hach, htot⟩
  have htot_lower : ∀ (sch : SecAggScheme H U T), sch.IsValid →
      (Nat.choose K S : ℝ) * ((S : ℝ) / (a - b)) ≤ sch.totalKeyRate := by
    intro sch hval
    let r2A (B : Finset (Fin K)) : ℝ :=
      if hB : U ≤ B.card then ∑ j : ↥B, Hq sch.q sch.dist (sch.Y B hB j.1 j.2) / (sch.L : ℝ) else 0
    have hach_triv : sch.AchievesCommonRates
        (∑ k : Fin K, Hq sch.q sch.dist (sch.X k) / (sch.L : ℝ))
        (∑ B : Finset (Fin K), r2A B)
        sch.totalKeyRate := by
      refine ⟨hval, ?_, ?_, ?_⟩
      · intro k
        exact Finset.single_le_sum (fun j _ => div_nonneg (Hq_nonneg _ sch.two_le_q _ _) (Nat.cast_nonneg _)) (Finset.mem_univ k)
      · intro A hA k hk
        have h1 : Hq sch.q sch.dist (sch.Y A hA k hk) / (sch.L : ℝ) ≤ r2A A := by
          dsimp only [r2A]; rw [dif_pos hA]
          exact Finset.single_le_sum (f := fun j : ↥A => Hq sch.q sch.dist (sch.Y A hA j.1 j.2) / (sch.L : ℝ))
            (fun j _ => div_nonneg (Hq_nonneg _ sch.two_le_q _ _) (Nat.cast_nonneg _)) (Finset.mem_univ ⟨k, hk⟩)
        have h2 : r2A A ≤ ∑ B : Finset (Fin K), r2A B :=
          Finset.single_le_sum (fun B _ => by
            dsimp only [r2A]; split_ifs
            · exact Finset.sum_nonneg fun j _ => div_nonneg (Hq_nonneg _ sch.two_le_q _ _) (Nat.cast_nonneg _)
            · exact le_rfl) (Finset.mem_univ A)
        exact le_trans h1 h2
      · intro e
        unfold SecAggScheme.totalKeyRate; rw [Finset.sum_div]
        exact Finset.single_le_sum (fun e' _ => div_nonneg (Hq_nonneg _ sch.two_le_q _ _) (Nat.cast_nonneg _)) (Finset.mem_univ e)
    have hge := (thm_shearer_symmetric_converses hS2 hTU hUK hSKT sch hach_triv).2.2.2
    have hb_eq : bVal (K - T) (U - T) S = Nat.choose (K - U - 1) (S - 1) := by dsimp only [bVal]; congr 1; omega
    rwa [hb_eq] at hge
  have h3D : JointCommonCapacityRegion H U T =
      {p : ℝ × ℝ × ℝ | a / (a - b) ≤ p.1 ∧ (1 : ℝ) / ((U - T : ℕ) : ℝ) ≤ p.2.1 ∧ (S : ℝ) / (a - b) ≤ p.2.2} := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ ?_
      · rintro ⟨R1, R2, RZ⟩ ⟨sch, hach⟩
        have hS := thm_shearer_symmetric_converses hS2 hTU hUK hSKT sch hach
        have hR2 := (sch.lem_prelim_universal_bounds hach (by omega) hTU hUK).2.1
        have hb_eq : bVal (K - T) (U - T) S = Nat.choose (K - U - 1) (S - 1) := by dsimp only [bVal]; congr 1; omega
        rw [hb_eq] at hS
        exact ⟨hS.1, hR2, hS.2.2.1⟩
      · exact (isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
           (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
    · rintro ⟨R1, R2, RZ⟩ ⟨h1, h2, hZ⟩
      obtain ⟨sch0, hach0, _⟩ := hcorner
      exact subset_closure (achievableCommon_mono ⟨sch0, hach0⟩ h1 h2 hZ)
  have h2D : CommCapacityRegion H U T =
      {p : ℝ × ℝ | a / (a - b) ≤ p.1 ∧ (1 : ℝ) / ((U - T : ℕ) : ℝ) ≤ p.2} := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ ?_
      · rintro ⟨R1, R2⟩ ⟨sch, Re, hach⟩
        have hachC : sch.AchievesCommonRates R1 R2 sch.totalKeyRate := by
          refine ⟨hach.1, hach.2.1, hach.2.2.1, fun e => ?_⟩
          unfold SecAggScheme.totalKeyRate; rw [Finset.sum_div]
          exact Finset.single_le_sum (fun e' _ => div_nonneg (Hq_nonneg _ sch.two_le_q _ _) (Nat.cast_nonneg _)) (Finset.mem_univ e)
        have hR1 := (thm_shearer_symmetric_converses hS2 hTU hUK hSKT sch hachC).1
        have hR2 := (sch.lem_prelim_universal_bounds hach (by omega) hTU hUK).2.1
        have hb_eq : bVal (K - T) (U - T) S = Nat.choose (K - U - 1) (S - 1) := by dsimp only [bVal]; congr 1; omega
        rw [hb_eq] at hR1
        exact ⟨hR1, hR2⟩
      · exact (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)
    · rintro ⟨R1, R2⟩ ⟨h1, h2⟩
      obtain ⟨sch0, hach0, _⟩ := hcorner
      have hmem : (a / (a - b), (1 : ℝ) / ((U - T : ℕ) : ℝ)) ∈ AchievableComm H U T :=
        ⟨sch0, fun _ => (S : ℝ) / (a - b), hach0⟩
      exact subset_closure (achievableComm_mono hmem h1 h2)
  exact ⟨h3D, h2D, htot_lower, hcorner⟩

/-! ### 5. Proposition 1: Exact Full Budgeted Regions at `U = K - 1, T ∈ {K - 3, K - 2}` -/

/-- **Proposition 1 (`prop:exact-budgeted`)**: For any graph `G = ([K], E)` at `U = K - 1`:
    - When `K ≥ 3, T = K - 2`: `G` is feasible iff `G = K_K`, and
      `JointCapacityRegion K_K (K - 1) (K - 2) = {R1 ≥ 1, R2 ≥ 1, ∀ e, Re e ≥ 2}`.
    - When `K ≥ 4, T = K - 3`: `G` is feasible iff `G = K_K`, and
      `JointCapacityRegion K_K (K - 1) (K - 3) = {R1 ≥ 1, R2 ≥ 1/2, ∀ e, Re e ≥ 1}`. -/
theorem prop_exact_budgeted :
    (∀ (K : ℕ) (hK : 3 ≤ K) (G : Hypergraph K) (hgraph : ∀ e ∈ G.edges, e.card = 2),
      ((∃ sch : SecAggScheme G (K - 1) (K - 2), sch.IsValid) ↔
        G.edges = (Hypergraph.completeUniform K 2 (by omega)).edges) ∧
      JointCapacityRegion (Hypergraph.completeUniform K 2 (by omega)) (K - 1) (K - 2) =
        {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ ∀ e, 2 ≤ p.2.2 e}) ∧
    (∀ (K : ℕ) (hK : 4 ≤ K) (G : Hypergraph K) (hgraph : ∀ e ∈ G.edges, e.card = 2),
      ((∃ sch : SecAggScheme G (K - 1) (K - 3), sch.IsValid) ↔
        G.edges = (Hypergraph.completeUniform K 2 (by omega)).edges) ∧
      JointCapacityRegion (Hypergraph.completeUniform K 2 (by omega)) (K - 1) (K - 3) =
        {p | 1 ≤ p.1 ∧ (1 : ℝ) / 2 ≤ p.2.1 ∧ ∀ e, 1 ≤ p.2.2 e}) := by
  classical
  constructor
  · intro K hK G hgraph
    have hTU : K - 2 < K - 1 := by omega
    have hUK : K - 1 < K := by omega
    constructor
    · constructor
      · rintro ⟨sch, hval⟩
        ext e
        simp only [Hypergraph.completeUniform, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · exact hgraph e
        · intro he2
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
          let C := (Finset.univ : Finset (Fin K)) \ {u, v}
          have hC : C.card ≤ K - 2 := le_of_eq (by
            dsimp only [C]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair huv])
          have hA : K - 1 ≤ (Finset.univ : Finset (Fin K)).card := by simp
          have hconn := thm_feasibility_necessity sch hval C hC Finset.univ hA
          obtain ⟨e', he'G, _, hnp, hnq⟩ := hconn {u} {v} (Finset.singleton_nonempty u)
            (Finset.singleton_nonempty v) (Finset.disjoint_singleton.mpr huv) (by
              ext z; simp [C, Finset.mem_insert, Finset.mem_singleton])
          obtain ⟨x, hx⟩ := Finset.not_disjoint_iff.mp hnp
          obtain ⟨y, hy⟩ := Finset.not_disjoint_iff.mp hnq
          have hu_in : u ∈ e' := (Finset.mem_singleton.mp hx.2) ▸ hx.1
          have hv_in : v ∈ e' := (Finset.mem_singleton.mp hy.2) ▸ hy.1
          have hsub : ({u, v} : Finset (Fin K)) ⊆ e' := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hu_in
            · rw [Finset.mem_singleton.mp hz]; exact hv_in
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hgraph e' he'G, Finset.card_pair huv])) ▸ he'G
      · intro hGeq
        have hKK := (thm_sym_joint hK (by omega : 2 ≤ K - 1) hTU hUK (by omega : 2 ≤ 2) (by omega : 2 ≤ K - (K - 2))).2.2.2
        obtain ⟨sch, hach, _⟩ := hKK
        have hne : (AchievableJoint G (K - 1) (K - 2)).Nonempty := by
          rw [thm_feasibility_iff G hTU hUK]
          intro C hC
          have hKK_conn := (thm_feasibility_iff (Hypergraph.completeUniform K 2 (by omega)) hTU hUK).mp
            ⟨(_, _, fun _ => _), sch, hach⟩ C hC
          rw [G.vertexConnectivityGe_iff_active_connected hTU hUK C hC]
          rw [(Hypergraph.completeUniform K 2 (by omega)).vertexConnectivityGe_iff_active_connected hTU hUK C hC] at hKK_conn
          intro A hA P Q hP hQ hdisj hPQ
          obtain ⟨e, he, hd, hp, hq⟩ := hKK_conn A hA P Q hP hQ hdisj hPQ
          exact ⟨e, hGeq.symm ▸ he, hd, hp, hq⟩
        rcases hne with ⟨_, sch', hach'⟩
        exact ⟨sch', hach'.1⟩
    · let KK := Hypergraph.completeUniform K 2 (by omega)
      apply Set.Subset.antisymm
      · refine closure_minimal ?_ ?_
        · rintro ⟨R1, R2, Re⟩ ⟨sch, hach⟩
          have hbd := sch.lem_prelim_universal_bounds hach (by omega) hTU hUK
          have hR2 : 1 ≤ R2 := by have := hbd.2.1; rw [show K - 1 - (K - 2) = 1 by omega] at this; simpa using this
          refine ⟨hbd.1, hR2, fun e => ?_⟩
          let C := (Finset.univ : Finset (Fin K)) \ e.1
          have hC_eq : C.card = K - 2 := by
            dsimp only [C]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp e.2).2]
          have hsum := hbd.2.2 C (le_of_eq hC_eq)
          have hfilt : (Finset.univ.filter fun e' : ↥KK.edges => Disjoint e'.1 C) = {e} := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
            constructor
            · intro hdisj
              have hsub : e'.1 ⊆ e.1 := fun x hx => by
                by_contra hnot; exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
              exact Finset.eq_of_subset_of_card_le hsub (by rw [(Finset.mem_powersetCard.mp e.2).2, (Finset.mem_powersetCard.mp e'.2).2])
            · intro heq; rw [heq]; exact Finset.disjoint_sdiff
          rw [hfilt, Finset.sum_singleton, hC_eq] at hsum
          have : ((K - (K - 2) : ℕ) : ℝ) = 2 := by exact_mod_cast (show K - (K - 2) = 2 by omega)
          linarith
        · have hset_eq : {p : ℝ × ℝ × (↥KK.edges → ℝ) | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ ∀ e, (2 : ℝ) ≤ p.2.2 e} =
              {p | 1 ≤ p.1} ∩ ({p | 1 ≤ p.2.1} ∩ ⋂ e : ↥KK.edges, {p | (2 : ℝ) ≤ p.2.2 e}) := by
            ext p; simp
          rw [hset_eq]
          exact (isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
             (isClosed_iInter fun e => isClosed_le continuous_const ((continuous_apply e).comp (continuous_snd.comp continuous_snd))))
      · rintro ⟨R1, R2, Re⟩ ⟨h1, h2, hRe⟩
        obtain ⟨F, _, _, _, ls, _, _, _, _, hach, _⟩ :=
          thm_koszul_scheme_part2_achievability (K := K) (U := K - 1) (T := K - 2) (S := 2) hTU hUK (by omega) (by omega)
        have hach' : ls.toSecAggScheme.AchievesRates 1 1 (fun _ => 2) := by
          have h1' : (1 : ℝ) / ((K - 1 - (K - 2) : ℕ) : ℝ) = 1 := by rw [show K - 1 - (K - 2) = 1 by omega]; norm_num
          have h2' : ((2 : ℕ) : ℝ) / ((Nat.choose (K - (K - 2) - 1) (2 - 1) : ℕ) : ℝ) = 2 := by
            rw [show K - (K - 2) - 1 = 1 by omega, show 2 - 1 = 1 by omega, Nat.choose_self]; norm_num
          rw [h1', h2'] at hach; exact hach
        exact subset_closure (achievableJoint_mono ⟨ls.toSecAggScheme, hach'⟩ h1 h2 hRe)
  · intro K hK G hgraph
    have hTU : K - 3 < K - 1 := by omega
    have hUK : K - 1 < K := by omega
    constructor
    · constructor
      · rintro ⟨sch, hval⟩
        ext e
        simp only [Hypergraph.completeUniform, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · exact hgraph e
        · intro he2
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
          have hrem : (Finset.univ \ ({u, v} : Finset (Fin K))).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]; omega
          obtain ⟨w, hw⟩ := hrem
          have hwu : w ≠ u := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
          have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          let C := (Finset.univ : Finset (Fin K)) \ {u, v, w}
          have hC : C.card ≤ K - 3 := by
            have h3 : ({u, v, w} : Finset (Fin K)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hwv.symm]
            dsimp only [C]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h3]
          let A := (Finset.univ : Finset (Fin K)).erase w
          have hA : K - 1 ≤ A.card := by dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
          have hconn := thm_feasibility_necessity sch hval C hC A hA
          obtain ⟨e', he'G, _, hnp, hnq⟩ := hconn {u} {v} (Finset.singleton_nonempty u)
            (Finset.singleton_nonempty v) (Finset.disjoint_singleton.mpr huv) (by
              ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_erase,
                Finset.mem_univ, true_and, and_true, C, A, Finset.mem_insert, not_not]
              constructor
              · rintro (rfl | rfl); exact ⟨hwu.symm, Or.inl rfl⟩; exact ⟨hwv.symm, Or.inr (Or.inl rfl)⟩
              · rintro ⟨hzw, rfl | rfl | rfl⟩; left; rfl; right; rfl; exact absurd rfl hzw)
          obtain ⟨x, hx⟩ := Finset.not_disjoint_iff.mp hnp
          obtain ⟨y, hy⟩ := Finset.not_disjoint_iff.mp hnq
          have hu_in : u ∈ e' := (Finset.mem_singleton.mp hx.2) ▸ hx.1
          have hv_in : v ∈ e' := (Finset.mem_singleton.mp hy.2) ▸ hy.1
          have hsub : ({u, v} : Finset (Fin K)) ⊆ e' := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hu_in
            · rw [Finset.mem_singleton.mp hz]; exact hv_in
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hgraph e' he'G, Finset.card_pair huv])) ▸ he'G
      · intro hGeq
        have hKK := (thm_sym_joint (by omega) (by omega : 2 ≤ K - 1) hTU hUK (by omega : 2 ≤ 2) (by omega : 2 ≤ K - (K - 3))).2.2.2
        obtain ⟨sch, hach, _⟩ := hKK
        have hne : (AchievableJoint G (K - 1) (K - 3)).Nonempty := by
          rw [thm_feasibility_iff G hTU hUK]
          intro C hC
          have hKK_conn := (thm_feasibility_iff (Hypergraph.completeUniform K 2 (by omega)) hTU hUK).mp
            ⟨(_, _, fun _ => _), sch, hach⟩ C hC
          rw [G.vertexConnectivityGe_iff_active_connected hTU hUK C hC]
          rw [(Hypergraph.completeUniform K 2 (by omega)).vertexConnectivityGe_iff_active_connected hTU hUK C hC] at hKK_conn
          intro A hA P Q hP hQ hdisj hPQ
          obtain ⟨e, he, hd, hp, hq⟩ := hKK_conn A hA P Q hP hQ hdisj hPQ
          exact ⟨e, hGeq.symm ▸ he, hd, hp, hq⟩
        rcases hne with ⟨_, sch', hach'⟩
        exact ⟨sch', hach'.1⟩
    · let KK := Hypergraph.completeUniform K 2 (by omega)
      apply Set.Subset.antisymm
      · refine closure_minimal ?_ ?_
        · rintro ⟨R1, R2, Re⟩ ⟨sch, hach⟩
          have hbd := sch.lem_prelim_universal_bounds hach (by omega) hTU hUK
          have hR2 : (1 : ℝ) / 2 ≤ R2 := by have := hbd.2.1; rw [show K - 1 - (K - 3) = 2 by omega] at this; simpa using this
          refine ⟨hbd.1, hR2, fun e => ?_⟩
          obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.2).2
          have hrem : (Finset.univ \ ({u, v} : Finset (Fin K))).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]; omega
          obtain ⟨w, hw⟩ := hrem
          have hwu : w ≠ u := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
          have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          let C := (Finset.univ : Finset (Fin K)) \ {u, v, w}
          have hC : C.card ≤ K - 3 := by
            have h3 : ({u, v, w} : Finset (Fin K)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hwv.symm]
            dsimp only [C]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h3]
          let A := (Finset.univ : Finset (Fin K)).erase w
          have hA : K - 1 ≤ A.card := by dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
          have hcut := bipartition_cut_bound sch hach.1 C hC A hA {u} {v}
            (Finset.singleton_nonempty u) (Finset.singleton_nonempty v)
            (Finset.disjoint_singleton.mpr huv) (by
              ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_erase,
                Finset.mem_univ, true_and, and_true, C, A, Finset.mem_insert, not_not]
              constructor
              · rintro (rfl | rfl); exact ⟨hwu.symm, Or.inl rfl⟩; exact ⟨hwv.symm, Or.inr (Or.inl rfl)⟩
              · rintro ⟨hxw, rfl | rfl | rfl⟩; left; rfl; right; rfl; exact absurd rfl hxw)
          have hfilt : (Finset.univ.filter fun e' : ↥KK.edges =>
              Disjoint e'.1 C ∧ ¬ Disjoint e'.1 {u} ∧ ¬ Disjoint e'.1 {v}) = {e} := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff,
              Finset.not_disjoint_iff]
            constructor
            · rintro ⟨_, ⟨x, hxe, hxu⟩, ⟨y, hye, hyv⟩⟩
              have hu_in : u ∈ e'.1 := hxu ▸ hxe
              have hv_in : v ∈ e'.1 := hyv ▸ hye
              have hsub : ({u, v} : Finset (Fin K)) ⊆ e'.1 := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hu_in
                · rw [Finset.mem_singleton.mp hz]; exact hv_in
              rw [he_eq]
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [(Finset.mem_powersetCard.mp e'.2).2, Finset.card_pair huv])).symm
            · intro heq; rw [heq, he_eq]
              refine ⟨Finset.disjoint_left.mpr fun x hx => ?_,
                ⟨u, Finset.mem_insert_self _ _, rfl⟩,
                ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩⟩
              simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_not]
              rcases Finset.mem_insert.mp hx with rfl | hx
              · left; rfl
              · right; left; exact Finset.mem_singleton.mp hx
          rw [hfilt, Finset.sum_singleton] at hcut
          have hRe_e := hach.2.2.2 e
          rw [div_le_iff₀ (Nat.cast_pos.mpr sch.hL)] at hRe_e
          have hL_posR : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
          nlinarith
        · have hset_eq : {p : ℝ × ℝ × (↥KK.edges → ℝ) | 1 ≤ p.1 ∧ (1 : ℝ) / 2 ≤ p.2.1 ∧ ∀ e, (1 : ℝ) ≤ p.2.2 e} =
              {p | 1 ≤ p.1} ∩ ({p | (1 : ℝ) / 2 ≤ p.2.1} ∩ ⋂ e : ↥KK.edges, {p | (1 : ℝ) ≤ p.2.2 e}) := by
            ext p; simp
          rw [hset_eq]
          exact (isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
             (isClosed_iInter fun e => isClosed_le continuous_const ((continuous_apply e).comp (continuous_snd.comp continuous_snd))))
      · rintro ⟨R1, R2, Re⟩ ⟨h1, h2, hRe⟩
        obtain ⟨F, _, _, _, ls, _, _, _, _, hach, _⟩ :=
          thm_koszul_scheme_part2_achievability (K := K) (U := K - 1) (T := K - 3) (S := 2) hTU hUK (by omega) (by omega)
        have hach' : ls.toSecAggScheme.AchievesRates 1 ((1 : ℝ) / 2) (fun _ => 1) := by
          have h1' : (1 : ℝ) / ((K - 1 - (K - 3) : ℕ) : ℝ) = 1 / 2 := by rw [show K - 1 - (K - 3) = 2 by omega]; norm_num
          have h2' : ((2 : ℕ) : ℝ) / ((Nat.choose (K - (K - 3) - 1) (2 - 1) : ℕ) : ℝ) = 1 := by
            rw [show K - (K - 3) - 1 = 2 by omega, show 2 - 1 = 1 by omega, Nat.choose_one_right]; norm_num
          rw [h1', h2'] at hach; exact hach
        exact subset_closure (achievableJoint_mono ⟨ls.toSecAggScheme, hach'⟩ h1 h2 hRe)

end SymmetricCapacity

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
