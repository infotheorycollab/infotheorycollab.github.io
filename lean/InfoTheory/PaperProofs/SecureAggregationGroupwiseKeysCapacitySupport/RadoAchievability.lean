import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.RadoConverse
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Feasibility
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.ShearerConverse
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulMain
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Log

/-!
# Rado Achievability, High-`S` Symmetric Optimality, Theorem 1, and Proposition 1

Formalizes:
- **Theorem 5, Part 1** (`thm_rado_achievability` and `thm_rado_achievability_closure`):
  Finite-blocklength Rado achievability over a finite extension field `F_{q_0^t}` for every
  rational budget in `radoPolytope H U T a`, and real-budget closure in `JointCapacityRegion`.
- **Theorem 3, Part 2** (`thm_koszul_scheme_part2`):
  High-group regime (`K - U + 1 ≤ S ≤ K - T`) achievability at `L = (M / gcd(M, n * d)) * d`,
  field-independent blocklength lower bound under conventions (a) and (b), and exact
  pre-fixed-field minimum `2 * Nat.clog q (K - 1)` at `(K, 2, 0, K)`.
- **Theorem 1** (`thm_sym_joint`):
  Exact 3D joint capacity region `JointCommonCapacityRegion`, exact 2D communication capacity
  region `CommCapacityRegion`, and exact minimum total source key rate for `K_K^{(S)}`.
- **Proposition 1** (`prop_exact_budgeted`):
  Exact full budgeted regions for graphs at `U = K - 1, T ∈ {K - 3, K - 2}`.
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

open Polynomial MvPolynomial

/-! ## Section 1: Rado's Theorem for Vector Spaces (Subspace-Shrinking Proof) -/

section RadoVectorSpace

open scoped Classical in
/-- **Rado's Theorem for Vector Spaces:**
    In a finite-dimensional vector space `V` over a field `F`, a finite family of subspaces
    `S : I → Submodule F V` admits a spanning transversal `v : I → V` (`∀ i, v i ∈ S i` and
    `Submodule.span F (Set.range v) = ⊤`) if and only if for every subspace `U ≤ V`,
    `#{i : ¬(S i ≤ U)} + finrank U ≥ finrank V`. -/
theorem rado_vector_space_spanning {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Fintype I] [DecidableEq I]
    (S : I → Submodule F V)
    (hRH : ∀ U : Submodule F V,
      Module.finrank F V ≤ (Finset.univ.filter fun i : I => ¬(S i ≤ U)).card + Module.finrank F U) :
    ∃ v : I → V, (∀ i, v i ∈ S i) ∧ Submodule.span F (Set.range v) = ⊤ := by
  classical
  -- Strong induction on `N = ∑ i : I, finrank F (S i)`.
  suffices hmain : ∀ N : ℕ, ∀ S : I → Submodule F V,
      (∑ i : I, Module.finrank F (S i)) = N →
      (∀ U : Submodule F V,
        Module.finrank F V ≤ (Finset.univ.filter fun i : I => ¬(S i ≤ U)).card + Module.finrank F U) →
      ∃ v : I → V, (∀ i, v i ∈ S i) ∧ Submodule.span F (Set.range v) = ⊤ from
    hmain (∑ i : I, Module.finrank F (S i)) S rfl hRH
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S hsum hRH
    by_cases hle1 : ∀ i : I, Module.finrank F (S i) ≤ 1
    · -- Base case: every `S i` has dimension `≤ 1`, so pick a generator `v i ∈ S i`!
      have hv_ex : ∀ i : I, ∃ x : V, x ∈ S i ∧ S i ≤ Submodule.span F {x} := by
        intro i
        by_cases hbot : S i = ⊥
        · exact ⟨0, by rw [hbot]; exact Submodule.zero_mem _, by rw [hbot]; exact bot_le⟩
        · obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
          refine ⟨x, hxS, ?_⟩
          have hsp_le : Submodule.span F {x} ≤ S i := Submodule.span_singleton_le_iff_mem _ _ |>.mpr hxS
          have h1 : Module.finrank F (Submodule.span F {x}) = 1 := finrank_span_singleton hx0
          have hle : Module.finrank F (S i) ≤ 1 := hle1 i
          have hge : 1 ≤ Module.finrank F (S i) := by rw [← h1]; exact Submodule.finrank_mono hsp_le
          have heq : Submodule.span F {x} = S i := Submodule.eq_of_le_of_finrank_eq hsp_le (by omega)
          exact heq.symm.le
      choose v hvS hv_span using hv_ex
      refine ⟨v, hvS, ?_⟩
      let U : Submodule F V := Submodule.span F (Set.range v)
      have hU_ge : ∀ i : I, S i ≤ U := fun i =>
        le_trans (hv_span i) (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩))
      have hfilt : (Finset.univ.filter fun i : I => ¬(S i ≤ U)) = ∅ := by
        ext i; simp [hU_ge i]
      have hU_dim := hRH U
      rw [hfilt, Finset.card_empty, zero_add] at hU_dim
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U) hU_dim)
    · -- Inductive step: some `i₀` has `finrank F (S i₀) ≥ 2`. Split `S i₀ = H₁ ⊔ H₂` with `H₁, H₂ < S i₀`!
      push_neg at hle1
      obtain ⟨i₀, hi₀⟩ := hle1
      let m := Module.finrank F (S i₀)
      have hm2 : 2 ≤ m := hi₀
      let b : Module.Basis (Fin m) F (S i₀) := Module.finBasis F (S i₀)
      let H₁ : Submodule F V :=
        Submodule.map (S i₀).subtype (Submodule.span F (Set.range fun j : Fin m => if j.1 = 0 then (0 : S i₀) else b j))
      let H₂ : Submodule F V :=
        Submodule.map (S i₀).subtype (Submodule.span F (Set.range fun j : Fin m => if j.1 = 1 then (0 : S i₀) else b j))
      have hH₁_le : H₁ ≤ S i₀ := by
        intro x hx; rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      have hH₂_le : H₂ ≤ S i₀ := by
        intro x hx; rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      have hH₁_lt : H₁ < S i₀ := by
        refine lt_of_le_of_ne hH₁_le fun heq => ?_
        have hmem : (b ⟨0, by omega⟩ : V) ∈ H₁ := heq.symm ▸ (b ⟨0, by omega⟩).2
        rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyb⟩
        have hy_eq : y = b ⟨0, by omega⟩ := Subtype.ext hyb
        rw [hy_eq] at hy
        -- Apply `b.repr · ⟨0, _⟩` to `hy`: vanishes on every generator of `H₁`, but equals `1` on `b 0`!
        have hzero : ∀ z ∈ Submodule.span F (Set.range fun j : Fin m => if j.1 = 0 then (0 : S i₀) else b j),
            b.repr z ⟨0, by omega⟩ = 0 := by
          intro z hz
          refine Submodule.span_induction ?_ (by simp) (fun a b' _ _ ha hb => by simp [ha, hb])
            (fun r a _ ha => by simp [ha]) hz
          rintro _ ⟨j, rfl⟩
          dsimp only
          split_ifs with hj
          · simp
          · rw [b.repr_self, Finsupp.single_eq_of_ne (fun h => hj (congrArg Fin.val h.symm))]
        have h1 := hzero _ hy
        rw [b.repr_self, Finsupp.single_eq_same] at h1
        exact one_ne_zero h1
      have hH₂_lt : H₂ < S i₀ := by
        refine lt_of_le_of_ne hH₂_le fun heq => ?_
        have hmem : (b ⟨1, by omega⟩ : V) ∈ H₂ := heq.symm ▸ (b ⟨1, by omega⟩).2
        rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyb⟩
        have hy_eq : y = b ⟨1, by omega⟩ := Subtype.ext hyb
        rw [hy_eq] at hy
        have hzero : ∀ z ∈ Submodule.span F (Set.range fun j : Fin m => if j.1 = 1 then (0 : S i₀) else b j),
            b.repr z ⟨1, by omega⟩ = 0 := by
          intro z hz
          refine Submodule.span_induction ?_ (by simp) (fun a b' _ _ ha hb => by simp [ha, hb])
            (fun r a _ ha => by simp [ha]) hz
          rintro _ ⟨j, rfl⟩
          dsimp only
          split_ifs with hj
          · simp
          · rw [b.repr_self, Finsupp.single_eq_of_ne (fun h => hj (congrArg Fin.val h.symm))]
        have h1 := hzero _ hy
        rw [b.repr_self, Finsupp.single_eq_same] at h1
        exact one_ne_zero h1
      have hsup : H₁ ⊔ H₂ = S i₀ := by
        refine le_antisymm (sup_le hH₁_le hH₂_le) fun x hx => ?_
        have hx_span : (⟨x, hx⟩ : S i₀) ∈ Submodule.span F (Set.range b) := by
          rw [b.span_eq]; exact Submodule.mem_top
        have hmap : ∀ y : S i₀, y ∈ Submodule.span F (Set.range b) → (y : V) ∈ H₁ ⊔ H₂ := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b' _ _ ha hb => Submodule.add_mem _ ha hb)
            (fun r a _ ha => Submodule.smul_mem _ r ha) hy
          rintro _ ⟨j, rfl⟩
          by_cases hj : j.1 = 0
          · apply Submodule.mem_sup_right
            refine Submodule.mem_map.mpr ⟨b j, Submodule.subset_span ⟨j, by simp [hj]⟩, rfl⟩
          · apply Submodule.mem_sup_left
            refine Submodule.mem_map.mpr ⟨b j, Submodule.subset_span ⟨j, by simp [hj]⟩, rfl⟩
        exact hmap ⟨x, hx⟩ hx_span
      let S₁ : I → Submodule F V := Function.update S i₀ H₁
      let S₂ : I → Submodule F V := Function.update S i₀ H₂
      have hsum₁ : (∑ i : I, Module.finrank F (S₁ i)) < N := by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; rw [show S₁ i = H₁ from Function.update_self ..]; exact Submodule.finrank_mono hH₁_le
          · rw [show S₁ i = S i from Function.update_of_ne hi ..]
        · rw [show S₁ i₀ = H₁ from Function.update_self ..]; exact Submodule.finrank_lt_finrank_of_lt hH₁_lt
      have hsum₂ : (∑ i : I, Module.finrank F (S₂ i)) < N := by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; rw [show S₂ i = H₂ from Function.update_self ..]; exact Submodule.finrank_mono hH₂_le
          · rw [show S₂ i = S i from Function.update_of_ne hi ..]
        · rw [show S₂ i₀ = H₂ from Function.update_self ..]; exact Submodule.finrank_lt_finrank_of_lt hH₂_lt
      by_cases hRH₁ : ∀ U : Submodule F V,
          Module.finrank F V ≤ (Finset.univ.filter fun i : I => ¬(S₁ i ≤ U)).card + Module.finrank F U
      · obtain ⟨v, hvS₁, hv_top⟩ := ih _ hsum₁ S₁ rfl hRH₁
        refine ⟨v, fun i => ?_, hv_top⟩
        by_cases hi : i = i₀
        · subst hi; exact hH₁_le (by simpa [S₁] using hvS₁ i)
        · simpa [S₁, hi] using hvS₁ i
      · by_cases hRH₂ : ∀ U : Submodule F V,
            Module.finrank F V ≤ (Finset.univ.filter fun i : I => ¬(S₂ i ≤ U)).card + Module.finrank F U
        · obtain ⟨v, hvS₂, hv_top⟩ := ih _ hsum₂ S₂ rfl hRH₂
          refine ⟨v, fun i => ?_, hv_top⟩
          by_cases hi : i = i₀
          · subst hi; exact hH₂_le (by simpa [S₂] using hvS₂ i)
          · simpa [S₂, hi] using hvS₂ i
        · -- Neither `S₁` nor `S₂` satisfies Rado–Hall: derive a submodularity contradiction!
          push_neg at hRH₁ hRH₂
          obtain ⟨U₁, hU₁⟩ := hRH₁
          obtain ⟨U₂, hU₂⟩ := hRH₂
          have hH₁U₁ : H₁ ≤ U₁ := by
            by_contra hnot
            have heq : (Finset.univ.filter fun i : I => ¬(S₁ i ≤ U₁)) =
                (Finset.univ.filter fun i : I => ¬(S i ≤ U₁)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i = i₀
              · subst hi; simp only [S₁, Function.update_self]
                exact ⟨fun _ h => hnot (le_trans hH₁_le h), fun _ => hnot⟩
              · simp [S₁, hi]
            have := hRH U₁; rw [← heq] at this; omega
          have hH₂U₂ : H₂ ≤ U₂ := by
            by_contra hnot
            have heq : (Finset.univ.filter fun i : I => ¬(S₂ i ≤ U₂)) =
                (Finset.univ.filter fun i : I => ¬(S i ≤ U₂)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i = i₀
              · subst hi; simp only [S₂, Function.update_self]
                exact ⟨fun _ h => hnot (le_trans hH₂_le h), fun _ => hnot⟩
              · simp [S₂, hi]
            have := hRH U₂; rw [← heq] at this; omega
          have hSi₀_sup : S i₀ ≤ U₁ ⊔ U₂ := by
            rw [← hsup]; exact sup_le (le_trans hH₁U₁ le_sup_left) (le_trans hH₂U₂ le_sup_right)
          let F_inf := Finset.univ.filter fun i : I => ¬(S i ≤ U₁ ⊓ U₂)
          let F_sup := Finset.univ.filter fun i : I => ¬(S i ≤ U₁ ⊔ U₂)
          let F₁ := Finset.univ.filter fun i : I => ¬(S₁ i ≤ U₁)
          let F₂ := Finset.univ.filter fun i : I => ¬(S₂ i ≤ U₂)
          have hF_card : F_inf.card + F_sup.card ≤ 1 + F₁.card + F₂.card := by
            have h1 : F_inf.card + F_sup.card = (F_inf ∪ F_sup).card + (F_inf ∩ F_sup).card :=
              (Finset.card_union_add_card_inter F_inf F_sup).symm
            have hsub_u : F_inf ∪ F_sup ⊆ insert i₀ (F₁ ∪ F₂) := by
              intro i hi
              by_cases hii : i = i₀
              · exact hii ▸ Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem
                rw [Finset.mem_union] at hi ⊢
                have hnot_inf : ¬(S i ≤ U₁ ⊓ U₂) := by
                  rcases hi with h | h
                  · exact (Finset.mem_filter.mp h).2
                  · intro hle; exact (Finset.mem_filter.mp h).2 (le_trans hle (le_trans inf_le_left le_sup_left))
                by_contra hboth; rw [not_or] at hboth
                have h1' : S i ≤ U₁ := by
                  by_contra h; exact hboth.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S₁, hii] using h⟩)
                have h2' : S i ≤ U₂ := by
                  by_contra h; exact hboth.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S₂, hii] using h⟩)
                exact hnot_inf (le_inf h1' h2')
            have hsub_i : F_inf ∩ F_sup ⊆ F₁ ∩ F₂ := by
              intro i hi
              have hsup_not : ¬(S i ≤ U₁ ⊔ U₂) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
              have hii : i ≠ i₀ := fun h => hsup_not (h ▸ hSi₀_sup)
              refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              · simp only [S₁, Function.update_of_ne hii]; intro h; exact hsup_not (le_trans h le_sup_left)
              · simp only [S₂, Function.update_of_ne hii]; intro h; exact hsup_not (le_trans h le_sup_right)
            have hc1 := le_trans (Finset.card_le_card hsub_u) (Finset.card_insert_le i₀ (F₁ ∪ F₂))
            have hc2 := Finset.card_le_card hsub_i
            have hc3 := Finset.card_union_add_card_inter F₁ F₂
            omega
          have hdim := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
          have hRH_inf := hRH (U₁ ⊓ U₂)
          have hRH_sup := hRH (U₁ ⊔ U₂)
          dsimp only [F_inf, F_sup, F₁, F₂] at hF_card
          omega

end RadoVectorSpace

/-! ## Section 2: Schwartz–Zippel Lemma over Finite Fields -/

section SchwartzZippel

/-- **Schwartz–Zippel Lemma (existence of a non-root):**
    If `P : MvPolynomial (Fin n) F` is nonzero and `P.totalDegree < Fintype.card F`,
    then there exists `x : Fin n → F` with `MvPolynomial.eval x P ≠ 0`. -/
lemma mvPolynomial_exists_eval_ne_zero {F : Type*} [Field F] [Fintype F] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) F), P ≠ 0 → P.totalDegree < Fintype.card F →
      ∃ x : Fin n → F, MvPolynomial.eval x P ≠ 0
  | 0, P, hP, _ => by
    refine ⟨Fin.elim0, ?_⟩
    intro hev
    apply hP
    ext d
    have hd : d = 0 := by ext i; exact Fin.elim0 i
    subst hd
    have hconst : P = MvPolynomial.C (P.coeff 0) := by
      ext m; have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm; simp
    rw [hconst, MvPolynomial.eval_C] at hev
    simpa using hev
  | n + 1, P, hP, hdeg => by
    classical
    let Q : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n P
    have hQ0 : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv F n).map_eq_zero_iff.mp h)
    let c : MvPolynomial (Fin n) F := Q.leadingCoeff
    have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    -- Show `c.totalDegree + Q.natDegree ≤ P.totalDegree`:
    have hc_deg : c.totalDegree + Q.natDegree ≤ P.totalDegree := by
      have hne_supp : c.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        exact hc0 (by ext m; by_contra h; exact (Finset.eq_empty_iff_forall_notMem.mp hemp m) (MvPolynomial.mem_support_iff.mpr h))
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup c.support hne_supp (fun s => s.sum fun _ e => e)
      have hne : c.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      let m' : Fin (n + 1) →₀ ℕ := Finsupp.cons Q.natDegree m
      have hm'_mem : m' ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]
        have hcoeff_gen : ∀ (R : MvPolynomial (Fin (n + 1)) F) (k : ℕ) (m : Fin n →₀ ℕ),
            ((MvPolynomial.finSuccEquiv F n R).coeff k).coeff m = R.coeff (Finsupp.cons k m) := by
          intro R
          induction R using MvPolynomial.induction_on' with
          | monomial d r =>
            intro k m
            have hfin_mono : MvPolynomial.finSuccEquiv F n (MvPolynomial.monomial d r) =
                Polynomial.monomial (d 0) (MvPolynomial.monomial (Finsupp.tail d) r) := by
              rw [MvPolynomial.monomial_eq, map_mul,
                  show MvPolynomial.finSuccEquiv F n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) from AlgEquiv.commutes _ r,
                  Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ,
                  map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero, map_prod]
              have htail : ∏ i : Fin n, (MvPolynomial.finSuccEquiv F n) (MvPolynomial.X i.succ ^ d i.succ) =
                  Polynomial.C (∏ i : Fin n, MvPolynomial.X i ^ (Finsupp.tail d) i) := by
                rw [map_prod]
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [map_pow, MvPolynomial.finSuccEquiv_X_succ, ← map_pow]; rfl
              rw [htail, mul_comm (Polynomial.X ^ d 0), ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
              congr 1
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            rw [hfin_mono, Polynomial.coeff_monomial]
            by_cases hk : d 0 = k
            · subst hk
              rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
              have hiff : Finsupp.tail d = m ↔ d = Finsupp.cons (d 0) m := by
                constructor
                · intro h; ext j; refine Fin.cases rfl (fun i => ?_) j
                  have := congrFun (congrArg DFunLike.coe h) i; simpa [Finsupp.tail_apply] using this
                · intro h; ext i; rw [h]; simp
              simp [hiff]
            · rw [Finsupp.single_eq_of_ne (Ne.symm hk), MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial,
                  if_neg (fun h => hk (by have := congrFun (congrArg DFunLike.coe h) 0; simpa using this))]
              rfl
          | add p q hp hq =>
            intro k m
            simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
        have hcoeff : (Q.coeff Q.natDegree).coeff m = P.coeff m' := hcoeff_gen P Q.natDegree m
        rw [← hcoeff]
        exact hne
      have hsum : m'.sum (fun _ e => e) = m.sum (fun _ e => e) + Q.natDegree := by
        simp [m', Finsupp.sum_cons, add_comm]
      calc c.totalDegree + Q.natDegree
          = m.sum (fun _ e => e) + Q.natDegree := by rw [MvPolynomial.totalDegree, hmax]
        _ = m'.sum (fun _ e => e) := hsum.symm
        _ ≤ P.support.sup (fun s => s.sum fun _ e => e) := Finset.le_sup (f := fun s => s.sum fun _ e => e) hm'_mem
    obtain ⟨x', hx'⟩ := mvPolynomial_exists_eval_ne_zero c hc0 (by omega)
    let q : Polynomial F := Q.map (MvPolynomial.eval x')
    have hq_lead : q.coeff Q.natDegree = MvPolynomial.eval x' c := by
      rw [Polynomial.coeff_map]; rfl
    have hq0 : q ≠ 0 := fun h => hx' (by rw [← hq_lead, h]; simp)
    have hq_deg : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    have hroots : q.roots.toFinset.card < Fintype.card F := by
      have h1 := Multiset.toFinset_card_le q.roots
      have h2 := Polynomial.card_roots' q
      omega
    have hne_univ : q.roots.toFinset ≠ Finset.univ := fun h => by
      rw [h, Finset.card_univ] at hroots; exact lt_irrefl _ hroots
    obtain ⟨x0, hx0⟩ : ∃ x0 : F, x0 ∉ q.roots.toFinset := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hq_eval : q.eval x0 ≠ 0 := by
      intro h0; exact hx0 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr h0))
    refine ⟨Fin.cons x0 x', ?_⟩
    have hev_eq : MvPolynomial.eval (Fin.cons x0 x') P = q.eval x0 := by
      have h := MvPolynomial.eval_eq_eval_mv_eval' (s := x') (y := x0) (f := P)
      simpa [q, Q, Polynomial.eval_map] using h
    rw [hev_eq]; exact hq_eval

/-- `totalDegree` of a finite sum is at most the `sup` of the `totalDegree`s. -/
lemma mvPoly_totalDegree_sum_le {F σ α : Type*} [CommRing F] (s : Finset α) (f : α → MvPolynomial σ F) (d : ℕ)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ d) : (∑ a ∈ s, f a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- `totalDegree` of a finite product is at most the sum of the `totalDegree`s. -/
lemma mvPoly_totalDegree_prod_le {F σ α : Type*} [CommRing F] (s : Finset α) (f : α → MvPolynomial σ F) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- Bound on the `totalDegree` of the determinant of a matrix of degree-`≤ 1` polynomials. -/
lemma totalDegree_det_le_card {F ι σ : Type*} [CommRing F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ F))
    (h1 : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ Fintype.card ι := by
  classical
  rw [Matrix.det_apply]
  refine mvPoly_totalDegree_sum_le _ _ _ fun π _ => ?_
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  refine le_trans (mvPoly_totalDegree_prod_le _ _) ?_
  calc ∑ i : ι, (M (π i) i).totalDegree
      ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => h1 (π i) i
    _ = Fintype.card ι := by simp

end SchwartzZippel

/-! ## Section 3: Theorem 5, Part 1 — Rado Achievability & Real-Budget Closure -/

section RadoAchievability

/-- The residue-mod-`x^d` linear map `p ↦ (p.coeff 0, ..., p.coeff (d - 1))` restricts to a
    linear isomorphism `radoW a U C ≃ₗ[F] (Fin (U - T) → F)` whenever `a` is injective and
    `|C| = T < U`. -/
noncomputable def radoWModEquiv {K U T : ℕ} {F : Type*} [Field F]
    (a : Fin K → Fˣ) (ha : Function.Injective a) (C : Finset (Fin K)) (hCT : C.card = T)
    (hTU : T < U) : radoW a U C ≃ₗ[F] (Fin (U - T) → F) := by
  classical
  have hfin_deg : Module.Finite F (Polynomial.degreeLT F U) := by
    let f : Polynomial.degreeLT F U →ₗ[F] (Fin U → F) :=
      { toFun := fun p j => p.1.coeff j.1
        map_add' := fun p q => by funext j; simp
        map_smul' := fun c p => by funext j; simp }
    exact Module.Finite.of_injective f fun p q hpq => Subtype.ext (by
      ext n
      by_cases hn : n < U
      · exact congrFun hpq ⟨n, hn⟩
      · have hp0 := Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)))
        have hq0 := Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp q.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)))
        rw [hp0, hq0])
  haveI : Module.Finite F (radoW a U C) :=
    Module.Finite.of_injective (Submodule.inclusion fun _ hp => hp.1) (Submodule.inclusion_injective _)
  let f : radoW a U C →ₗ[F] (Fin (U - T) → F) :=
    { toFun := fun p s => p.1.coeff s.1
      map_add' := fun p q => by funext s; simp
      map_smul' := fun c p => by funext s; simp }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    apply Subtype.ext
    change p.1 = 0
    by_contra hp0
    -- `X^(U - T) ∣ p.1`, so `p.1 = X^(U - T) * r` with `r ≠ 0`, `r.natDegree < T`,
    -- and `r` vanishes on all `T` distinct nonzero points `a c` (`c ∈ C`)!
    have hXdvd : (X : F[X]) ^ (U - T) ∣ p.1 := by
      rw [Polynomial.X_pow_dvd_iff]
      intro s hs
      have := congrFun hp ⟨s, hs⟩
      simpa [f] using this
    rcases hXdvd with ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h => hp0 (by rw [hr, h, mul_zero])
    have hr_roots : C.image (fun c => (a c : F)) ⊆ r.roots.toFinset := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0, Polynomial.IsRoot.def]
      have h0 : p.1.eval (a c : F) = 0 := p.2.2 c hc
      rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (a c).ne_zero)
    have hcard_img : (C.image (fun c => (a c : F))).card = T := by
      rw [Finset.card_image_of_injective _ (fun x y h => ha (Units.ext h)), hCT]
    have hdeg_r : T ≤ r.natDegree := le_trans (hcard_img ▸ Finset.card_le_card hr_roots)
      (le_trans (Multiset.toFinset_card_le r.roots) (Polynomial.card_roots' r))
    have hdeg_p : p.1.natDegree = (U - T) + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hr0, Polynomial.natDegree_X_pow]
    have hlt : p.1.natDegree < U := by
      have h := Polynomial.mem_degreeLT.mp p.2.1
      rw [Polynomial.degree_eq_natDegree hp0] at h
      exact_mod_cast h
    omega
  have hdim : Module.finrank F (radoW a U C) = Module.finrank F (Fin (U - T) → F) := by
    rw [finrank_radoW ha (by omega), hCT, Module.finrank_fin_fun]
  exact LinearEquiv.ofBijective f ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj |> fun hsurj => ⟨hinj, hsurj⟩)

/-- **Theorem 5, Part 1 (Finite-blocklength Rado achievability over `F_{q_0^t}`):**
    Let `H` satisfy `min_{e ∈ E} |e| ≥ K - U + 1` (`0 ≤ T < U < K`), let `a : Fin K → (ZMod p)ˣ`
    be injective (`p` prime), and let `Re ∈ radoPolytope H U T a` be a rational budget with
    `B ≥ 1` and `r : ↥H.edges → ℕ` satisfying `(r e : ℝ) = (B * (U - T) : ℕ) * Re e` for all `e`.
    Then over a finite extension field `F = GaloisField p t`, there exists a valid `LinearSecAgg`
    scheme of blocklength `L = B * (U - T)` with uniform `F`-vector symbols
    (`dim1 k = L`, `dim2 A k = B`, `keyDim e = r e`) achieving `(1, 1/(U - T), Re)`. -/
theorem thm_rado_achievability {K U T p : ℕ} [Fact p.Prime] {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (hmin : ∀ e ∈ H.edges, K - U + 1 ≤ e.card)
    (a : Fin K → (ZMod p)ˣ) (ha : Function.Injective a)
    (Re : ↥H.edges → ℝ) (hRe : Re ∈ radoPolytope H U T a)
    (B : ℕ) (hB : 1 ≤ B) (r : ↥H.edges → ℕ)
    (hr : ∀ e : ↥H.edges, (r e : ℝ) = ((B * (U - T) : ℕ) : ℝ) * Re e) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (t : ℕ) (_ : 1 ≤ t)
      (ls : LinearSecAgg F H U T),
      Fintype.card F = p ^ t ∧
      ls.L = B * (U - T) ∧
      (∀ k, ls.xDim k = B * (U - T)) ∧
      (∀ A hA k, ls.yDim A hA k = B) ∧
      (∀ e, ls.keyDim e = r e) ∧
      ls.toSecAggScheme.IsValid ∧
      ls.toSecAggScheme.AchievesRates 1 (1 / ((U - T : ℕ) : ℝ)) Re := by
  classical
  let d := U - T
  let n := K - T
  have hd_pos : 0 < d := by omega
  have hB_pos : 0 < B := by omega
  let F0 := ZMod p
  -- Step 1: Fix an `F0`-basis `bV e` of `radoV a U e.1` for each edge `e ∈ H.edges`.
  have hfin_deg0 : Module.Finite F0 (Polynomial.degreeLT F0 U) := by
    let f : Polynomial.degreeLT F0 U →ₗ[F0] (Fin U → F0) :=
      { toFun := fun q j => q.1.coeff j.1
        map_add' := fun q1 q2 => by funext j; simp
        map_smul' := fun c q => by funext j; simp }
    exact Module.Finite.of_injective f fun q1 q2 hq => Subtype.ext (by
      ext m
      by_cases hm : m < U
      · exact congrFun hq ⟨m, hm⟩
      · have h1 := Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp q1.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
        have h2 := Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp q2.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
        rw [h1, h2])
  have hfin_sub0 : ∀ M : Submodule F0 F0[X], M ≤ Polynomial.degreeLT F0 U → Module.Finite F0 M :=
    fun M hM => Module.Finite.of_injective (Submodule.inclusion hM) (Submodule.inclusion_injective hM)
  let dimV : ↥H.edges → ℕ := fun e => Module.finrank F0 (radoV a U e.1)
  have hfinV : ∀ e : ↥H.edges, Module.Finite F0 (radoV a U e.1) := fun e => hfin_sub0 _ (fun _ h => h.1)
  let bV : ∀ e : ↥H.edges, Module.Basis (Fin (dimV e)) F0 (radoV a U e.1) :=
    fun e => haveI := hfinV e; Module.finBasis F0 (radoV a U e.1)
  -- Step 2: For each maximal coalition `C` (`|C| = T`), prove via `rado_vector_space_spanning`
  -- that there exist coefficients over `F0` making the `C`-projection matrix surjective!
  let Coals : Finset (Finset (Fin K)) := Finset.univ.filter fun C : Finset (Fin K) => C.card = T
  -- Variable index type `Var`: tuples `(e, h, i, b, α)` where `i ∈ e`, `h < r e`, `b < B`, `α < dimV e`.
  let Var := Σ (e : ↥H.edges) (_h : Fin (r e)) (_i : ↥e.1) (_b : Fin B), Fin (dimV e)
  have hVar_fin : Fintype Var := inferInstance
  let varEquiv : Var ≃ Fin (Fintype.card Var) := Fintype.equivFin Var
  -- For each `C ∈ Coals`, target space `Target C := ↥(Hypergraph.honestUsers C) × Fin B × Fin d`
  -- and source key space `KeyIdx C := Σ (e : ↥(Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 C)), Fin (r e.1)`.
  let EC (C : Finset (Fin K)) : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C
  let Target (C : Finset (Fin K)) := ↥(Hypergraph.honestUsers C) × Fin B × Fin d
  let KeyIdx (C : Finset (Fin K)) := Σ (e : ↥(EC C)), Fin (r e.1)
  -- For any `R : Type` with `[CommRing R]` and `φ : F0 →+* R`, given coefficients `c : Var → R`,
  -- the `(Target C) × (KeyIdx C)` matrix `matC φ c C`:
  let matC {R : Type} [CommRing R] (φ : F0 →+* R) (c : Var → R) (C : Finset (Fin K)) :
      Matrix (Target C) (KeyIdx C) R := fun ⟨⟨i, _⟩, b, s⟩ ⟨⟨e, _⟩, h⟩ =>
    if hi : i ∈ e.1 then
      ∑ α : Fin (dimV e), c ⟨e, h, ⟨i, hi⟩, b, α⟩ * φ ((bV e α).1.coeff s.1)
    else 0
  -- Key step: for each `C ∈ Coals`, `rado_vector_space_spanning` produces `c0 : Var → F0` and
  -- a column injection `cols : Target C → KeyIdx C` such that `(matC (RingHom.id F0) c0 C).submatrix id cols` has `det ≠ 0`!
  have hC_witness : ∀ C ∈ Coals, ∃ (c0 : Var → F0) (cols : Target C → KeyIdx C),
      ((matC (RingHom.id F0) c0 C).submatrix id cols).det ≠ 0 := by
    intro C hC
    have hCT : C.card = T := (Finset.mem_filter.mp hC).2
    let HC := Hypergraph.honestUsers C
    -- Ambient vector space `V_C := Target C → F0` (finite-dimensional of finrank `n * B * d`)!
    let VC := Target C → F0
    -- For each `(e, h) : KeyIdx C`, define the subspace `Se (e, h) ≤ VC` spanned by all valid `c`-choices on `(e, h)`:
    let Se : KeyIdx C → Submodule F0 VC := fun ⟨⟨e, _⟩, _⟩ =>
      Submodule.span F0 (Set.range fun (p : ↥e.1 × Fin B × Fin (dimV e)) =>
        (fun ⟨⟨i, _⟩, b, s⟩ => if i = p.1.1 ∧ b = p.2.1 then (bV e p.2.2).1.coeff s.1 else 0 : VC))
    -- Verify the Rado–Hall condition for `Se` on `VC` from `hRe`!
    have hRH : ∀ Usub : Submodule F0 VC,
        Module.finrank F0 VC ≤ (Finset.univ.filter fun k : KeyIdx C => ¬(Se k ≤ Usub)).card + Module.finrank F0 Usub := by
      intro Usub
      -- For each `(i, b)`, pull back `Usub` along the `(i, b)`-coordinate inclusion `Fin d → F0 ↪ VC`,
      -- and map back to `radoW a U C` via `radoWModEquiv`!
      let eW := radoWModEquiv a ha C hCT hTU
      let incl : ↥HC → Fin B → (Fin d → F0) →ₗ[F0] VC := fun i b =>
        { toFun := fun v ⟨i', b', s⟩ => if i' = i ∧ b' = b then v s else 0
          map_add' := fun v1 v2 => by
            funext ⟨i', b', s⟩
            change (if i' = i ∧ b' = b then v1 s + v2 s else 0) = (if i' = i ∧ b' = b then v1 s else 0) + (if i' = i ∧ b' = b then v2 s else 0)
            split_ifs <;> ring
          map_smul' := fun r v => by
            funext ⟨i', b', s⟩
            change (if i' = i ∧ b' = b then r * v s else 0) = r * (if i' = i ∧ b' = b then v s else 0)
            split_ifs <;> ring }
      let Uib : ↥HC → Fin B → Submodule F0 (radoW a U C) := fun i b =>
        Submodule.comap (incl i b ∘ₗ eW.toLinearMap) Usub
      let Ui : ↥HC → Submodule F0 F0[X] := fun i =>
        Submodule.map (radoW a U C).subtype (⨅ b : Fin B, Uib i b)
      let Fset : Finset ↥H.edges := (EC C).filter fun e => ∀ i : ↥HC, i.1 ∈ e.1 → radoV a U e.1 ≤ Ui i
      -- 1) If `e ∈ EC C \ Fset`, then `¬(Se ⟨⟨e, he⟩, h⟩ ≤ Usub)` for all `h < r e`:
      have hnot_le : ∀ (e : ↥(EC C)) (h : Fin (r e.1)), e.1 ∉ Fset → ¬(Se ⟨e, h⟩ ≤ Usub) := by
        intro e h heF hle
        apply heF
        refine Finset.mem_filter.mpr ⟨e.2, fun i hi => ?_⟩
        intro p hpV
        have hpW : p ∈ radoW a U C := radoV_le_radoW a U (Finset.mem_filter.mp e.2).2 hpV
        refine Submodule.mem_map.mpr ⟨⟨p, hpW⟩, ?_, rfl⟩
        rw [Submodule.mem_iInf]
        intro b
        -- Express `⟨p, hpV⟩` in the basis `bV e`:
        have hrepr := (bV e.1).sum_repr ⟨p, hpV⟩
        have hmem_Se : (incl i b (eW ⟨p, hpW⟩)) ∈ Se ⟨e, h⟩ := by
          have heq : incl i b (eW ⟨p, hpW⟩) =
              ∑ α : Fin (dimV e.1), (bV e.1).repr ⟨p, hpV⟩ α •
                (fun ⟨⟨i', _⟩, b', s⟩ => if i' = i.1 ∧ b' = b then (bV e.1 α).1.coeff s.1 else 0 : VC) := by
            funext ⟨⟨i', hi'⟩, b', s⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incl, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hcond : (⟨i', hi'⟩ : ↥HC) = i ∧ b' = b
            · rw [if_pos hcond]
              rcases hcond with ⟨hii, rfl⟩
              have hii' : i' = i.1 := congrArg Subtype.val hii
              subst hii'
              have hp_eq : p = ∑ α : Fin (dimV e.1), (bV e.1).repr ⟨p, hpV⟩ α • (bV e.1 α).1 := by
                have h := congrArg (radoV a U e.1).subtype hrepr
                rw [map_sum] at h
                simpa [Submodule.coe_smul] using h.symm
              change p.coeff s.1 = _
              conv_lhs => rw [hp_eq]
              rw [← Polynomial.lcoeff_apply, map_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Polynomial.lcoeff_apply, Polynomial.coeff_smul, smul_eq_mul, if_pos ⟨rfl, rfl⟩]
            · rw [if_neg hcond]
              symm
              refine Finset.sum_eq_zero fun α _ => ?_
              have hcond' : ¬(i' = i.1 ∧ b' = b) := fun ⟨h1, h2⟩ => hcond ⟨Subtype.ext h1, h2⟩
              rw [if_neg hcond', mul_zero]
          rw [heq]
          exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _
            (Submodule.subset_span ⟨(⟨i.1, hi⟩, b, α), rfl⟩)
        exact hle hmem_Se
      -- 2) Therefore `#{k : ¬(Se k ≤ Usub)} ≥ ∑ e ∈ EC C \ Fset, r e`!
      have hcard_ge : ∑ e ∈ EC C \ Fset, r e ≤ (Finset.univ.filter fun k : KeyIdx C => ¬(Se k ≤ Usub)).card := by
        have hsub : (Finset.univ.filter fun k : KeyIdx C => k.1.1 ∉ Fset) ⊆
            (Finset.univ.filter fun k : KeyIdx C => ¬(Se k ≤ Usub)) := by
          intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_le k.1 k.2 (Finset.mem_filter.mp hk).2⟩
        refine le_trans ?_ (Finset.card_le_card hsub)
        have hcard_eq : (Finset.univ.filter fun k : KeyIdx C => k.1.1 ∉ Fset).card =
            ∑ e ∈ EC C \ Fset, r e := by
          rw [Finset.card_filter, Fintype.sum_sigma]
          trans ∑ e : ↥(EC C), if e.1 ∉ Fset then r e.1 else 0
          · refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs with he
            · simp
            · simp
          · rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun e _ => e.1)
              (fun e he => Finset.mem_sdiff.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun b hb => ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hb).2⟩, rfl⟩)
              (fun _ _ => rfl)
        exact le_of_eq hcard_eq.symm
      -- 3) By `hRe` (Rado polytope at `(C, Fset)`), `∑ e ∈ EC C \ Fset, r e ≥ B * ∑ i ∈ HC, (d - finrank (⨆ e ∈ F_i, radoV e))`
      --    `≥ B * ∑ i ∈ HC, (d - finrank (Ui i))`!
      have hrado := hRe.2 C hCT Fset (Finset.filter_subset _ _)
      have hsum_r_real : (∑ e ∈ EC C \ Fset, (r e : ℝ)) ≥
          (B : ℝ) * ∑ i ∈ HC, ((d : ℝ) - (Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) : ℝ)) := by
        have hLHS : (∑ e ∈ EC C \ Fset, (r e : ℝ)) = ((B * d : ℕ) : ℝ) * ∑ e ∈ EC C \ Fset, Re e := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => hr e
        rw [hLHS]
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hrado (show (0 : ℝ) ≤ (B : ℝ) * (d : ℝ) by positivity)
        have hsimp : (B : ℝ) * (d : ℝ) * ((1 / (d : ℝ)) * ∑ i ∈ HC, ((d : ℝ) -
            (Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) : ℝ))) =
            (B : ℝ) * ∑ i ∈ HC, ((d : ℝ) -
            (Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) : ℝ)) := by
          field_simp [ne_of_gt hd_posR]
        push_cast; linarith
      -- 4) Relate `finrank VC - finrank Usub ≤ ∑_{i ∈ HC} ∑_{b < B} (d - finrank (Uib i b)) ≤ B * ∑_{i ∈ HC} (d - finrank (Ui i))`!
      have hUi_le : ∀ i : ↥HC, (⨆ e ∈ Fset.filter (fun e => i.1 ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) ≤ Ui i :=
        fun i => iSup₂_le fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 i (Finset.mem_filter.mp he).2
      have hfin_W : Module.Finite F0 (radoW a U C) := hfin_sub0 _ (fun _ h => h.1)
      have hfin_Ui : ∀ i : ↥HC, Module.Finite F0 (Ui i) := fun i =>
        hfin_sub0 _ (fun p hp => by rcases Submodule.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.2.1)
      have hdim_Ui_le : ∀ (i : ↥HC) (b : Fin B), Module.finrank F0 (Ui i) ≤ Module.finrank F0 (Uib i b) := by
        intro i b
        have h1 : Module.finrank F0 (Ui i) = Module.finrank F0 (⨅ b' : Fin B, Uib i b' : Submodule F0 (radoW a U C)) :=
          Submodule.finrank_map_subtype_eq _ _
        rw [h1]; exact Submodule.finrank_mono (iInf_le _ b)
      -- Direct sum of `incl i b (eW (Uib i b))` sits inside `Usub`, giving `finrank Usub ≥ ∑ i, ∑ b, finrank (Uib i b)`!
      have hUsub_ge : ∑ i : ↥HC, ∑ b : Fin B, Module.finrank F0 (Uib i b) ≤ Module.finrank F0 Usub := by
        -- Define the injective linear map `Ψ : (∀ p : ↥HC × Fin B, Uib p.1 p.2) →ₗ[F0] Usub`!
        let Ψ : ((p : ↥HC × Fin B) → Uib p.1 p.2) →ₗ[F0] Usub :=
          { toFun := fun g => ⟨∑ p : ↥HC × Fin B, incl p.1 p.2 (eW (g p).1),
              Submodule.sum_mem _ fun p _ => (g p).2⟩
            map_add' := fun g1 g2 => Subtype.ext (by simp [Finset.sum_add_distrib])
            map_smul' := fun r g => Subtype.ext (by simp [Finset.smul_sum]) }
        have hΨ_inj : Function.Injective Ψ := by
          intro g1 g2 hg
          funext ⟨i, b⟩
          apply Subtype.ext
          apply eW.injective
          funext s
          have hval := congrFun (congrArg Subtype.val hg) (i, b, s)
          dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at hval
          rw [Finset.sum_apply, Finset.sum_apply] at hval
          simp only [incl, LinearMap.coe_mk, AddHom.coe_mk] at hval
          rw [Finset.sum_eq_single (i, b) (fun p _ hp => by
            rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hp rfl) (by simp)] at hval
          rw [Finset.sum_eq_single (i, b) (fun p _ hp => by
            rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hp rfl) (by simp)] at hval
          simpa using hval
        haveI : Module.Finite F0 (radoW a U C) := hfin_W
        haveI (q : ↥HC × Fin B) : Module.Finite F0 (Uib q.1 q.2) :=
          Module.Finite.of_injective (Uib q.1 q.2).subtype (Submodule.subtype_injective _)
        haveI (q : ↥HC × Fin B) : Module.Free F0 (Uib q.1 q.2) :=
          Module.Free.of_basis (Module.Basis.ofVectorSpace F0 (Uib q.1 q.2))
        have h1 := LinearMap.finrank_le_finrank_of_injective hΨ_inj
        rw [Module.finrank_pi_fintype, Fintype.sum_prod_type] at h1
        exact h1
      -- Combine (2), (3), (4) in `ℝ` and cast back to `ℕ`!
      have hVC_dim : Module.finrank F0 VC = HC.card * B * d := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one,
            Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      have hsum_ineq : (HC.card * B * d : ℝ) - (Module.finrank F0 Usub : ℝ) ≤
          (B : ℝ) * ∑ i ∈ HC, ((d : ℝ) - (Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) : ℝ)) := by
        have hUsub_geR : (∑ i : ↥HC, ∑ b : Fin B, (Module.finrank F0 (Uib i b) : ℝ)) ≤ (Module.finrank F0 Usub : ℝ) := by
          exact_mod_cast hUsub_ge
        have hstep : (B : ℝ) * ∑ i ∈ HC, (Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) : ℝ) ≤
            ∑ i : ↥HC, ∑ b : Fin B, (Module.finrank F0 (Uib i b) : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort HC]
          refine Finset.sum_le_sum fun i _ => ?_
          haveI : Module.Finite F0 (Ui i) := hfin_Ui i
          have hle_i : Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i.1 ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) ≤
              Module.finrank F0 (Ui i) := Submodule.finrank_mono (hUi_le i)
          calc (B : ℝ) * (Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i.1 ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) : ℝ)
              = ∑ _b : Fin B, (Module.finrank F0 (⨆ e ∈ Fset.filter (fun e => i.1 ∈ e.1), radoV a U e.1 : Submodule F0 F0[X]) : ℝ) := by simp
            _ ≤ ∑ b : Fin B, (Module.finrank F0 (Uib i b) : ℝ) := Finset.sum_le_sum fun b _ => by
                exact_mod_cast le_trans hle_i (hdim_Ui_le i b)
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
        have hmul_eq : (B : ℝ) * ((HC.card : ℝ) * (d : ℝ)) = (HC.card * B * d : ℝ) := by ring
        linarith
      have hcard_geR : (∑ e ∈ EC C \ Fset, (r e : ℝ)) ≤ ((Finset.univ.filter fun k : KeyIdx C => ¬(Se k ≤ Usub)).card : ℝ) := by
        exact_mod_cast hcard_ge
      have hfinalR : (Module.finrank F0 VC : ℝ) ≤
          ((Finset.univ.filter fun k : KeyIdx C => ¬(Se k ≤ Usub)).card : ℝ) + (Module.finrank F0 Usub : ℝ) := by
        rw [hVC_dim]; push_cast; linarith
      exact_mod_cast hfinalR
    -- Apply `rado_vector_space_spanning` to get a spanning selection `v : KeyIdx C → VC` with `v k ∈ Se k`!
    obtain ⟨v, hv_mem, hv_top⟩ := rado_vector_space_spanning Se hRH
    -- Extract explicit coefficients `c0 : Var → F0` reproducing `v` as the columns of `matC (RingHom.id F0) c0 C`:
    have hv_decomp : ∀ k : KeyIdx C, ∃ ck : ↥k.1.1.1 → Fin B → Fin (dimV k.1.1) → F0,
        v k = fun ⟨⟨i, _⟩, b, s⟩ => if hi : i ∈ k.1.1.1 then
          ∑ α : Fin (dimV k.1.1), ck ⟨i, hi⟩ b α * (bV k.1.1 α).1.coeff s.1 else 0 := by
      intro k
      have hmem := hv_mem k
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨⟨i0, b0, α0⟩, rfl⟩
        refine ⟨fun i b α => if i = i0 ∧ b = b0 ∧ α = α0 then 1 else 0, ?_⟩
        funext ⟨⟨i, _⟩, b, s⟩
        dsimp only
        by_cases hi : i ∈ k.1.1.1
        · rw [dif_pos hi]
          by_cases hcond : i = i0.1 ∧ b = b0
          · rcases hcond with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩]
            rw [Finset.sum_eq_single α0 (fun α _ hα => by simp [hα]) (by simp)]
            simp [Subtype.ext_iff]
          · rw [if_neg hcond]
            refine (Finset.sum_eq_zero fun α _ => ?_).symm
            have : ¬((⟨i, hi⟩ : ↥k.1.1.1) = i0 ∧ b = b0 ∧ α = α0) := fun ⟨h1, h2, _⟩ => hcond ⟨congrArg Subtype.val h1, h2⟩
            simp [this]
        · have hne : ¬(i = i0.1 ∧ b = b0) := by rintro ⟨rfl, _⟩; exact hi i0.2
          rw [dif_neg hi, if_neg hne]
      · exact ⟨fun _ _ _ => 0, by funext ⟨⟨i, _⟩, b, s⟩; change (0 : F0) = _; dsimp only; split_ifs <;> simp⟩
      · rintro x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩
        refine ⟨fun i b α => cx i b α + cy i b α, ?_⟩
        funext ⟨⟨i, hiHC⟩, b, s⟩
        change x (⟨i, hiHC⟩, b, s) + y (⟨i, hiHC⟩, b, s) = _
        rw [hx, hy]
        dsimp only
        split_ifs
        · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ => by ring
        · simp
      · rintro r0 x _ ⟨cx, hx⟩
        refine ⟨fun i b α => r0 * cx i b α, ?_⟩
        funext ⟨⟨i, hiHC⟩, b, s⟩
        change r0 * x (⟨i, hiHC⟩, b, s) = _
        rw [hx]
        dsimp only
        split_ifs
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
        · simp
    choose ck hck using hv_decomp
    let c0 : Var → F0 := fun ⟨e, h, i, b, α⟩ =>
      if he : e ∈ EC C then ck ⟨⟨e, he⟩, h⟩ i b α else 0
    have hmat_col : ∀ k : KeyIdx C, (fun t : Target C => matC (RingHom.id F0) c0 C t k) = v k := by
      rintro ⟨⟨e, he⟩, h⟩; funext ⟨⟨i, hiHC⟩, b, s⟩
      rw [hck ⟨⟨e, he⟩, h⟩]; dsimp only [matC, RingHom.id_apply]
      split_ifs with hi
      · refine Finset.sum_congr rfl fun α _ => ?_
        simp [c0, he]
      · rfl
    -- Since `range v` spans `VC`, extract a basis subset `cols : Target C → KeyIdx C` with `det ≠ 0`!
    obtain ⟨Bset, hBsub, hBspan, hBlin⟩ := exists_linearIndependent F0 (Set.range v)
    rw [hv_top] at hBspan
    have hBfin : Fintype Bset := Fintype.ofFinite Bset
    let bVC : Module.Basis Bset F0 VC := Module.Basis.mk hBlin (by rw [Subtype.range_coe]; exact hBspan.ge)
    have hcard_eq : Fintype.card Bset = Fintype.card (Target C) := by
      have h1 := Module.finrank_eq_card_basis bVC
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one] at h1
      exact h1.symm
    let eB : Target C ≃ Bset := Fintype.equivOfCardEq hcard_eq.symm
    have hcols_ex : ∀ t : Target C, ∃ k : KeyIdx C, v k = (eB t).1 := fun t => hBsub (eB t).2
    choose cols hcols using hcols_ex
    refine ⟨c0, cols, ?_⟩
    -- The matrix `A0 := (matC (RingHom.id F0) c0 C).submatrix id cols` has linearly independent columns,
    -- so `Matrix.mulVecLin A0` is injective (hence bijective on finite-dim `VC`), giving `A0.det ≠ 0`!
    let A0 : Matrix (Target C) (Target C) F0 := (matC (RingHom.id F0) c0 C).submatrix id cols
    have hA0_lin : LinearIndependent F0 (fun t : Target C => fun row : Target C => A0 row t) := by
      have heq : (fun t : Target C => fun row : Target C => A0 row t) = fun t => (eB t).1 := by
        funext t row; change matC (RingHom.id F0) c0 C row (cols t) = (eB t).1 row
        rw [← hcols t, ← hmat_col (cols t)]
      rw [heq]
      exact hBlin.comp eB eB.injective
    have hA0_inj : Function.Injective (Matrix.mulVecLin A0) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      have hlin := Fintype.linearIndependent_iff.mp hA0_lin x
      funext t; apply hlin
      funext row
      have h0 := congrFun hx row
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
    have hA0_bij : Function.Bijective (Matrix.mulVecLin A0) :=
      ⟨hA0_inj, (LinearMap.injective_iff_surjective.mp hA0_inj)⟩
    let eqA : (Target C → F0) ≃ₗ[F0] (Target C → F0) := LinearEquiv.ofBijective (Matrix.mulVecLin A0) hA0_bij
    let B0 : Matrix (Target C) (Target C) F0 := LinearMap.toMatrix' eqA.symm.toLinearMap
    have hBA : B0 * A0 = 1 := by
      ext i j
      have h := congrFun (eqA.symm_apply_apply (Pi.single j (1 : F0))) i
      have hmul : Matrix.mulVec (B0 * A0) (Pi.single j (1 : F0)) i = (B0 * A0) i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hmul, ← Matrix.mulVec_mulVec]
      have hB0 : ∀ v, Matrix.mulVec B0 v = eqA.symm v := fun v => by
        simpa [B0] using LinearMap.toMatrix'_mulVec eqA.symm.toLinearMap v
      rw [hB0]
      change eqA.symm (eqA (Pi.single j 1)) i = (1 : Matrix (Target C) (Target C) F0) i j
      rw [h, Matrix.one_apply, Pi.single_apply, eq_comm]
    intro hdet0
    have h1 := congrArg Matrix.det hBA
    rw [Matrix.det_mul, Matrix.det_one, hdet0, mul_zero] at h1
    exact zero_ne_one h1
  choose c0W colsW hdetW using hC_witness
  -- Step 3: Pick extension degree `t ≥ 1` with `p ^ t > Coals.card * (n * B * d)`!
  let degBound : ℕ := Coals.card * (n * B * d)
  let t : ℕ := degBound + 1
  have ht1 : 1 ≤ t := by omega
  haveI : NeZero t := ⟨by omega⟩
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  let F : Type := Polynomial.SplittingField ((Polynomial.X : (ZMod p)[X]) ^ (p ^ t) - Polynomial.X)
  have hcard_nat : Nat.card F = p ^ t := GaloisField.card p t (by omega)
  haveI : Finite F := Nat.finite_of_card_ne_zero (by rw [hcard_nat]; positivity)
  letI : Fintype F := Fintype.ofFinite F
  have hcard_eq_F : Fintype.card F = p ^ t := by rwa [← Nat.card_eq_fintype_card]
  have hcard_F : degBound < Fintype.card F := by
    rw [hcard_eq_F]
    calc degBound < 2 ^ (degBound + 1) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
      _ ≤ p ^ (degBound + 1) := Nat.pow_le_pow_left hp2 _
  let ι : F0 →+* F := algebraMap (ZMod p) F
  have hι_inj : Function.Injective ι := RingHom.injective ι
  let aF : Fin K → Fˣ := fun k => Units.map ι.toMonoidHom (a k)
  have haF : Function.Injective aF := fun x y h => ha (Units.ext (hι_inj (congrArg Units.val h)))
  -- Step 4: Form the product polynomial `P_prod : MvPolynomial (Fin (Fintype.card Var)) F` of all `Δ_C`!
  let Xvar : Var → MvPolynomial (Fin (Fintype.card Var)) F := fun v => MvPolynomial.X (varEquiv v)
  let polyDet : ∀ C ∈ Coals, MvPolynomial (Fin (Fintype.card Var)) F := fun C hC =>
    ((matC (MvPolynomial.C.comp ι) Xvar C).submatrix id (colsW C hC)).det
  have hpolyDet_ne : ∀ C (hC : C ∈ Coals), polyDet C hC ≠ 0 := by
    intro C hC h0
    let ev : Fin (Fintype.card Var) → F := fun j => ι (c0W C hC (varEquiv.symm j))
    have hev0 : MvPolynomial.eval ev (polyDet C hC) = 0 := by rw [h0, map_zero]
    -- Show `eval ev (polyDet C hC) = ι (det (A0)) ≠ 0`!
    have hev_eq : MvPolynomial.eval ev (polyDet C hC) =
        ι ((matC (RingHom.id F0) (c0W C hC) C).submatrix id (colsW C hC)).det := by
      dsimp only [polyDet]
      rw [RingHom.map_det, RingHom.map_det]
      congr 1; ext row col
      rcases row with ⟨⟨i, _⟩, b, s⟩
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
      cases hcol : colsW C hC col with | mk e' h' =>
      rcases e' with ⟨e, he⟩
      dsimp only [matC, RingHom.id_apply]
      split_ifs with hi
      · simp only [map_sum, map_mul, RingHom.comp_apply, MvPolynomial.eval_C, Xvar, MvPolynomial.eval_X, ev, Equiv.symm_apply_apply]
      · simp
    rw [hev_eq] at hev0
    exact hdetW C hC (hι_inj (by simpa using hev0))
  have hpolyDet_deg : ∀ C (hC : C ∈ Coals), (polyDet C hC).totalDegree ≤ n * B * d := by
    intro C hC
    have hCT : C.card = T := (Finset.mem_filter.mp hC).2
    have h1 := totalDegree_det_le_card ((matC (MvPolynomial.C.comp ι) Xvar C).submatrix id (colsW C hC)) (fun row col => by
      rcases row with ⟨⟨i, _⟩, b, s⟩
      dsimp only [Matrix.submatrix_apply, id_eq]
      cases hcol : colsW C hC col with | mk e' h' =>
      rcases e' with ⟨e, he⟩
      dsimp only [matC]
      split_ifs with hi
      · refine mvPoly_totalDegree_sum_le _ _ _ fun α _ => ?_
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp [Xvar, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
      · simp)
    have hcard_T : Fintype.card (Target C) = n * B * d := by
      simp [Target, Hypergraph.honestUsers, hCT, n, d, mul_assoc]
    rwa [hcard_T] at h1
  let Pprod : MvPolynomial (Fin (Fintype.card Var)) F := ∏ C ∈ Coals.attach, polyDet C.1 C.2
  have hPprod_ne : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun C _ => hpolyDet_ne C.1 C.2
  have hPprod_deg : Pprod.totalDegree ≤ degBound := by
    refine le_trans (mvPoly_totalDegree_prod_le _ _) ?_
    calc ∑ C ∈ Coals.attach, (polyDet C.1 C.2).totalDegree
        ≤ ∑ _C ∈ Coals.attach, (n * B * d) := Finset.sum_le_sum fun C _ => hpolyDet_deg C.1 C.2
      _ = degBound := by simp [degBound]
  obtain ⟨xStar, hxStar⟩ := mvPolynomial_exists_eval_ne_zero Pprod hPprod_ne (lt_of_le_of_lt hPprod_deg hcard_F)
  let cStar : Var → F := fun v => xStar (varEquiv v)
  have hdetStar : ∀ C (hC : C ∈ Coals), ((matC ι cStar C).submatrix id (colsW C hC)).det ≠ 0 := by
    intro C hC h0
    apply hxStar
    have hprod_eval : MvPolynomial.eval xStar Pprod =
        ∏ C' ∈ Coals.attach, MvPolynomial.eval xStar (polyDet C'.1 C'.2) := map_prod _ _ _
    rw [hprod_eval]
    refine Finset.prod_eq_zero (Finset.mem_attach Coals ⟨C, hC⟩) ?_
    have hev_eq : MvPolynomial.eval xStar (polyDet C hC) =
        ((matC ι cStar C).submatrix id (colsW C hC)).det := by
      dsimp only [polyDet]
      rw [RingHom.map_det]
      congr 1; ext row col
      rcases row with ⟨⟨i, _⟩, b, s⟩
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
      cases hcol : colsW C hC col with | mk e' h' =>
      rcases e' with ⟨e, he⟩
      dsimp only [matC]
      split_ifs with hi
      · simp only [map_sum, map_mul, RingHom.comp_apply, MvPolynomial.eval_C, Xvar, MvPolynomial.eval_X, cStar]
      · simp
    rw [hev_eq, h0]
  -- Step 5: Construct the `LinearSecAgg F H U T` polynomial scheme using `cStar`!
  let polyP : ∀ (i : Fin K) (b : Fin B) (e : ↥H.edges) (_ : i ∈ e.1) (h : Fin (r e)), F[X] :=
    fun i b e hi h => ∑ α : Fin (dimV e), cStar ⟨e, h, ⟨i, hi⟩, b, α⟩ • (bV e α).1.map ι
  have hpolyP_deg : ∀ i b e hi h, polyP i b e hi h ∈ Polynomial.degreeLT F U := by
    intro i b e hi h
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_map_le (Polynomial.mem_degreeLT.mp (bV e α).2.1)
  have hpolyP_vanish : ∀ i b e hi h (j : Fin K), j ∉ e.1 → (polyP i b e hi h).eval (aF j : F) = 0 := by
    intro i b e hi h j hj
    dsimp only [polyP]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
    have hmap : ((bV e α).1.map ι).eval (aF j : F) = ι ((bV e α).1.eval (a j : F0)) := by
      change ((bV e α).1.map ι).eval (ι (a j : F0)) = _; exact Polynomial.eval_map_apply ι (a j : F0)
    rw [hmap, (bV e α).2.2 j hj, map_zero, mul_zero]
  let idxEquiv : Fin B × Fin d ≃ Fin (B * d) := finProdFinEquiv
  let ls : LinearSecAgg F H U T :=
    { L := B * d
      hL := Nat.mul_pos hB_pos hd_pos
      xDim := fun _ => B * d
      yDim := fun _ _ _ => B
      keyDim := r
      enc1 := fun i w z idx =>
        let bs := idxEquiv.symm idx
        w idx + ∑ e : {e : ↥H.edges // i ∈ e.1}, ∑ h : Fin (r e.1),
          z e h * (polyP i bs.1 e.1 e.2 h).coeff bs.2.1
      enc1_add := fun i w1 w2 z1 z2 => by
        funext idx; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      enc2 := fun A _ k _ _ z b =>
        ∑ e : {e : ↥H.edges // k ∈ e.1}, ∑ i ∈ (A.filter fun i => i ∈ e.1.1).attach,
          ∑ h : Fin (r e.1), z e h * (polyP i.1 b e.1 (Finset.mem_filter.mp i.2).2 h).eval (aF k : F)
      enc2_add := fun A _ k _ _ _ z1 z2 => by
        funext b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  -- Helper: the full polynomial `P_{i, b}(z) := ∑_{e ∋ i} ∑_h z e h • polyP i b e h`!
  let Pfull : (∀ e : ↥H.edges, Fin (r e) → F) → Fin K → Fin B → F[X] := fun z i b =>
    ∑ e : {e : ↥H.edges // i ∈ e.1}, ∑ h : Fin (r e.1), z e.1 h • polyP i b e.1 e.2 h
  have hPfull_deg : ∀ z i b, Pfull z i b ∈ Polynomial.degreeLT F U := fun z i b =>
    Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun h _ =>
      Submodule.smul_mem _ _ (hpolyP_deg i b e.1 e.2 h)
  have hPfull_enc1 : ∀ z i w idx,
      ls.enc1 i w (fun e => z e.1) idx = w idx + (Pfull z i (idxEquiv.symm idx).1).coeff (idxEquiv.symm idx).2.1 := by
    intro z i w idx
    dsimp only [ls, Pfull]
    congr 1
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => by rw [Polynomial.lcoeff_apply, Polynomial.coeff_smul, smul_eq_mul]
  have hPfull_enc2 : ∀ A hA k hk w z (b : Fin B),
      ls.enc2 A hA k hk w (fun e => z e.1) b = ∑ i ∈ A, (Pfull z i b).eval (aF k : F) := by
    intro A hA k hk w z b
    dsimp only [ls, Pfull]
    have hRHS : ∑ i ∈ A, (∑ e : {e : ↥H.edges // i ∈ e.1},
        ∑ h : Fin (r e.1), z e.1 h • polyP i b e.1 e.2 h).eval (aF k : F) =
        ∑ i ∈ A, ∑ e : ↥H.edges, if hi : i ∈ e.1 then if k ∈ e.1 then
          ∑ h : Fin (r e), z e h * (polyP i b e hi h).eval (aF k : F) else 0 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Polynomial.coe_evalRingHom, map_sum]
      trans ∑ e : ↥H.edges, if hi : i ∈ e.1 then
          (Polynomial.evalRingHom (aF k : F)) (∑ h : Fin (r e), z e h • polyP i b e hi h) else 0
      · trans ∑ e ∈ Finset.univ.filter (fun e : ↥H.edges => i ∈ e.1),
            (if hi : i ∈ e.1 then (Polynomial.evalRingHom (aF k : F)) (∑ h : Fin (r e), z e h • polyP i b e hi h) else 0)
        · refine Finset.sum_bij (fun e _ => e.1)
            (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun e _ => by rw [dif_pos e.2])
        · rw [Finset.sum_subset (Finset.filter_subset _ _)]
          intro e _ hnot; rw [dif_neg (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
      · refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with hi hke
        · rw [map_sum]; refine Finset.sum_congr rfl fun h _ => by rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
        · rw [map_sum]; refine Finset.sum_eq_zero fun h _ => ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, hpolyP_vanish _ _ _ _ _ k hke, mul_zero]
        · rfl
    rw [hRHS, Finset.sum_comm]
    trans ∑ e : ↥H.edges, if k ∈ e.1 then
        ∑ i ∈ (A.filter fun i => i ∈ e.1).attach,
          ∑ h : Fin (r e), z e h * (polyP i.1 b e (Finset.mem_filter.mp i.2).2 h).eval (aF k : F) else 0
    · trans ∑ e ∈ Finset.univ.filter (fun e : ↥H.edges => k ∈ e.1),
          (if k ∈ e.1 then ∑ i ∈ (A.filter fun i => i ∈ e.1).attach,
            ∑ h : Fin (r e), z e h * (polyP i.1 b e (Finset.mem_filter.mp i.2).2 h).eval (aF k : F) else 0)
      · refine Finset.sum_bij (fun e _ => e.1)
          (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun e _ => by rw [if_pos e.2])
      · rw [Finset.sum_subset (Finset.filter_subset _ _)]
        intro e _ hnot; rw [if_neg (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
    · refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with hke
      · trans ∑ i ∈ A.filter (fun i => i ∈ e.1),
            (if hi : i ∈ e.1 then ∑ h : Fin (r e), z e h * (polyP i b e hi h).eval (aF k : F) else 0)
        · refine Finset.sum_bij (fun i _ => i.1) (fun i _ => i.2)
            (fun a _ b _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)
            (fun i _ => by rw [dif_pos (Finset.mem_filter.mp i.2).2])
        · rw [Finset.sum_subset (Finset.filter_subset _ _)]
          intro i hiA hnot; rw [dif_neg (fun h => hnot (Finset.mem_filter.mpr ⟨hiA, h⟩))]
      · refine (Finset.sum_eq_zero fun i _ => ?_).symm
        split_ifs <;> rfl
  -- Step 6: Prove Decodability (`ls.isDecodable_of_kernel`)!
  have hdec : ls.toSecAggScheme.IsDecodable := by
    apply ls.isDecodable_of_kernel
    intro A U2 hA hsub hU2 w z hX hY idx
    let bs := idxEquiv.symm idx
    let Q : F[X] := ∑ i ∈ A, Pfull z i bs.1
    have hQ_deg : Q ∈ Polynomial.degreeLT F U := Submodule.sum_mem _ fun i _ => hPfull_deg z i bs.1
    have hQ_zero : Q = 0 := by
      by_contra hQ0
      have hroots : U2.image (fun k => (aF k : F)) ⊆ Q.roots.toFinset := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]
        have hYk := congrFun (hY k hk) bs.1
        rw [hPfull_enc2 A hA k (hsub hk) (w k) z bs.1] at hYk
        have hev : Q.eval (aF k : F) = ∑ i ∈ A, (Pfull z i bs.1).eval (aF k : F) := by
          dsimp only [Q]; rw [← Polynomial.coe_evalRingHom, map_sum]
        simpa [hev] using hYk
      have hcard_img : (U2.image (fun k => (aF k : F))).card = U2.card :=
        Finset.card_image_of_injective _ (fun x y h => haF (Units.ext h))
      have hdeg_ge : U ≤ Q.natDegree := le_trans (hU2.trans (le_of_eq hcard_img.symm))
        (le_trans (Finset.card_le_card hroots) (le_trans (Multiset.toFinset_card_le Q.roots) (Polynomial.card_roots' Q)))
      have hdeg_lt : Q.natDegree < U := by
        have h := Polynomial.mem_degreeLT.mp hQ_deg
        rw [Polynomial.degree_eq_natDegree hQ0] at h
        exact_mod_cast h
      omega
    have hsumX : ∑ i ∈ A, (w i idx + (Pfull z i bs.1).coeff bs.2.1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hXi := congrFun (hX i hi) idx
      rw [hPfull_enc1 z i (w i) idx] at hXi
      simpa [bs] using hXi
    rw [Finset.sum_add_distrib] at hsumX
    have hQcoeff : ∑ i ∈ A, (Pfull z i bs.1).coeff bs.2.1 = Q.coeff bs.2.1 := by
      dsimp only [Q]; rw [← Polynomial.lcoeff_apply, map_sum]; rfl
    rw [hQcoeff, hQ_zero, Polynomial.coeff_zero, add_zero] at hsumX
    exact hsumX
  -- Step 7: Prove Security (`ls.isSecure_of_keyShift_max`)!
  have hsec : ls.toSecAggScheme.IsSecure := by
    apply ls.isSecure_of_keyShift_max hTU hUK
    intro A C hA hCT Δw hΔwC hΔwSum
    have hC_mem : C ∈ Coals := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT⟩
    let Astar : Matrix (Target C) (Target C) F := (matC ι cStar C).submatrix id (colsW C hC_mem)
    have hdet0 : Astar.det ≠ 0 := hdetStar C hC_mem
    -- Solve `Astar.mulVec u = target` where `target (i, b, s) = -Δw i.1 (idxEquiv (b, s))`!
    let target : Target C → F := fun ⟨i, b, s⟩ => -Δw i.1 (idxEquiv (b, s))
    let u : Target C → F := Matrix.mulVec Astar⁻¹ target
    have hAu : Matrix.mulVec Astar u = target := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_mulVec]
    -- Lift `u` to `Δz : ∀ e, Fin (r e) → F` supported on `EC C` (summing over preimages of `colsW`)!
    let Δz : ∀ e : ↥H.edges, Fin (r e) → F := fun e h =>
      if he : e ∈ EC C then ∑ t : Target C, if colsW C hC_mem t = ⟨⟨e, he⟩, h⟩ then u t else 0
      else 0
    have hEnc1 : ∀ i : Fin K, ls.enc1 i (Δw i) (fun e => Δz e.1) = 0 := by
      intro i; funext idx
      rw [hPfull_enc1 Δz i (Δw i) idx]
      by_cases hiC : i ∈ C
      · have hw0 : Δw i idx = 0 := congrFun (hΔwC i hiC) idx
        have hP0 : Pfull Δz i (idxEquiv.symm idx).1 = 0 := by
          dsimp only [Pfull]; refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun h _ => ?_
          have hnot : e.1 ∉ EC C := fun hmem => Finset.disjoint_left.mp (Finset.mem_filter.mp hmem).2 e.2 hiC
          simp [Δz, hnot]
        rw [hw0, hP0, Polynomial.coeff_zero, add_zero]; rfl
      · have hiHC : i ∈ Hypergraph.honestUsers C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiC⟩
        let bs := idxEquiv.symm idx
        have hcoeff_eq : (Pfull Δz i bs.1).coeff bs.2.1 = Matrix.mulVec Astar u (⟨i, hiHC⟩, bs.1, bs.2) := by
          dsimp only [Pfull, Astar, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
          rw [← Polynomial.lcoeff_apply, map_sum]
          have hL : ∑ e : {e : ↥H.edges // i ∈ e.1},
              (Polynomial.lcoeff F bs.2.1) (∑ h : Fin (r e.1), Δz e.1 h • polyP i bs.1 e.1 e.2 h) =
              ∑ k : KeyIdx C, (if hi : i ∈ k.1.1.1 then
                (∑ t : Target C, if colsW C hC_mem t = k then u t else 0) *
                (polyP i bs.1 k.1.1 hi k.2).coeff bs.2.1 else 0) := by
            rw [Fintype.sum_sigma]
            trans ∑ e : ↥H.edges, if hi : i ∈ e.1 then
                ∑ h : Fin (r e), Δz e h * (polyP i bs.1 e hi h).coeff bs.2.1 else 0
            · trans ∑ e ∈ Finset.univ.filter (fun e : ↥H.edges => i ∈ e.1),
                  (if hi : i ∈ e.1 then ∑ h : Fin (r e), Δz e h * (polyP i bs.1 e hi h).coeff bs.2.1 else 0)
              · refine Finset.sum_bij (fun e _ => e.1)
                  (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
                  (fun a _ b _ h => Subtype.ext h)
                  (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun e _ => by
                    rw [dif_pos e.2, map_sum]
                    refine Finset.sum_congr rfl fun h _ => by rw [Polynomial.lcoeff_apply, Polynomial.coeff_smul, smul_eq_mul])
              · rw [Finset.sum_subset (Finset.filter_subset _ _)]
                intro e _ hnot; rw [dif_neg (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
            · rw [← Finset.sum_subset (Finset.subset_univ (EC C))]
              · rw [← Finset.sum_coe_sort (EC C)]
                refine Finset.sum_congr rfl fun e _ => ?_
                split_ifs with hi
                · refine Finset.sum_congr rfl fun h _ => by simp [Δz, e.2]
                · simp
              · intro e _ hnotEC
                split_ifs with hi
                · refine Finset.sum_eq_zero fun h _ => by simp [Δz, hnotEC]
                · rfl
          rw [hL]
          have hswap : ∀ k : KeyIdx C, (if hi : i ∈ k.1.1.1 then
              (∑ t : Target C, if colsW C hC_mem t = k then u t else 0) *
              (polyP i bs.1 k.1.1 hi k.2).coeff bs.2.1 else 0) =
              ∑ t : Target C, if colsW C hC_mem t = k then matC ι cStar C (⟨i, hiHC⟩, bs.1, bs.2) k * u t else 0 := by
            rintro ⟨⟨e, he⟩, h⟩
            split_ifs with hi
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
              split_ifs
              · dsimp only [matC, polyP]
                rw [dif_pos hi, ← Polynomial.lcoeff_apply, map_sum, mul_comm]
                congr 1; refine Finset.sum_congr rfl fun α _ => ?_
                rw [Polynomial.lcoeff_apply, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map]
              · simp
            · refine (Finset.sum_eq_zero fun t _ => ?_).symm
              split_ifs
              · dsimp only [matC]; rw [dif_neg hi, zero_mul]
              · rfl
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single (colsW C hC_mem t) (fun k _ hk => if_neg (Ne.symm hk)) (by simp)]
          simp
        rw [hcoeff_eq, hAu]
        dsimp only [target, bs]
        rw [Equiv.apply_symm_apply, add_neg_cancel]; rfl
    refine ⟨Δz, ?_, hEnc1, ?_⟩
    · -- `Δz` vanishes on all colluding edges (`¬Disjoint e.1 C`):
      intro e he; funext h
      have hnot : e ∉ EC C := fun hmem => he (Finset.mem_filter.mp hmem).2
      simp [Δz, hnot]
    · -- `enc2 A hA k hk (Δw k) Δz = 0` for all `k ∈ A`!
      intro k hk; funext b
      rw [hPfull_enc2 A hA k hk (Δw k) Δz b]
      let Q : F[X] := ∑ i ∈ A, Pfull Δz i b
      have hQ_memW : Q ∈ radoW aF U C := by
        refine ⟨Submodule.sum_mem _ fun i _ => hPfull_deg Δz i b, fun c hc => ?_⟩
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [Pfull]; rw [map_sum]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [map_sum]; refine Finset.sum_eq_zero fun h _ => ?_
        by_cases heEC : e.1 ∈ EC C
        · have hc_not : c ∉ e.1.1 := fun hce => Finset.disjoint_left.mp (Finset.mem_filter.mp heEC).2 hce hc
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, hpolyP_vanish _ _ _ _ _ c hc_not, mul_zero]
        · simp [Δz, heEC]
      have hQ_mod0 : radoWModEquiv aF haF C hCT hTU ⟨Q, hQ_memW⟩ = 0 := by
        funext s
        change Q.coeff s.1 = 0
        rw [← Polynomial.lcoeff_apply, map_sum]
        have hterm : ∀ i ∈ A, (Polynomial.lcoeff F s.1) (Pfull Δz i b) = -Δw i (idxEquiv (b, s)) := by
          intro i _
          have h1 := congrFun (hEnc1 i) (idxEquiv (b, s))
          rw [hPfull_enc1 Δz i (Δw i) (idxEquiv (b, s)), Equiv.symm_apply_apply] at h1
          exact eq_neg_of_add_eq_zero_right h1
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
        have hsum_A : ∑ i ∈ A, Δw i (idxEquiv (b, s)) = ∑ i ∈ A \ C, Δw i (idxEquiv (b, s)) := by
          rw [← Finset.sum_subset Finset.sdiff_subset]
          intro i hiA hiNot
          have hiC : i ∈ C := by by_contra h; exact hiNot (Finset.mem_sdiff.mpr ⟨hiA, h⟩)
          exact congrFun (hΔwC i hiC) _
        rw [hsum_A, hΔwSum (idxEquiv (b, s)), neg_zero]
      have hQ0 : Q = 0 := congrArg Subtype.val ((radoWModEquiv aF haF C hCT hTU).injective (hQ_mod0.trans (map_zero _).symm))
      have hev : ∑ i ∈ A, (Pfull Δz i b).eval (aF k : F) = Q.eval (aF k : F) := by
        dsimp only [Q]; rw [← Polynomial.coe_evalRingHom, map_sum]
      rw [hev, hQ0, Polynomial.eval_zero]; rfl
  -- Step 8: Package rates!
  refine ⟨F, inferInstance, inferInstance, inferInstance, t, ht1, ls, hcard_eq_F, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ⟨hdec, hsec⟩, ?_⟩
  apply ls.achievesRates_of_valid ⟨hdec, hsec⟩
  · intro k; dsimp only [ls]; rw [div_self (by positivity)]
  · intro A hA k hk
    exact le_of_eq (by
      dsimp only [ls, d]
      have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hd_posR : (0 : ℝ) < ((U - T : ℕ) : ℝ) := by exact_mod_cast hd_pos
      push_cast; field_simp [ne_of_gt hB_posR, ne_of_gt hd_posR])
  · intro e; dsimp only [ls]
    have hBd_pos : (0 : ℝ) < ((B * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hB_pos hd_pos
    rw [hr e, mul_div_cancel_left₀ _ (ne_of_gt hBd_pos)]

end RadoAchievability

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
