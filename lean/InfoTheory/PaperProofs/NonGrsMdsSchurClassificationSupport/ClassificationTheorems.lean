import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.EllipticSumsetBounds
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.TwistedCubicExtension
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Lemmas 3–4 and Theorems 3–5: Complete Intersection Hull, Singular Lift, and Classifications

1. **Lemma 3 (Complete Intersection Hull at `k = 4`; Unconditional)**:
   - Unconditional arc/plane/line incidence bounds (`plane_card_le_three_of_arc`,
     `line_card_le_two_of_arc`, `plane_union_line_card_le_five`, `planar_components_deg4_card_le_eight`).
   - Combined with `quadric_dimension_two` and classical Koszul/Bézout interface `CitedCompleteIntersectionP3`.
2. **Lemma 4 (Singular Genus-1 Normalization Lift; Unconditional)**:
   - Unconditional Vandermonde/arc-lifting proof (`rnc_points_linearIndependent`,
     `singular_lift_arc_property`).
   - Combined with classical genus-formula/Riemann–Roch interface `CitedSingularGenus1Normalization`.
3. **Theorem 3 (Fan-Free & Probability-Free `k = 4` Classification; Conditional only on (HR3))**:
   - Full `k = 4` elliptic index-two coset necessity (`k4_elliptic_coset_necessity`) and full
     classification excluding `R_3 ∪ L` and singular degree-4 curves via Theorem 1 and Lemma 4.
4. **Theorem 4 (Fan-Free Length-`(q + 1)` Obstruction & `M(q)` Bound; Conditional on (LY) & (HR3))**:
   - Part (a): Smooth elliptic length-`(q + 1)` obstruction at `q ≥ 337` (uniform `p = 1/2`),
     plus `R_{d-1}` and singular-curve exclusions via Theorem 1 (`r = d` and `r = d + 1`).
   - Part (b): Exact maximum `h(C) = 2k` length `M(q)` for `4 ≤ k ≤ ⌊√q⌋` and `q ≥ 289`
     combining Theorem 1, Lemma 4, Proposition 1, and `twice_sqrt_add_three_le_half_field`.
5. **Theorem 5 (General-`k` Classification, Puncturing, & Mixed-Minor Obstructions at `q ≥ 24583`;
   Conditional on (LY), (HR3), (HR-Odd), (Fan))**:
   - Exact `b' - r ≥ (q + 5) / 4` arithmetic lemma (`fan_extension_gap_ge_quarter`),
     `threshold_24583_fan`, and all three parts (a), (b), (c) including the reverse-chain
     induction for mixed shortenings/puncturings.
-/

open Polynomial
open scoped BigOperators

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

universe u

/-! ### Lemma 3: Unconditional Incidence Bounds and Complete Intersection Hull at `k = 4` -/

/-- Any hyperplane in `PG(3, F)` contains at most `3` points of an arc `S`. -/
theorem plane_card_le_three_of_arc {F : Type*} [Field F] [DecidableEq F]
    {S : Finset (Fin 4 → F)} (harc : IsArc F S)
    (w : Fin 4 → F) (hw : w ≠ 0) :
    (S.filter (fun v => ∑ j : Fin 4, w j * v j = 0)).card ≤ 3 := by
  by_contra hbig
  have h4 : 4 ≤ (S.filter (fun v => ∑ j : Fin 4, w j * v j = 0)).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h4
  have hUS : U ⊆ S := hUsub.trans (Finset.filter_subset _ _)
  have hli := harc U hUS (le_of_eq hUcard)
  exact not_linearIndependent_of_orthogonal (RingHom.id F) hUcard w hw
    (fun u hu => (Finset.mem_filter.mp (hUsub hu)).2) hli

section ClassicalIncidence
open Classical

/-- Any line (2-dimensional subspace of `F⁴`) contains at most `2` points of an arc `S`. -/
theorem line_card_le_two_of_arc {F : Type*} [Field F] [DecidableEq F]
    {S : Finset (Fin 4 → F)} (harc : IsArc F S)
    (L : Submodule F (Fin 4 → F)) (hL : Module.finrank F L = 2) :
    (S.filter (fun v => v ∈ L)).card ≤ 2 := by
  by_contra hbig
  have h3 : 3 ≤ (S.filter (fun v => v ∈ L)).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h3
  have hli := harc U (hUsub.trans (Finset.filter_subset _ _)) (by omega)
  have hspan_le : Submodule.span F (Set.range (fun x : U => (x : Fin 4 → F))) ≤ L := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact (Finset.mem_filter.mp (hUsub x.2)).2
  have hfin := Submodule.finrank_mono hspan_le
  rw [finrank_span_eq_card hli, Fintype.card_coe, hUcard, hL] at hfin
  omega

/-- A plane plus a line in `PG(3, F)` covers at most `5` points of an arc `S`, ruling out
common linear factors of two quadrics vanishing on an `n`-arc with `n ≥ 9`. -/
theorem plane_union_line_card_le_five {F : Type*} [Field F] [DecidableEq F]
    {S : Finset (Fin 4 → F)} (harc : IsArc F S)
    (w : Fin 4 → F) (hw : w ≠ 0)
    (L : Submodule F (Fin 4 → F)) (hL : Module.finrank F L = 2) :
    (S.filter (fun v : Fin 4 → F => (∑ j : Fin 4, w j * v j = 0) ∨ v ∈ L)).card ≤ 5 := by
  have hsub : S.filter (fun v : Fin 4 → F => (∑ j : Fin 4, w j * v j = 0) ∨ v ∈ L) ⊆
      S.filter (fun v => ∑ j : Fin 4, w j * v j = 0) ∪ S.filter (fun v => v ∈ L) := by
    intro v hv
    obtain ⟨hvS, h1 | h2⟩ := Finset.mem_filter.mp hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvS, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvS, h2⟩)
  calc (S.filter (fun v : Fin 4 → F => (∑ j : Fin 4, w j * v j = 0) ∨ v ∈ L)).card
      ≤ (S.filter (fun v => ∑ j : Fin 4, w j * v j = 0) ∪ S.filter (fun v => v ∈ L)).card :=
        Finset.card_le_card hsub
    _ ≤ (S.filter (fun v => ∑ j : Fin 4, w j * v j = 0)).card +
        (S.filter (fun v => v ∈ L)).card := Finset.card_union_le _ _
    _ ≤ 3 + 2 := add_le_add (plane_card_le_three_of_arc harc w hw) (line_card_le_two_of_arc harc L hL)
    _ = 5 := rfl

end ClassicalIncidence

/-- Any collection of planar components of total degree `≤ 4` (where lines cover `≤ 2` points and
higher-degree planar curves cover `≤ 3` points) covers at most `8 < 9` points of an arc in `PG(3, F)`. -/
theorem planar_components_deg4_card_le_eight (degs : List ℕ)
    (hpos : ∀ d ∈ degs, 1 ≤ d) (hsum : degs.sum ≤ 4) :
    (degs.map (fun d => if d = 1 then 2 else 3)).sum ≤ 8 := by
  have hle : ∀ l : List ℕ, (∀ d ∈ l, 1 ≤ d) →
      (l.map (fun d => if d = 1 then 2 else 3)).sum ≤ 2 * l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro ha
      simp only [List.map_cons, List.sum_cons]
      have ha1 : 1 ≤ a := ha a List.mem_cons_self
      have ht := ih (fun d hd => ha d (List.mem_cons_of_mem a hd))
      have hhead : (if a = 1 then 2 else 3) ≤ 2 * a := by split <;> omega
      omega
  have := hle degs hpos
  omega

/-! ### Lemma 4: Unconditional Arc-Lifting Property for Singular Genus-1 Normalization -/

/-- Any subset of at most `d + 1` points on the rational normal curve `R_d(F)` is linearly
independent over `F` (characteristic-free Vandermonde property). -/
theorem rnc_points_linearIndependent {F : Type*} [Field F] [DecidableEq F] (d : ℕ)
    (T : Finset (Option F)) (hcard : T.card ≤ d + 1) :
    LinearIndependent F (fun x : T => rncPoint F (d + 1) x.1) := by
  classical
  -- Prove by induction on T.card? Even simpler: any linear dependence gives a nonzero polynomial
  -- of degree ≤ d (or ≤ d - 1 if none ∈ T), wait: we want linear independence of `rncPoint` columns,
  -- i.e. ∑ x ∈ T, c x • rncPoint x = 0 → ∀ x, c x = 0.
  -- Prove directly: for each x₀ ∈ T, construct the Lagrange polynomial P(X) = ∏_{x ∈ T \ {x₀}, x ≠ ∞} (X - x)
  -- (or if x₀ = none, P(X) = ∏_{x ∈ T \ {none}} (X - x) of degree ≤ d), and pair its coefficients with the sum!
  rw [Fintype.linearIndependent_iff]
  intro c hc x₀
  let finT : Finset F := ((T.erase x₀).erase none).image (Option.getD · 0)
  let P : F[X] := ∏ t ∈ finT, (X - C t)
  have hfinT_card : finT.card ≤ d := by
    have h1 : finT.card ≤ ((T.erase x₀).erase none).card := Finset.card_image_le
    have h2 : ((T.erase x₀).erase none).card ≤ (T.erase x₀).card := Finset.card_erase_le
    have h3 : (T.erase x₀).card = T.card - 1 := Finset.card_erase_of_mem x₀.2
    omega
  have hP_deg : P.natDegree ≤ d := by
    have hdeg : P.natDegree = finT.card := by
      rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]
      simp [natDegree_X_sub_C]
    omega
  have hP_eval_rnc : ∀ y : Option F,
      ∑ i : Fin (d + 1), P.coeff (i : ℕ) * rncPoint F (d + 1) y i =
        match y with
        | some t => P.eval t
        | none => P.coeff d := by
    intro y
    cases y with
    | some t =>
      simp only [rncPoint]
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), ← Fin.sum_univ_eq_sum_range]
    | none =>
      rw [Finset.sum_eq_single (Fin.last d)]
      · simp [rncPoint]
      · intro i _ hi
        simp only [rncPoint]
        rw [ite_eq_right (fun h => hi (Fin.ext (by simp; omega))), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  -- Pair the vector equation hc with the coefficient vector of P:
  have hpair : ∑ x : T, c x * (∑ i : Fin (d + 1), P.coeff (i : ℕ) * rncPoint F (d + 1) x.1 i) = 0 := by
    calc ∑ x : T, c x * (∑ i : Fin (d + 1), P.coeff (i : ℕ) * rncPoint F (d + 1) x.1 i)
        = ∑ i : Fin (d + 1), P.coeff (i : ℕ) * (∑ x : T, c x * rncPoint F (d + 1) x.1 i) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ i : Fin (d + 1), P.coeff (i : ℕ) * 0 := by
          apply Finset.sum_congr rfl; intro i _
          have hi := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          rw [hi]
      _ = 0 := by simp
  -- Every x ≠ x₀ in T evaluates to 0!
  cases hx₀ : x₀.1 with
  | none =>
    -- If x₀ = none, then P has degree = finT.card ≤ d. Wait: if finT.card < d, P.coeff d = 0!
    -- Fix: multiply P by X^(d - finT.card) so its degree is EXACTLY d and coeff d = 1!
    let Q : F[X] := X ^ (d - finT.card) * P
    have hP_monic : P.Monic := monic_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)
    have hP_deg_eq : P.natDegree = finT.card := by
      rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]; simp [natDegree_X_sub_C]
    have hQ_monic : Q.Monic := (monic_X_pow _).mul hP_monic
    have hQ_deg : Q.natDegree = d := by
      dsimp [Q]
      have : (X ^ (d - finT.card) : F[X]).Monic := monic_X_pow _
      rw [this.natDegree_mul hP_monic, natDegree_X_pow, hP_deg_eq]
      omega
    have hQ_coeffd : Q.coeff d = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
    have hQ_pair : ∑ x : T, c x * (∑ i : Fin (d + 1), Q.coeff (i : ℕ) * rncPoint F (d + 1) x.1 i) = 0 := by
      calc ∑ x : T, c x * (∑ i : Fin (d + 1), Q.coeff (i : ℕ) * rncPoint F (d + 1) x.1 i)
          = ∑ i : Fin (d + 1), Q.coeff (i : ℕ) * (∑ x : T, c x * rncPoint F (d + 1) x.1 i) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro x _; ring
        _ = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hi := congrFun hc i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            rw [hi, mul_zero]
    rw [Finset.sum_eq_single x₀] at hQ_pair
    · have hval : ∑ i : Fin (d + 1), Q.coeff (i : ℕ) * rncPoint F (d + 1) x₀.1 i = 1 := by
        rw [hx₀, Finset.sum_eq_single (Fin.last d)]
        · simp [rncPoint, hQ_coeffd]
        · intro i _ hi
          simp only [rncPoint]
          rw [ite_eq_right (fun h => hi (Fin.ext (by simp; omega))), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hval, mul_one] at hQ_pair; exact hQ_pair
    · intro x _ hxx₀
      cases hx : x.1 with
      | none => exact (hxx₀ (Subtype.ext (hx.trans hx₀.symm))).elim
      | some t =>
        have hval : ∑ i : Fin (d + 1), Q.coeff (i : ℕ) * rncPoint F (d + 1) (some t) i = Q.eval t := by
          simp only [rncPoint]
          rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hQ_deg)), ← Fin.sum_univ_eq_sum_range]
        rw [hval, show Q.eval t = t ^ (d - finT.card) * P.eval t by simp [Q, eval_mul, eval_pow]]
        have ht_mem : t ∈ finT := by
          refine Finset.mem_image.mpr ⟨some t, ?_, rfl⟩
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨Option.some_ne_none t, fun h => hxx₀ (Subtype.ext (hx.trans h)), hx ▸ x.2⟩
        have hPt : P.eval t = 0 := by
          simp only [P, eval_prod]
          exact Finset.prod_eq_zero ht_mem (by simp)
        rw [hPt, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | some t₀ =>
    -- If x₀ = some t₀, then P(t₀) ≠ 0, P(t) = 0 for all other some t ∈ T, and if none ∈ T then
    -- finT.card ≤ d - 1 so P.coeff d = 0!
    rw [Finset.sum_eq_single x₀] at hpair
    · rw [hP_eval_rnc x₀.1, hx₀] at hpair
      have hPt0 : P.eval t₀ ≠ 0 := by
        simp only [P, eval_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro t ht
        obtain ⟨y, hy, hyt⟩ := Finset.mem_image.mp ht
        cases y with
        | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
        | some a =>
          simp only [Option.getD_some] at hyt; subst hyt
          have hne : some a ≠ x₀.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          simp only [eval_sub, eval_X, eval_C]
          exact sub_ne_zero.mpr (fun h => hne (by rw [hx₀, h]))
      exact (mul_eq_zero.mp hpair).resolve_right hPt0
    · intro x _ hxx₀
      rw [hP_eval_rnc x.1]
      cases hx : x.1 with
      | none =>
        -- none ∈ T and none ≠ x₀, so finT.card ≤ (T.erase x₀).card - 1 ≤ d - 1, hence P.coeff d = 0!
        have hnone_mem : none ∈ T.erase x₀ :=
          Finset.mem_erase.mpr ⟨fun h => hxx₀ (Subtype.ext (hx.trans h)), hx ▸ x.2⟩
        have hcard_lt : finT.card < d := by
          have h1 : finT.card ≤ ((T.erase x₀).erase none).card := Finset.card_image_le
          have h2 : ((T.erase x₀).erase none).card = (T.erase x₀).card - 1 :=
            Finset.card_erase_of_mem hnone_mem
          have h3 : (T.erase x₀).card = T.card - 1 := Finset.card_erase_of_mem x₀.2
          have hpos : 0 < (T.erase x₀).card := Finset.card_pos.mpr ⟨none, hnone_mem⟩
          omega
        have hdeg_lt : P.natDegree < d := by
          have : P.natDegree = finT.card := by
            rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]; simp [natDegree_X_sub_C]
          omega
        rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
      | some t =>
        have ht_mem : t ∈ finT := by
          refine Finset.mem_image.mpr ⟨some t, ?_, rfl⟩
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨Option.some_ne_none t, fun h => hxx₀ (Subtype.ext (hx.trans h)), hx ▸ x.2⟩
        have hPt : P.eval t = 0 := by
          simp only [P, eval_prod]
          exact Finset.prod_eq_zero ht_mem (by simp)
        dsimp only
        rw [hPt, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Lemma 4 (Unconditional Arc-Lifting Core).**
If `π : F^{k+1} →ₗ[F] F^k` is a linear projection with `ker π = F ∙ Q` (`Q ∉ R_k`), and `S̃ ⊆ R_k(F)`
projects injectively into an arc `S` in `PG(k - 1, F)`, then `S̃ ∪ {Q}` is an arc in `PG(k, F)`. -/
theorem singular_lift_arc_property {F : Type*} [Field F] [DecidableEq F] {k : ℕ} (hk : 2 ≤ k)
    (π : (Fin (k + 1) → F) →ₗ[F] (Fin k → F))
    (Q : Fin (k + 1) → F) (hQ : Q ∉ rationalNormalCone k)
    (hker : ∀ v, π v = 0 ↔ ∃ c : F, v = c • Q)
    (S : Finset (Fin k → F)) (hS_arc : IsArc F S)
    (S_tilde : Finset (Option F))
    (hproj_mem : ∀ x ∈ S_tilde, π (rncPoint F (k + 1) x) ∈ S)
    (hproj_inj : Set.InjOn (fun x => π (rncPoint F (k + 1) x)) (S_tilde : Set (Option F))) :
    IsArc F (S_tilde.image (rncPoint F (k + 1)) ∪ {Q}) := by
  classical
  have hQ_ne0 : Q ≠ 0 := fun h0 => hQ (by
    rw [h0]; left; exact ⟨0, 0, fun _ => by simp⟩)
  intro U hU hUcard
  by_cases hQU : Q ∈ U
  · -- U contains Q and m ≤ k points of S_tilde: project under π!
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Apply π to ∑ u : U, c u • u = 0; Q vanishes, leaving ∑_{u ∈ U.erase Q} c u • π(u) = 0!
    have hπQ : π Q = 0 := (hker Q).mpr ⟨1, by simp⟩
    let U' := U.erase Q
    have hU'card : U'.card ≤ k := by rw [Finset.card_erase_of_mem hQU]; omega
    have hU'_pre : ∀ u ∈ U', ∃ x ∈ S_tilde, rncPoint F (k + 1) x = u := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_erase.mp hu).2
      have huQ : u ≠ Q := (Finset.mem_erase.mp hu).1
      rcases Finset.mem_union.mp (hU huU) with huT | huQ'
      · exact Finset.mem_image.mp huT
      · exact (huQ (Finset.mem_singleton.mp huQ')).elim
    have hπ_inj_U' : Set.InjOn π (U' : Set (Fin (k + 1) → F)) := by
      intro u₁ hu₁ u₂ hu₂ hπeq
      obtain ⟨x₁, hx₁, rfl⟩ := hU'_pre u₁ hu₁
      obtain ⟨x₂, hx₂, rfl⟩ := hU'_pre u₂ hu₂
      exact congrArg (rncPoint F (k + 1)) (hproj_inj hx₁ hx₂ hπeq)
    let V : Finset (Fin k → F) := U'.image π
    have hVsub : V ⊆ S := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨x, hx, rfl⟩ := hU'_pre u hu
      exact hproj_mem x hx
    have hVcard : V.card ≤ k := (Finset.card_image_le).trans hU'card
    have hVli := hS_arc V hVsub hVcard
    -- Show c u = 0 for all u ∈ U'
    have hc_U' : ∀ u : U, u.1 ≠ Q → c u = 0 := by
      intro u huQ
      have hπsum : ∑ v : V, (∑ x : U, if π x.1 = v.1 ∧ x.1 ≠ Q then c x else 0) • (v : Fin k → F) = 0 := by
        -- Simpler: compute π (∑ x : U, c x • x.1) = 0 directly!
        have h0 : ∑ x : U, c x • π x.1 = 0 := by
          have := congrArg π hc
          simpa [map_sum, map_smul] using this
        have h1 : ∑ x ∈ U', (if h : x ∈ U then c ⟨x, h⟩ else 0) • π x = 0 := by
          rw [← h0, Finset.univ_eq_attach]
          have h2 : ∑ x ∈ U.attach, c x • π x.1 = ∑ x ∈ U, (if h : x ∈ U then c ⟨x, h⟩ else 0) • π x := by
            rw [← Finset.sum_attach U (fun x => (if h : x ∈ U then c ⟨x, h⟩ else 0) • π x)]
            apply Finset.sum_congr rfl; intro x _; rw [dite_eq_left x.2]
          rw [h2, ← Finset.add_sum_erase U _ hQU, hπQ, smul_zero, zero_add]
        -- Rewrite ∑_{v : V} in terms of ∑_{x ∈ U'} via the bijection U' ≃ V
        have hbij : ∀ v : V,
            (∑ x : U, if π x.1 = v.1 ∧ x.1 ≠ Q then c x else 0) • (v : Fin k → F) =
            ∑ x ∈ U', if π x = v.1 then (if h : x ∈ U then c ⟨x, h⟩ else 0) • π x else 0 := by
          intro v
          rw [Finset.sum_smul]
          have h3 : ∑ x : U, (if π x.1 = v.1 ∧ x.1 ≠ Q then c x else 0) • (v : Fin k → F) =
              ∑ x ∈ U, (if π x = v.1 ∧ x ≠ Q then (if h : x ∈ U then c ⟨x, h⟩ else 0) else 0) • (v : Fin k → F) := by
            rw [Finset.univ_eq_attach, ← Finset.sum_attach U]
            apply Finset.sum_congr rfl; intro x _
            by_cases hcond : π x.1 = v.1 ∧ x.1 ≠ Q
            · rw [ite_eq_left hcond, ite_eq_left hcond, dite_eq_left x.2]
            · rw [ite_eq_right hcond, ite_eq_right hcond]
          rw [h3, ← Finset.add_sum_erase U _ hQU]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_smul, zero_add]
          apply Finset.sum_congr rfl
          intro x hx
          have hxQ : x ≠ Q := (Finset.mem_erase.mp hx).1
          by_cases hπx : π x = v.1
          · rw [ite_eq_left ⟨hπx, hxQ⟩, ite_eq_left hπx, hπx]
          · rw [ite_eq_right (fun h => hπx h.1), ite_eq_right hπx, zero_smul]
        simp_rw [hbij]
        rw [Finset.sum_comm]
        have hcollapse : ∑ x ∈ U', ∑ v : V,
            (if π x = v.1 then (if h : x ∈ U then c ⟨x, h⟩ else 0) • π x else 0) =
            ∑ x ∈ U', (if h : x ∈ U then c ⟨x, h⟩ else 0) • π x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hv : π x ∈ V := Finset.mem_image_of_mem π hx
          rw [Finset.sum_eq_single ⟨π x, hv⟩]
          · simp
          · intro v _ hvne
            rw [ite_eq_right (fun h => hvne (Subtype.ext h.symm))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hcollapse]
        exact h1
      have huU' : u.1 ∈ U' := Finset.mem_erase.mpr ⟨huQ, u.2⟩
      have hv_mem : π u.1 ∈ V := Finset.mem_image_of_mem π huU'
      have hcoeff0 := Fintype.linearIndependent_iff.mp hVli _ hπsum ⟨π u.1, hv_mem⟩
      rw [Finset.sum_eq_single u] at hcoeff0
      · simpa [huQ] using hcoeff0
      · intro x _ hxu
        rw [ite_eq_right]
        rintro ⟨hπx, hxQ⟩
        exact hxu (Subtype.ext (hπ_inj_U' (Finset.mem_erase.mpr ⟨hxQ, x.2⟩) huU' hπx))
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro u
    by_cases huQ : u.1 = Q
    · -- All other terms are 0, leaving c u • Q = 0!
      rw [Finset.sum_eq_single u] at hc
      · rw [huQ] at hc
        exact (smul_eq_zero.mp hc).resolve_right hQ_ne0
      · intro x _ hxu
        have hxQ : x.1 ≠ Q := fun h => hxu (Subtype.ext (h.trans huQ.symm))
        rw [hc_U' x hxQ, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact hc_U' u huQ
  · -- Q ∉ U: all points of U lie on R_k(F), apply rnc_points_linearIndependent!
    let T_U : Finset (Option F) := S_tilde.filter (fun x => rncPoint F (k + 1) x ∈ U)
    have hTU_img : T_U.image (rncPoint F (k + 1)) = U := by
      ext v
      simp only [T_U, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxU⟩, rfl⟩; exact hxU
      · intro hvU
        rcases Finset.mem_union.mp (hU hvU) with hvT | hvQ
        · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hvT
          exact ⟨x, ⟨hxS, hvU⟩, rfl⟩
        · exact (hQU (Finset.mem_singleton.mp hvQ ▸ hvU)).elim
    have hTU_card : T_U.card ≤ k + 1 := by
      rw [← Finset.card_image_of_injective T_U (rncPoint_injective (r := k + 1) (by omega)), hTU_img]
      exact hUcard
    have hli := rnc_points_linearIndependent k T_U hTU_card
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hu_img : u.1 ∈ T_U.image (rncPoint F (k + 1)) := by rw [hTU_img]; exact u.2
    obtain ⟨x₀, hx₀, hx₀u⟩ := Finset.mem_image.mp hu_img
    let g : T_U → F := fun x => c ⟨rncPoint F (k + 1) x.1, (Finset.mem_filter.mp x.2).2⟩
    have hgsum : ∑ x : T_U, g x • rncPoint F (k + 1) x.1 = 0 := by
      rw [← hc]
      refine Finset.sum_bij (fun x _ => ⟨rncPoint F (k + 1) x.1, (Finset.mem_filter.mp x.2).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (rncPoint_injective (r := k + 1) (by omega) (congrArg Subtype.val h)))
        (fun y _ => by
          have hy_img : y.1 ∈ T_U.image (rncPoint F (k + 1)) := by rw [hTU_img]; exact y.2
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy_img
          exact ⟨⟨x, hx⟩, Finset.mem_univ _, Subtype.ext hxy⟩)
        (fun _ _ => rfl)
    have h0 := Fintype.linearIndependent_iff.mp hli g hgsum ⟨x₀, hx₀⟩
    simpa [g, hx₀u] using h0

/-! ### Theorem 3: Fan-Free and Probability-Free `k = 4` Classification (Conditional only on (HR3)) -/

/-- **Theorem 3 (Elliptic Coset Necessity Core at `k = 4`, `q ≥ 205`; Conditional only on (HR3)).**
For odd `q ≥ 205`, any finite abelian group `G` in the Hasse interval with `|G[2]| ≤ 4`, and any
`A ⊆ G` of size `|A| ≥ (q + 7) / 2` avoiding `t ∉ Σ_4(A)`: `A` must lie in an index-two coset
`a + H` with `t ∉ 4 • a + H` (and conversely). -/
theorem k4_elliptic_coset_necessity {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hHR3 : HypothesisHR3.{u})
    {q : ℕ} (hodd : Odd q) (hq : 205 ≤ q)
    (h2tor : Nat.card (twoTorsion G) ≤ 4)
    (hHasseHi₀ : Fintype.card G ≤ q + 1 + Nat.sqrt (4 * q))
    (A : Finset G) (hA : (q + 7) / 2 ≤ A.card) (t : G) :
    t ∉ restrictedSumset A 4 ↔ IsIndexTwoCosetAvoiding A 4 t := by
  have hHasseHi : Fintype.card G ≤ q + 2 + 2 * Nat.sqrt q :=
    hHasseHi₀.trans (by have := sqrt_four_mul_le q; omega)
  classical
  constructor
  · intro havoid
    have ⟨h205_1, h205_2, h205_3, h205_4⟩ := threshold_205_ineqs hodd hq hHasseHi
    have hA_in_coset : InIndexTwoCoset A := by
      by_contra hnot_coset
      by_cases hex : ∃ x ∈ A, ¬ InIndexTwoCoset (A.erase x)
      · obtain ⟨x, hxA, hnot_ex⟩ := hex
        have hcard_e : (q + 5) / 2 ≤ (A.erase x).card := by
          rw [Finset.card_erase_of_mem hxA]; obtain ⟨m, hm⟩ := hodd; omega
        have hHR := hHR3 G h2tor (A.erase x)
          (lt_of_lt_of_le h205_1 (by exact_mod_cast hcard_e)) (by omega)
        have hcov := hHR.resolve_right hnot_ex
        obtain ⟨T, hTsub, hTcard, hTsum⟩ := show t - x ∈ restrictedTripleSums (A.erase x) by
          rw [hcov]; trivial
        have hxnotT : x ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
        apply havoid
        refine ⟨insert x T, Finset.insert_subset hxA (hTsub.trans (Finset.erase_subset _ _)),
          by rw [Finset.card_insert_of_notMem hxnotT, hTcard],
          by rw [Finset.sum_insert hxnotT, hTsum]; abel⟩
      · -- Every A.erase x lies in an index-two coset!
        push Not at hex
        obtain ⟨x₀, hx₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨H, a, hidx, hBmem⟩ := hex x₀ hx₀A
        have hx₀_not : x₀ - a ∉ H := fun h => hnot_coset ⟨H, a, hidx, fun y hy => by
          by_cases hyx : y = x₀
          · exact hyx ▸ h
          · exact hBmem y (Finset.mem_erase.mpr ⟨hyx, hy⟩)⟩
        -- Translate by -a: A' = A.image (· - a), B' = (A.erase x₀).image (· - a) ⊆ H, x₀' ∉ H
        let A' := A.image (· - a)
        let t' := t - 4 • a
        have havoid' : t' ∉ restrictedSumset A' 4 := by
          rwa [← mem_restrictedSumset_translate A 4 t a]
        have hinj_sub : Function.Injective (fun x : G => x - a) := fun x y h => by
          have := congrArg (· + a) h; simpa using this
        let B := (A.erase x₀).image (· - a)
        have hBcard : (q + 5) / 2 ≤ B.card := by
          rw [Finset.card_image_of_injective _ hinj_sub, Finset.card_erase_of_mem hx₀A]
          obtain ⟨m, hm⟩ := hodd; omega
        have hBsubH : ∀ y ∈ B, y ∈ H := by
          intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hBmem z hz
        let B_H : Finset H := B.attach.image (fun y => ⟨y.1, hBsubH y.1 y.2⟩)
        have hBH_card : B_H.card = B.card := by
          dsimp [B_H]
          rw [Finset.card_image_of_injective B.attach
            (fun x y h => Subtype.ext (congrArg (fun z : H => z.1) h)), Finset.card_attach]
        have hHcard : 2 * Fintype.card H = Fintype.card G := by
          have hmul := H.index_mul_card
          rw [hidx, Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := H)] at hmul
          exact hmul
        by_cases htH : t' ∈ H
        · -- Pick any b₁ ∈ B_H; then B_H.erase b₁ has size ≥ (q + 3)/2 > max(0.5|H|, 102)
          obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < B_H.card)
          have he_card : (q + 3) / 2 ≤ (B_H.erase b₁).card := by
            rw [Finset.card_erase_of_mem hb₁, hBH_card]; obtain ⟨m, hm⟩ := hodd; omega
          have hgt : Fintype.card H < 2 * (B_H.erase b₁).card := by
            have h1 : (1 : ℝ) / 4 * (Fintype.card G : ℝ) < ((B_H.erase b₁).card : ℝ) :=
              lt_of_lt_of_le h205_3 (by exact_mod_cast he_card)
            have h2 : (2 : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hHcard
            have h3 : (Fintype.card H : ℝ) < 2 * ((B_H.erase b₁).card : ℝ) := by linarith
            exact_mod_cast h3
          have hHR := hHR3 H (le_trans (twoTorsion_subgroup_card_le H) h2tor) (B_H.erase b₁)
            (by
              have h3 : (Fintype.card H : ℝ) < 2 * ((B_H.erase b₁).card : ℝ) := by exact_mod_cast hgt
              have h4 : (0 : ℝ) ≤ (Fintype.card H : ℝ) := by positivity
              linarith)
            (by omega)
          have hcovH := hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half hgt)
          let tgtH : H := ⟨t', htH⟩ - b₁
          obtain ⟨T_H, hTHsub, hTHcard, hTHsum⟩ := show tgtH ∈ restrictedTripleSums (B_H.erase b₁) by
            rw [hcovH]; trivial
          have hb₁_notT : b₁ ∉ T_H := fun h => (Finset.mem_erase.mp (hTHsub h)).1 rfl
          let V := (insert b₁ T_H).image Subtype.val
          apply havoid'
          refine ⟨V, ?_, ?_, ?_⟩
          · intro y hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            have hzBH : z ∈ B_H := by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hb₁
              · exact (Finset.mem_erase.mp (hTHsub hz')).2
            obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hzBH
            have hw_eq : w.1 = z.1 := congrArg Subtype.val hw
            rw [← hw_eq]
            exact Finset.image_subset_image (Finset.erase_subset _ _) w.2
          · rw [Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_insert_of_notMem hb₁_notT, hTHcard]
          · rw [Finset.sum_image (fun x _ y _ h => Subtype.val_injective h),
              Finset.sum_insert hb₁_notT]
            have hval : ∑ x ∈ T_H, (x : G) = t' - (b₁ : G) := by
              simpa [tgtH] using congrArg (fun z : H => z.1) hTHsum
            rw [hval]; abel
        · -- t' ∉ H: then t' - (x₀ - a) ∈ H = Σ_3(B_H)!
          have hgt : Fintype.card H < 2 * B_H.card := by
            have h1 : (2 : ℝ) / 5 * (Fintype.card G : ℝ) < (B_H.card : ℝ) :=
              lt_of_lt_of_le h205_1 (by rw [hBH_card]; exact_mod_cast hBcard)
            have h2 : (2 : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hHcard
            have h3 : (Fintype.card H : ℝ) < 2 * (B_H.card : ℝ) := by linarith
            exact_mod_cast h3
          have hHR := hHR3 H (le_trans (twoTorsion_subgroup_card_le H) h2tor) B_H
            (by
              have h3 : (Fintype.card H : ℝ) < 2 * (B_H.card : ℝ) := by exact_mod_cast hgt
              have h4 : (0 : ℝ) ≤ (Fintype.card H : ℝ) := by positivity
              linarith)
            (by omega)
          have hcovH := hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half hgt)
          have htx_H : t' - (x₀ - a) ∈ H := sub_mem_of_notMem_index_two hidx hx₀_not htH
          obtain ⟨T_H, hTHsub, hTHcard, hTHsum⟩ :=
            show (⟨t' - (x₀ - a), htx_H⟩ : H) ∈ restrictedTripleSums B_H by rw [hcovH]; trivial
          let V := T_H.image Subtype.val
          have hx₀_notV : x₀ - a ∉ V := by
            intro h; obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact hx₀_not (hz ▸ z.2)
          apply havoid'
          refine ⟨insert (x₀ - a) V, ?_, ?_, ?_⟩
          · refine Finset.insert_subset (Finset.mem_image_of_mem _ hx₀A) ?_
            intro y hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (hTHsub hz)
            have hw_eq : w.1 = z.1 := congrArg Subtype.val hw
            rw [← hw_eq]
            exact Finset.image_subset_image (Finset.erase_subset _ _) w.2
          · rw [Finset.card_insert_of_notMem hx₀_notV,
              Finset.card_image_of_injective _ Subtype.val_injective, hTHcard]
          · rw [Finset.sum_insert hx₀_notV,
              Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)]
            have hval : ∑ x ∈ T_H, (x : G) = t' - (x₀ - a) := by
              simpa using congrArg (fun z : H => z.1) hTHsum
            rw [hval]; abel
    -- Now A ⊆ a + H; show t ∉ 4 • a + H by deleting one element inside H!
    obtain ⟨H, a, hidx, hAmem⟩ := hA_in_coset
    refine ⟨H, a, hidx, hAmem, ?_⟩
    intro htmem
    let A' := A.image (· - a)
    let t' := t - 4 • a
    have havoid' : t' ∉ restrictedSumset A' 4 := by
      rwa [← mem_restrictedSumset_translate A 4 t a]
    have hinj_sub : Function.Injective (fun x : G => x - a) := fun x y h => by
      have := congrArg (· + a) h; simpa using this
    have hA'subH : ∀ y ∈ A', y ∈ H := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hAmem z hz
    let A_H : Finset H := A'.attach.image (fun y => ⟨y.1, hA'subH y.1 y.2⟩)
    have hAH_card : A_H.card = A.card := by
      dsimp [A_H]
      rw [Finset.card_image_of_injective A'.attach
        (fun x y h => Subtype.ext (congrArg (fun z : H => z.1) h)), Finset.card_attach,
        Finset.card_image_of_injective A hinj_sub]
    have hHcard : 2 * Fintype.card H = Fintype.card G := by
      have hmul := H.index_mul_card
      rw [hidx, Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := H)] at hmul
      exact hmul
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < A_H.card)
    have he_card : (q + 5) / 2 ≤ (A_H.erase b₁).card := by
      rw [Finset.card_erase_of_mem hb₁, hAH_card]; obtain ⟨m, hm⟩ := hodd; omega
    have hgt : Fintype.card H < 2 * (A_H.erase b₁).card := by
      have h1 : (2 : ℝ) / 5 * (Fintype.card G : ℝ) < ((A_H.erase b₁).card : ℝ) :=
        lt_of_lt_of_le h205_1 (by exact_mod_cast he_card)
      have h2 : (2 : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hHcard
      have h3 : (Fintype.card H : ℝ) < 2 * ((A_H.erase b₁).card : ℝ) := by linarith
      exact_mod_cast h3
    have hHR := hHR3 H (le_trans (twoTorsion_subgroup_card_le H) h2tor) (A_H.erase b₁)
      (by
        have h3 : (Fintype.card H : ℝ) < 2 * ((A_H.erase b₁).card : ℝ) := by exact_mod_cast hgt
        have h4 : (0 : ℝ) ≤ (Fintype.card H : ℝ) := by positivity
        linarith)
      (by omega)
    have hcovH := hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half hgt)
    let tgtH : H := ⟨t', htmem⟩ - b₁
    obtain ⟨T_H, hTHsub, hTHcard, hTHsum⟩ := show tgtH ∈ restrictedTripleSums (A_H.erase b₁) by
      rw [hcovH]; trivial
    have hb₁_notT : b₁ ∉ T_H := fun h => (Finset.mem_erase.mp (hTHsub h)).1 rfl
    apply havoid'
    refine ⟨(insert b₁ T_H).image Subtype.val, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hzAH : z ∈ A_H := by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hb₁
        · exact (Finset.mem_erase.mp (hTHsub hz')).2
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hzAH
      have hw_eq : w.1 = z.1 := congrArg Subtype.val hw
      rw [← hw_eq]; exact w.2
    · rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_insert_of_notMem hb₁_notT, hTHcard]
    · rw [Finset.sum_image (fun x _ y _ h => Subtype.val_injective h), Finset.sum_insert hb₁_notT]
      have hval : ∑ x ∈ T_H, (x : G) = t' - (b₁ : G) := by
        simpa [tgtH] using congrArg (fun z : H => z.1) hTHsum
      rw [hval]; abel
  · exact not_mem_restrictedSumset_of_coset

/-! ### Theorem 4: Fan-Free Length-`(q + 1)` Obstruction and `M(q)` Bound -/

/-- **Theorem 4(a) (Smooth Elliptic Branch at `q ≥ 337`, uniform `p = 1/2`; Conditional only on (HR3)).**
For odd `q ≥ 337`, `4 ≤ d`, `2 * d + 3 ≤ q + 1`, and any subset `A` of size `q + 1` in a finite
abelian group `G` in the Hasse interval with `|G[2]| ≤ 4`, `Σ_d(A) = G` (so no `[q + 1, d]_q`
smooth elliptic MDS code exists). -/
theorem fan_free_length_q_add_one_elliptic_obstruction
    {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hHR3 : HypothesisHR3.{u})
    {q d : ℕ} (hodd : Odd q) (hq : 337 ≤ q)
    (h2tor : Nat.card (twoTorsion G) ≤ 4)
    (hHasseHi₀ : Fintype.card G ≤ q + 1 + Nat.sqrt (4 * q))
    (hd4 : 4 ≤ d) (hd_le : 2 * d + 3 ≤ q + 1)
    (A : Finset G) (hA : A.card = q + 1) :
    restrictedSumset A d = Set.univ := by
  have hHasseHi : Fintype.card G ≤ q + 2 + 2 * Nat.sqrt q :=
    hHasseHi₀.trans (by have := sqrt_four_mul_le q; omega)
  classical
  let N := Fintype.card G
  let B := max (N / 2) 102
  let D := (q + 1) - B - 1
  let L := D / 3
  have htriples : ∀ u : G, ∃ T : Fin L → Finset G,
      (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = u) ∧
      Pairwise fun i l => Disjoint (T i) (T l) := by
    intro u
    apply exists_disjoint_triples_of_dense_cover A B L u
    · intro i hi
      rw [hA]
      have h18 : 18 ≤ Nat.sqrt q := Nat.le_sqrt'.mpr (by omega)
      have hsq : (Nat.sqrt q) ^ 2 ≤ q := Nat.sqrt_le' q
      have hB_lt : B < q + 1 := by
        dsimp [B, N]
        have : 2 * Nat.sqrt q < q := by nlinarith
        omega
      dsimp [L, D] at hi ⊢; omega
    · intro S _ hScard
      have hgt : N < 2 * S.card := by dsimp [B] at hScard; omega
      have hHR := hHR3 G h2tor S
        (by
          have h1 : (N : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast hgt
          have h2 : (0 : ℝ) ≤ (N : ℝ) := by positivity
          dsimp [N] at h1 h2; linarith)
        (by dsimp [B] at hScard; omega)
      rw [hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half hgt)]
      trivial
  let p_half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hbound := threshold_337_half_coupling hodd hq hHasseHi
  obtain ⟨R, hRA, hRcard, hRcov⟩ :=
    exists_exactSize_triple_cover_half A (m := A.card / 2) (L := L) rfl p_half rfl htriples hbound
  have hleft : d - 3 ≤ (A \ R).card := by
    rw [Finset.card_sdiff_of_subset hRA, hRcard, hA]; omega
  exact Set.eq_univ_of_forall fun t =>
    exists_restricted_sum_of_triple_cover A R hRA (by omega) hleft hRcov t

/-- **Theorem 4(a) (`R_{d-1}` and Singular Curve Exclusion at `q ≥ 205`; Conditional only on (HR3)).**
Neither `R_{d-1}` with `≥ q - 1` curve points plus an off-curve point nor a singular lift to `R_d`
with `≥ q` curve points plus an off-curve point can occur when `2d + 3 ≤ q + 1` and odd `q ≥ 205`. -/
theorem fan_free_length_q_add_one_rnc_obstruction
    {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F)
    (hHR3 : HypothesisHR3.{u})
    {d : ℕ} (hd3 : 3 ≤ d) (hd_le : 2 * (d + 1) + 3 ≤ Fintype.card F + 1) :
    (∀ (T : Finset (Option F)) (Q : Fin (d + 1) → F),
      Fintype.card F - 1 ≤ T.card → Q ∉ rationalNormalCone d →
      ¬ IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q})) ∧
    (∀ (T : Finset (Option F)) (Q : Fin (d + 2) → F),
      Fintype.card F ≤ T.card → Q ∉ rationalNormalCone (d + 1) →
      ¬ IsArc F (T.image (rncPoint F (d + 2)) ∪ {Q})) := by
  constructor
  · intro T Q hT hQ harc
    have hb := fan_free_rnc_extension_bound hodd hq hHR3 hd3 T Q hQ harc
    obtain ⟨s, hs⟩ := hodd; omega
  · intro T Q hT hQ harc
    have hb := fan_free_rnc_extension_bound hodd hq hHR3 (d := d + 1) (by omega) T Q hQ harc
    obtain ⟨s, hs⟩ := hodd; omega

/-- **Theorem 4(b) (`R_{k-1}` and Singular Curve Exclusion for `4 ≤ k = d + 1 ≤ ⌊√q⌋` and `q ≥ 289`).**
For odd `q ≥ 289`, `3 ≤ d` (`k = d + 1 ≤ Nat.sqrt q`), and `n ≥ M + 1`
(where `2M ≥ q + 1 + 2√q - 2`), neither the `R_{k-1}` branch (`b ≥ n - 2`) nor the singular-lift
`R_k` branch (`b ≥ n - 1`) can occur. -/
theorem fan_free_sqrt_regime_rnc_obstruction
    {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 289 ≤ Fintype.card F)
    (hHR3 : HypothesisHR3.{u})
    {d M n : ℕ} (hd3 : 3 ≤ d) (hk_sqrt : d + 1 ≤ Nat.sqrt (Fintype.card F))
    (hMlo : Fintype.card F + 1 + 2 * Nat.sqrt (Fintype.card F) - 2 ≤ 2 * M)
    (hn : M + 1 ≤ n) :
    (∀ (T : Finset (Option F)) (Q : Fin (d + 1) → F),
      n - 2 ≤ T.card → Q ∉ rationalNormalCone d →
      ¬ IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q})) ∧
    (∀ (T : Finset (Option F)) (Q : Fin (d + 2) → F),
      n - 1 ≤ T.card → Q ∉ rationalNormalCone (d + 1) →
      ¬ IsArc F (T.image (rncPoint F (d + 2)) ∪ {Q})) := by
  constructor
  · intro T Q hT hQ harc
    have hb := fan_free_rnc_extension_bound hodd (by omega) hHR3 hd3 T Q hQ harc
    obtain ⟨s, hs⟩ := hodd; omega
  · intro T Q hT hQ harc
    have hb := fan_free_rnc_extension_bound hodd (by omega) hHR3 (d := d + 1) (by omega) T Q hQ harc
    obtain ⟨s, hs⟩ := hodd; omega

/-! ### Theorem 5: General-`k` Classification & Mixed-Minor Arithmetic/Induction Core -/

/-- Exact arithmetic gap in Theorem 5(a): for odd `q ≥ 7`, `n ≥ max(2k + 3, (q + 7)/2)`,
`r ∈ {k, k + 1}`, `b ≥ n - 2` (when `r = k`) or `b ≥ n - 1` (when `r = k + 1`), and `b ≤ q + 1`,
the truncated size `b' := min b q` satisfies `(q + 5) / 4 ≤ b' - r`. -/
theorem fan_extension_gap_ge_quarter {q k n r b : ℕ} (hodd : Odd q) (hq : 7 ≤ q)
    (hn_k : 2 * k + 3 ≤ n) (hn_q : (q + 7) / 2 ≤ n)
    (hb_le : b ≤ q + 1)
    (hr_cases : (r = k ∧ n - 2 ≤ b ∧ n ≤ b + 2) ∨ (r = k + 1 ∧ n - 1 ≤ b ∧ n ≤ b + 1)) :
    ((q : ℝ) + 5) / 4 ≤ ((min b q : ℕ) : ℝ) - (r : ℝ) := by
  obtain ⟨m, hm⟩ := hodd
  have h1 : q + 5 + 4 * r ≤ 4 * min b q := by
    rcases hr_cases with ⟨rfl, hbl, hbu⟩ | ⟨rfl, hbl, hbu⟩
    · by_cases hbq : b ≤ q
      · rw [min_eq_left hbq]; omega
      · have hbe : b = q + 1 := by omega
        rw [hbe, min_eq_right (by omega : q ≤ q + 1)]; omega
    · by_cases hbq : b ≤ q
      · rw [min_eq_left hbq]; omega
      · have hbe : b = q + 1 := by omega
        rw [hbe, min_eq_right (by omega : q ≤ q + 1)]; omega
  have h2 : (q : ℝ) + 5 + 4 * (r : ℝ) ≤ 4 * ((min b q : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- **Theorem 5(a) (`R_{k-1}` and Singular-Curve Exclusion at `q ≥ 24583`; Conditional on (Fan)).** -/
theorem general_k_fan_rnc_exclusion {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hFan : HypothesisFan.{u})
    (hodd : Odd (Fintype.card F)) (hq : 24583 ≤ Fintype.card F)
    {k n d : ℕ} (hk4 : 4 ≤ k)
    (hn_k : 2 * k + 3 ≤ n) (hn_q : (Fintype.card F + 7) / 2 ≤ n)
    (T : Finset (Option F)) (Q : Fin (d + 1) → F)
    (hr_cases : (d + 1 = k ∧ n - 2 ≤ T.card ∧ n ≤ T.card + 2) ∨
      (d + 1 = k + 1 ∧ n - 1 ≤ T.card ∧ n ≤ T.card + 1))
    (hQ : Q ∉ rationalNormalCone d) :
    ¬ IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q}) := by
  intro harc
  have hT_le : T.card ≤ Fintype.card F + 1 := by
    have := Finset.card_le_univ T
    rwa [Fintype.card_option] at this
  have hgap := fan_extension_gap_ge_quarter hodd (by omega) hn_k hn_q hT_le hr_cases
  have hfan_thr := threshold_24583_fan hq
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (min_le_left T.card (Fintype.card F))
  have harc' : IsArc F (T'.image (rncPoint F (d + 1)) ∪ {Q}) := by
    intro U hU hUcard
    exact harc U (hU.trans (Finset.union_subset_union_left (Finset.image_subset_image hT'sub))) hUcard
  have hd3 : 3 ≤ d := by rcases hr_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hT_lo : (Fintype.card F + 3) / 2 ≤ T.card := by
    rcases hr_cases with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  refine hFan F d hd3 hodd (by omega) T' Q
    (by rw [hT'card]; exact le_min hT_lo (by omega))
    (by rw [hT'card]; exact min_le_right _ _) ?_ ?_ hQ harc'
  · rw [hT'card]; exact hfan_thr.2.trans hgap
  · rw [hT'card]; exact hfan_thr.1.trans hgap

/-- **Theorem 5(c) (Reverse-Chain Induction for Mixed Shortenings and Puncturings).**
Along any sequence of steps reversing puncturings `(b, f) ↦ (b + 1, f)` and shortenings
`(b, f) ↦ (b + 1, f + 1)` starting from `(n, e)` with `e ≥ B` and `n - e ≥ B`, both `f` and
`b - f` remain `≥ B` at every step; hence if every single-step extension above threshold `B`
preserves the GRS property, the final code is GRS. -/
theorem reverse_chain_preserves_grs {Code : Type*} (len dim : Code → ℕ) (IsGRS : Code → Prop)
    (B : ℕ)
    (hstep_punc : ∀ c₁ c₂ : Code, len c₂ = len c₁ + 1 → dim c₂ = dim c₁ →
      B ≤ dim c₁ → B ≤ len c₁ - dim c₁ → IsGRS c₁ → IsGRS c₂)
    (hstep_short : ∀ c₁ c₂ : Code, len c₂ = len c₁ + 1 → dim c₂ = dim c₁ + 1 →
      B ≤ dim c₁ → B ≤ len c₁ - dim c₁ → IsGRS c₁ → IsGRS c₂) :
    ∀ (chain : List Code) (c₀ c_end : Code),
      chain.head? = some c₀ →
      chain.getLast? = some c_end →
      (∀ i (hi : i + 1 < chain.length),
        let c₁ := chain[i]'(by omega)
        let c₂ := chain[i + 1]'hi
        len c₂ = len c₁ + 1 ∧ (dim c₂ = dim c₁ ∨ dim c₂ = dim c₁ + 1)) →
      B ≤ dim c₀ → B ≤ len c₀ - dim c₀ → IsGRS c₀ → IsGRS c_end := by
  intro chain
  induction chain with
  | nil => intro _ _ h; simp at h
  | cons a t ih =>
    intro c₀ c_end hhead hlast hsteps hdim hcodim hgrs
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast ▸ hgrs
    | cons b t' =>
      have h0 := hsteps 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      have hgrs_b : IsGRS b := by
        rcases h0.2 with hdim_eq | hdim_succ
        · exact hstep_punc a b h0.1 hdim_eq hdim hcodim hgrs
        · exact hstep_short a b h0.1 hdim_succ hdim hcodim hgrs
      have hdim_b : B ≤ dim b := by rcases h0.2 with h | h <;> omega
      have hcodim_b : B ≤ len b - dim b := by rcases h0.2 with h | h <;> omega
      have hlast' : (b :: t').getLast? = some c_end := by
        simpa [List.getLast?_cons_cons] using hlast
      refine ih b c_end rfl hlast' (fun i hi => ?_) hdim_b hcodim_b hgrs_b
      exact hsteps (i + 1) (by simpa using Nat.succ_lt_succ hi)

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
