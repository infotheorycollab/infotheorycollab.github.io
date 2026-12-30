import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Lemma 1 (Degradable QMAC Triples) and Lemma 2 (Compactness, Achievability, Computability of Q_TS^(1))

Formalizes:
- **Lemma 1 (`lem:degradable-props`)**: nonnegativity, `F₁₂ ≤ F₁ + F₂`, separate concavity,
  and sum-cut subadditivity `F₁₂ ≤ ∑_t f₁₂(ρ_{1,t}, ρ_{2,t})` for degradable QMACs.
- **Lemma 2 (`lem:qts-props`)**:
  1. Compactness and convexity of `𝒬_TS⁽¹⁾(𝒩)`, plus achievability `𝒬_TS⁽¹⁾(𝒩) ⊆ 𝒞_Q(𝒩)`
     (and `𝒬_TS⁽¹⁾(𝒩) ⊆ 𝒞_Q^{1-prod}(𝒩)` via rational tensor-product schedules, as well as
     the three-case strict-inequality Yard–Hayden–Devetak / Devetak boundary argument).
  2. Explicit continuity modulus `ω(δ) → 0` as `δ ↓ 0` and finite-polytope Hausdorff
     approximation `d_H(𝒬_TS⁽¹⁾(𝒩), Q̂) ≤ ε` for every `ε > 0` (Appendix A).
-/

open scoped BigOperators
open Set Filter Topology

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

/-! ### Lemma 1: Degradable QMAC Triples -/

/-- **Lemma 1 (`lem:degradable-props`)**: Elementary properties of rate-bound triples for a
    degradable QMAC `𝒩` and any `n ≥ 1`:
    1. Nonnegativity `F₁ ≥ 0, F₂ ≥ 0, F₁₂ ≥ 0` and sum-cut bound `F₁₂ ≤ F₁ + F₂`.
    2. Separate concavity of `(F₁, F₂, F₁₂)` in `ρ₁⁽ⁿ⁾` and in `ρ₂⁽ⁿ⁾`.
    3. Sum-cut subadditivity `F₁₂(ρ₁⁽ⁿ⁾, ρ₂⁽ⁿ⁾) ≤ ∑_t f₁₂(ρ_{1,t}, ρ_{2,t})`. -/
theorem lemma1_degradable_triples (N : QMACSystem) (hdeg : N.IsDegradable)
    (inp : QMACQuantumEntropyInputs N) (n : ℕ) :
    (∀ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
      (N.triple n ρ₁ ρ₂).Nonneg ∧
      (N.triple n ρ₁ ρ₂).2.2 ≤ (N.triple n ρ₁ ρ₂).1 + (N.triple n ρ₁ ρ₂).2.1) ∧
    (∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ (ρ₁ ρ₁' : N.State1 n) (ρ₂ : N.State2 n),
      a * (N.triple n ρ₁ ρ₂).1 + (1 - a) * (N.triple n ρ₁' ρ₂).1 ≤
        (N.triple n (N.mix1 a ρ₁ ρ₁') ρ₂).1 ∧
      a * (N.triple n ρ₁ ρ₂).2.1 + (1 - a) * (N.triple n ρ₁' ρ₂).2.1 ≤
        (N.triple n (N.mix1 a ρ₁ ρ₁') ρ₂).2.1 ∧
      a * (N.triple n ρ₁ ρ₂).2.2 + (1 - a) * (N.triple n ρ₁' ρ₂).2.2 ≤
        (N.triple n (N.mix1 a ρ₁ ρ₁') ρ₂).2.2) ∧
    (∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ (ρ₁ : N.State1 n) (ρ₂ ρ₂' : N.State2 n),
      a * (N.triple n ρ₁ ρ₂).1 + (1 - a) * (N.triple n ρ₁ ρ₂').1 ≤
        (N.triple n ρ₁ (N.mix2 a ρ₂ ρ₂')).1 ∧
      a * (N.triple n ρ₁ ρ₂).2.1 + (1 - a) * (N.triple n ρ₁ ρ₂').2.1 ≤
        (N.triple n ρ₁ (N.mix2 a ρ₂ ρ₂')).2.1 ∧
      a * (N.triple n ρ₁ ρ₂).2.2 + (1 - a) * (N.triple n ρ₁ ρ₂').2.2 ≤
        (N.triple n ρ₁ (N.mix2 a ρ₂ ρ₂')).2.2) ∧
    (∀ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n),
      (N.triple n ρ₁ ρ₂).2.2 ≤ ∑ t : Fin n, (N.triple 1 (N.marg1 ρ₁ t) (N.marg2 ρ₂ t)).2.2) := by
  exact ⟨fun ρ₁ ρ₂ => ⟨inp.degradable_nonneg hdeg n ρ₁ ρ₂, inp.sum_le_add n ρ₁ ρ₂⟩,
    inp.concave_in_1 hdeg n,
    inp.concave_in_2 hdeg n,
    inp.sum_cut_subadd hdeg n⟩

/-! ### Helper lemmas for compactness, perturbation, and rational schedules -/

/-- **Carathéodory cardinality-4 representation in `ℝ³`**: Every element of `convexHull ℝ T`
    (for `T : Set RateTriple`) is a convex combination of at most 4 elements of `T`. -/
lemma caratheodory_four_rateTriple {T : Set RateTriple} {τ : RateTriple}
    (hτ : τ ∈ convexHull ℝ T) :
    ∃ (p : ProbDist (Fin 4)) (z : Fin 4 → RateTriple),
      (∀ u, z u ∈ T) ∧
      τ = ∑ u : Fin 4, p.pmf u • z u := by
  have hfin : Module.finrank ℝ RateTriple = 3 := by
    simp [RateTriple, Module.finrank_prod, Module.finrank_self]
  have hcar := convexHull_eq_union (𝕜 := ℝ) (s := T)
  rw [hcar] at hτ
  rcases mem_iUnion₂.mp hτ with ⟨s, hs_sub, hτs⟩
  rcases mem_iUnion.mp hτs with ⟨hs_ind, hτs'⟩
  have hs_card : s.card ≤ 4 := by
    have hcard := AffineIndependent.card_le_finrank_succ hs_ind
    rw [Fintype.card_coe] at hcard
    have hsub : Module.finrank ℝ ↥(vectorSpan ℝ (range ((↑) : s → RateTriple))) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq hfin
    exact hcard.trans (Nat.add_le_add_right hsub 1)
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hτs'
  rw [Finset.convexHull_eq] at hτs'
  rcases hτs' with ⟨w, hw0, hw1, hcomb⟩
  obtain ⟨z0, hz0⟩ := hs_ne
  let k := s.card
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let p_fun : Fin 4 → ℝ := fun u =>
    if h : u.val < k then w (e ⟨u.val, h⟩).1 else 0
  let z_fun : Fin 4 → RateTriple := fun u =>
    if h : u.val < k then (e ⟨u.val, h⟩).1 else z0
  have hp0 : ∀ u, 0 ≤ p_fun u := by
    intro u; dsimp only [p_fun]
    split_ifs with h
    · exact hw0 _ (e ⟨u.val, h⟩).2
    · exact le_rfl
  have hp1 : ∑ u : Fin 4, p_fun u = 1 := by
    have hsum : ∑ u : Fin 4, p_fun u = ∑ i : Fin k, w (e i).1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if h : j < k then w (e ⟨j, h⟩).1 else 0)]
      have hfilter : ∑ j ∈ Finset.range 4, (if h : j < k then w (e ⟨j, h⟩).1 else 0) =
          ∑ j ∈ Finset.range k, (if h : j < k then w (e ⟨j, h⟩).1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hs_card) ?_
        intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        simp [not_lt.mpr hj]
      rw [hfilter, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hsum, ← hw1, ← Finset.sum_coe_sort s w]
    exact Fintype.sum_equiv e (fun i => w (e i).1) (fun x : s => w x.1) (fun _ => rfl)
  refine ⟨⟨p_fun, hp0, hp1⟩, z_fun, ?_, ?_⟩
  · intro u; dsimp only [z_fun]
    split_ifs with h
    · exact hs_sub (e ⟨u.val, h⟩).2
    · exact hs_sub hz0
  · rw [← hcomb, s.centerMass_eq_of_sum_1 id hw1]
    have hsum : ∑ u : Fin 4, p_fun u • z_fun u = ∑ i : Fin k, w (e i).1 • (e i).1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        (if h : j < k then w (e ⟨j, h⟩).1 else 0) • (if h : j < k then (e ⟨j, h⟩).1 else z0))]
      have hfilter : ∑ j ∈ Finset.range 4,
          ((if h : j < k then w (e ⟨j, h⟩).1 else 0) • (if h : j < k then (e ⟨j, h⟩).1 else z0)) =
          ∑ j ∈ Finset.range k,
          ((if h : j < k then w (e ⟨j, h⟩).1 else 0) • (if h : j < k then (e ⟨j, h⟩).1 else z0)) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hs_card) ?_
        intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        simp [not_lt.mpr hj]
      rw [hfilter, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hsum]
    simp only [id_eq]
    rw [← Finset.sum_coe_sort s (fun x => w x • x)]
    exact (Fintype.sum_equiv e (fun i => w (e i).1 • (e i).1)
      (fun x : s => w x.1 • x.1) (fun _ => rfl)).symm

/-- If `T : Set RateTriple` is compact, then `convexHull ℝ T` is compact (via Carathéodory in `ℝ³`). -/
theorem isCompact_convexHull_rateTriple {T : Set RateTriple} (hT : IsCompact T) :
    IsCompact (convexHull ℝ T) := by
  let Δ : Set (Fin 4 → ℝ) := { w | (∀ u, 0 ≤ w u) ∧ ∑ u : Fin 4, w u = 1 }
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : Fin 4 => Icc (0 : ℝ) 1) := by
    intro w ⟨hw0, hw1⟩ u _
    refine ⟨hw0 u, ?_⟩
    rw [← hw1]
    exact Finset.single_le_sum (fun v _ => hw0 v) (Finset.mem_univ u)
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { w : Fin 4 → ℝ | ∀ u, 0 ≤ w u } := by
      have : { w : Fin 4 → ℝ | ∀ u, 0 ≤ w u } = ⋂ u : Fin 4, { w | 0 ≤ w u } := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
    have h2 : IsClosed { w : Fin 4 → ℝ | ∑ u : Fin 4, w u = 1 } :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hT4_compact : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => T)) :=
    isCompact_univ_pi fun _ => hT
  let f : (Fin 4 → ℝ) × (Fin 4 → RateTriple) → RateTriple :=
    fun p => ∑ u : Fin 4, p.1 u • p.2 u
  have hf_cont : Continuous f := by fun_prop
  have hImg : f '' (Δ ×ˢ Set.pi Set.univ (fun _ : Fin 4 => T)) = convexHull ℝ T := by
    ext τ
    constructor
    · rintro ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      rw [convexHull_eq]
      refine ⟨Fin 4, Finset.univ, w, z, fun u _ => hw0 u, hw1, fun u _ => hz u (mem_univ u), ?_⟩
      exact Finset.univ.centerMass_eq_of_sum_1 z hw1
    · intro hτ
      obtain ⟨p, z, hz, rfl⟩ := caratheodory_four_rateTriple hτ
      exact ⟨(p.pmf, z), ⟨⟨p.nonneg, p.sum_one⟩, fun u _ => hz u⟩, rfl⟩
  rw [← hImg]
  exact (hΔ_compact.prod hT4_compact).image hf_cont

/-- If `T : Set RateTriple` is compact, then `QTSRegion T` is compact. -/
theorem isCompact_QTSRegion {T : Set RateTriple} (hT : IsCompact T) :
    IsCompact (QTSRegion T) := by
  have hconv : IsCompact (convexHull ℝ T) := isCompact_convexHull_rateTriple hT
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ convexHull ℝ T, τ.1 ≤ M ∧ τ.2.1 ≤ M := by
    by_cases hne : (convexHull ℝ T).Nonempty
    · obtain ⟨M1, hM1⟩ := (hconv.image continuous_fst).bddAbove
      obtain ⟨M2, hM2⟩ := (hconv.image (continuous_fst.comp continuous_snd)).bddAbove
      refine ⟨max 0 (max M1 M2), le_max_left _ _, fun τ hτ => ⟨?_, ?_⟩⟩
      · exact (hM1 ⟨τ, hτ, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hM2 ⟨τ, hτ, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun τ hτ => by simp [hne] at hτ⟩
  rcases hbdd with ⟨M, _, hM⟩
  let B : Set (RateTriple × (ℝ × ℝ)) :=
    (convexHull ℝ T) ×ˢ ((Icc 0 M) ×ˢ (Icc 0 M))
  have hB_compact : IsCompact B := hconv.prod (isCompact_Icc.prod isCompact_Icc)
  let S : Set (RateTriple × (ℝ × ℝ)) :=
    { p | p.1 ∈ convexHull ℝ T ∧ p.2 ∈ pentagon p.1 }
  have hS_sub : S ⊆ B := by
    rintro ⟨τ, q₁, q₂⟩ ⟨hτ, hq1, hq2, hq3, hq4, _⟩
    have hτM := hM τ hτ
    exact ⟨hτ, ⟨hq1, hq3.trans hτM.1⟩, ⟨hq2, hq4.trans hτM.2⟩⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { p : RateTriple × (ℝ × ℝ) | p.1 ∈ convexHull ℝ T } :=
      hconv.isClosed.preimage continuous_fst
    have h2 : IsClosed { p : RateTriple × (ℝ × ℝ) | (0 : ℝ) ≤ p.2.1 } :=
      isClosed_le continuous_const (continuous_fst.comp continuous_snd)
    have h3 : IsClosed { p : RateTriple × (ℝ × ℝ) | (0 : ℝ) ≤ p.2.2 } :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    have h4 : IsClosed { p : RateTriple × (ℝ × ℝ) | p.2.1 ≤ p.1.1 } :=
      isClosed_le (continuous_fst.comp continuous_snd) (continuous_fst.comp continuous_fst)
    have h5 : IsClosed { p : RateTriple × (ℝ × ℝ) | p.2.2 ≤ p.1.2.1 } :=
      isClosed_le (continuous_snd.comp continuous_snd)
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have h6 : IsClosed { p : RateTriple × (ℝ × ℝ) | p.2.1 + p.2.2 ≤ p.1.2.2 } :=
      isClosed_le ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))
        (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hEq : S = { p | p.1 ∈ convexHull ℝ T } ∩
        ({ p | (0 : ℝ) ≤ p.2.1 } ∩ ({ p | (0 : ℝ) ≤ p.2.2 } ∩
        ({ p | p.2.1 ≤ p.1.1 } ∩ ({ p | p.2.2 ≤ p.1.2.1 } ∩
        { p | p.2.1 + p.2.2 ≤ p.1.2.2 })))) := by
      ext ⟨τ, q₁, q₂⟩
      simp only [S, pentagon, mem_setOf_eq, mem_inter_iff]
    rw [hEq]
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hS_compact : IsCompact S := hB_compact.of_isClosed_subset hS_closed hS_sub
  have hImg : Prod.snd '' S = QTSRegion T := by
    ext q
    simp only [mem_image, S, QTSRegion, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨τ, q'⟩, ⟨hτ, hqp⟩, hEq⟩
      dsimp only at hEq
      subst hEq
      exact ⟨τ, hτ, hqp⟩
    · rintro ⟨τ, hτ, hqp⟩
      exact ⟨(τ, q), ⟨hτ, hqp⟩, rfl⟩
  rw [← hImg]
  exact hS_compact.image continuous_snd

/-- Key perturbation lemma (Appendix A / Theorem 1(3)): if `q ∈ pentagon τ`, `‖τ - τ'‖_∞ ≤ a`
    (`a ≥ 0`), and `τ'.Nonneg`, then `q' = (max (q.1 - a) 0, max (q.2 - a) 0)` lies in
    `pentagon τ'` and satisfies Euclidean distance `√((q.1 - q'.1)² + (q.2 - q'.2)²) ≤ √2 * a`. -/
lemma pentagon_perturb {τ τ' : RateTriple} {q : ℝ × ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hq : q ∈ pentagon τ) (hτ' : τ'.Nonneg)
    (h1 : |τ.1 - τ'.1| ≤ a) (h2 : |τ.2.1 - τ'.2.1| ≤ a) (h12 : |τ.2.2 - τ'.2.2| ≤ a) :
    let q' : ℝ × ℝ := (max (q.1 - a) 0, max (q.2 - a) 0)
    q' ∈ pentagon τ' ∧
    Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) ≤ Real.sqrt 2 * a := by
  intro q'
  have hτ1 : τ.1 - a ≤ τ'.1 := by linarith [(abs_le.mp h1).2]
  have hτ2 : τ.2.1 - a ≤ τ'.2.1 := by linarith [(abs_le.mp h2).2]
  have hτ12 : τ.2.2 - a ≤ τ'.2.2 := by linarith [(abs_le.mp h12).2]
  have hmem : q' ∈ pentagon τ' := by
    refine ⟨le_max_right _ _, le_max_right _ _, ?_, ?_, ?_⟩
    · exact max_le (by linarith [hq.2.2.1]) hτ'.1
    · exact max_le (by linarith [hq.2.2.2.1]) hτ'.2.1
    · -- All four sign cases of `q.1 ≥ a` vs `q.1 < a` and `q.2 ≥ a` vs `q.2 < a`
      by_cases hc1 : q.1 - a ≤ 0 <;> by_cases hc2 : q.2 - a ≤ 0
      · simp only [q', max_eq_right hc1, max_eq_right hc2, add_zero]
        exact hτ'.2.2
      · push_neg at hc2
        simp only [q', max_eq_right hc1, max_eq_left hc2.le, zero_add]
        linarith [hq.1, hq.2.2.2.2]
      · push_neg at hc1
        simp only [q', max_eq_left hc1.le, max_eq_right hc2, add_zero]
        linarith [hq.2.1, hq.2.2.2.2]
      · push_neg at hc1 hc2
        simp only [q', max_eq_left hc1.le, max_eq_left hc2.le]
        linarith [hq.2.2.2.2]
  have hd1 : |q.1 - q'.1| ≤ a := by
    dsimp only [q']
    by_cases hc1 : q.1 - a ≤ 0
    · rw [max_eq_right hc1, sub_zero, abs_of_nonneg hq.1]; linarith
    · push_neg at hc1
      rw [max_eq_left hc1.le, sub_sub_cancel, abs_of_nonneg ha]
  have hd2 : |q.2 - q'.2| ≤ a := by
    dsimp only [q']
    by_cases hc2 : q.2 - a ≤ 0
    · rw [max_eq_right hc2, sub_zero, abs_of_nonneg hq.2.1]; linarith
    · push_neg at hc2
      rw [max_eq_left hc2.le, sub_sub_cancel, abs_of_nonneg ha]
  have hsq1 : (q.1 - q'.1) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (q.1 - q'.1)]
    exact sq_le_sq' (by linarith [abs_nonneg (q.1 - q'.1)]) hd1
  have hsq2 : (q.2 - q'.2) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (q.2 - q'.2)]
    exact sq_le_sq' (by linarith [abs_nonneg (q.2 - q'.2)]) hd2
  have hdist : Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) ≤ Real.sqrt 2 * a := by
    have hsum : (q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2 ≤ (Real.sqrt 2 * a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    calc Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2)
        ≤ Real.sqrt ((Real.sqrt 2 * a) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 2 * a := Real.sqrt_sq (by positivity)
  exact ⟨hmem, hdist⟩

/-- Given a finite family of single-use inputs `(ρ₁ u, ρ₂ u)` (`u : Fin m`) and positive integer
    counts `k : Fin m → ℕ`, there exists a tensor-product schedule of length `n = ∑ u, k u`
    (product at BOTH senders) whose normalized block triple equals
    `∑ u, ((k u : ℝ) / (n : ℝ)) • N.triple 1 (ρ₁ u) (ρ₂ u)`. -/
lemma exists_rational_schedule (N : QMACSystem) {m : ℕ}
    (ρ₁ : Fin m → N.State1 1) (ρ₂ : Fin m → N.State2 1)
    (k : Fin m → ℕ) :
    let n := ∑ u : Fin m, k u
    ∃ (f₁ : Fin n → N.State1 1) (f₂ : Fin n → N.State2 1),
      N.triple n (N.prod1 f₁) (N.prod2 f₂) =
        (∑ u : Fin m, (k u : ℝ) * (N.triple 1 (ρ₁ u) (ρ₂ u)).1,
         ∑ u : Fin m, (k u : ℝ) * (N.triple 1 (ρ₁ u) (ρ₂ u)).2.1,
         ∑ u : Fin m, (k u : ℝ) * (N.triple 1 (ρ₁ u) (ρ₂ u)).2.2) := by
  intro n
  -- Use the equivalence `Fin (∑ u, k u) ≃ Σ u : Fin m, Fin (k u)`.
  let e : Fin n ≃ Σ u : Fin m, Fin (k u) :=
    (Fintype.equivFinOfCardEq (by simp [n])).symm
  let f₁ : Fin n → N.State1 1 := fun t => ρ₁ (e t).1
  let f₂ : Fin n → N.State2 1 := fun t => ρ₂ (e t).1
  refine ⟨f₁, f₂, ?_⟩
  rw [N.triple_prod f₁ f₂]
  have hsum : ∀ (g : Fin m → ℝ),
      (∑ t : Fin n, g (e t).1) = ∑ u : Fin m, (k u : ℝ) * g u := by
    intro g
    rw [Fintype.sum_equiv e _ (fun x => g x.1) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  exact Prod.ext (hsum fun u => (N.triple 1 (ρ₁ u) (ρ₂ u)).1)
    (Prod.ext (hsum fun u => (N.triple 1 (ρ₁ u) (ρ₂ u)).2.1)
              (hsum fun u => (N.triple 1 (ρ₁ u) (ρ₂ u)).2.2))

/-- Any convex combination `τ ∈ convexHull ℝ N.T1` can be approximated arbitrarily closely in `ℓ_∞`
    by rational-schedule averages `(1/n) * N.triple n (prod1 f₁) (prod2 f₂)` with `n > 0`. -/
lemma approx_convexHull_by_rational_schedule (N : QMACSystem)
    {τ : RateTriple} (hτ : τ ∈ convexHull ℝ N.T1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (f₁ : Fin n → N.State1 1) (f₂ : Fin n → N.State2 1),
      let τn := N.triple n (N.prod1 f₁) (N.prod2 f₂)
      let τtilde : RateTriple := (τn.1 / (n : ℝ), τn.2.1 / (n : ℝ), τn.2.2 / (n : ℝ))
      |τ.1 - τtilde.1| ≤ ε ∧ |τ.2.1 - τtilde.2.1| ≤ ε ∧ |τ.2.2 - τtilde.2.2| ≤ ε := by
  rw [convexHull_eq] at hτ
  rcases hτ with ⟨ι, t, w, z, hw0, hw1, hz, hcomb⟩
  -- Index `t : Finset ι` by `Fin m` where `m = t.card > 0`.
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw1
  let m := t.card
  have hm : 0 < m := Finset.card_pos.mpr ht_ne
  let e : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let p : Fin m → ℝ := fun u => w (e u).1
  let τs : Fin m → RateTriple := fun u => z (e u).1
  have hp0 : ∀ u, 0 ≤ p u := fun u => hw0 _ (e u).2
  have hp1 : ∑ u : Fin m, p u = 1 := by
    rw [← hw1, ← Finset.sum_coe_sort t w]
    exact Fintype.sum_equiv e p (fun x : t => w x.1) (fun _ => rfl)
  have hτ_eq : τ = ∑ u : Fin m, p u • τs u := by
    rw [← hcomb, t.centerMass_eq_of_sum_1 z hw1, ← Finset.sum_coe_sort t (fun i => w i • z i)]
    exact (Fintype.sum_equiv e (fun u => p u • τs u) (fun x : t => w x.1 • z x.1) (fun _ => rfl)).symm
  have hρ : ∀ u : Fin m, ∃ (ρ₁ : N.State1 1) (ρ₂ : N.State2 1), τs u = N.triple 1 ρ₁ ρ₂ :=
    fun u => hz _ (e u).2
  choose ρ₁ ρ₂ hρeq using hρ
  -- Bound `B := 1 + ∑ u, max |τs u .1| (max |τs u .2.1| |τs u .2.2|)`.
  let B : ℝ := 1 + ∑ u : Fin m, max |(τs u).1| (max |(τs u).2.1| |(τs u).2.2|)
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ u : Fin m, max |(τs u).1| (max |(τs u).2.1| |(τs u).2.2|) :=
      Finset.sum_nonneg fun u _ => le_trans (abs_nonneg _) (le_max_left _ _)
    linarith
  -- Choose `M : ℕ` large enough that `(m + 1) * B / M ≤ ε`.
  obtain ⟨M, hM⟩ := exists_nat_gt (((m : ℝ) + 1) * B / ε)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < ((m : ℝ) + 1) * B / ε := by positivity
    linarith
  let k : Fin m → ℕ := fun u => Nat.floor ((M : ℝ) * p u) + 1
  let n : ℕ := ∑ u : Fin m, k u
  have hn_pos : 0 < n := by
    have u0 : Fin m := ⟨0, hm⟩
    have hk0 : 0 < k u0 := Nat.succ_pos _
    exact lt_of_lt_of_le hk0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0))
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk_bounds : ∀ u, (M : ℝ) * p u < (k u : ℝ) ∧ (k u : ℝ) ≤ (M : ℝ) * p u + 1 := by
    intro u
    have h1 := Nat.lt_floor_add_one ((M : ℝ) * p u)
    have h2 := Nat.floor_le (mul_nonneg hM_pos.le (hp0 u))
    constructor
    · simp only [k, Nat.cast_add, Nat.cast_one]; exact h1
    · simp only [k, Nat.cast_add, Nat.cast_one]; linarith
  have hn_bounds : (M : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (M : ℝ) + (m : ℝ) := by
    have hn_cast : (n : ℝ) = ∑ u : Fin m, (k u : ℝ) := by simp [n]
    rw [hn_cast]
    constructor
    · calc (M : ℝ) = ∑ u : Fin m, (M : ℝ) * p u := by rw [← Finset.mul_sum, hp1, mul_one]
        _ < ∑ u : Fin m, (k u : ℝ) := by
            apply Finset.sum_lt_sum (fun u _ => (hk_bounds u).1.le)
            exact ⟨⟨0, hm⟩, Finset.mem_univ _, (hk_bounds ⟨0, hm⟩).1⟩
    · calc ∑ u : Fin m, (k u : ℝ) ≤ ∑ u : Fin m, ((M : ℝ) * p u + 1) :=
            Finset.sum_le_sum fun u _ => (hk_bounds u).2
        _ = (M : ℝ) * (∑ u : Fin m, p u) + (m : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ = (M : ℝ) + (m : ℝ) := by rw [hp1, mul_one]
  -- Bound `|p u - (k u : ℝ) / n| ≤ (m + 1) / M` for every `u`.
  have hdiff_p : ∀ u : Fin m, |p u - (k u : ℝ) / (n : ℝ)| ≤ ((m : ℝ) + 1) / (M : ℝ) := by
    intro u
    have hp_le1 : p u ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun v _ => hp0 v) (Finset.mem_univ u)
    have hnum : |p u * (n : ℝ) - (k u : ℝ)| ≤ (m : ℝ) + 1 := by
      rw [abs_le]
      constructor
      · -- `-(m + 1) ≤ p u * n - k u`
        have hku := (hk_bounds u).2
        have hpn : (M : ℝ) * p u ≤ p u * (n : ℝ) := by nlinarith [hp0 u, hn_bounds.1]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      · -- `p u * n - k u ≤ m + 1`
        have hku := (hk_bounds u).1
        have hpn : p u * (n : ℝ) ≤ p u * ((M : ℝ) + (m : ℝ)) := by nlinarith [hp0 u, hn_bounds.2]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hpm : p u * (m : ℝ) ≤ (m : ℝ) := by nlinarith
        linarith
    have hdiv : |p u - (k u : ℝ) / (n : ℝ)| = |p u * (n : ℝ) - (k u : ℝ)| / (n : ℝ) := by
      rw [show p u - (k u : ℝ) / (n : ℝ) = (p u * (n : ℝ) - (k u : ℝ)) / (n : ℝ) by
        field_simp [hnR_pos.ne'], abs_div, abs_of_pos hnR_pos]
    rw [hdiv]
    calc |p u * (n : ℝ) - (k u : ℝ)| / (n : ℝ)
        ≤ ((m : ℝ) + 1) / (n : ℝ) := div_le_div_of_nonneg_right hnum hnR_pos.le
      _ ≤ ((m : ℝ) + 1) / (M : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hM_pos hn_bounds.1.le
  obtain ⟨f₁, f₂, hsched⟩ := exists_rational_schedule N ρ₁ ρ₂ k
  refine ⟨n, hn_pos, f₁, f₂, ?_⟩
  have hcoord : ∀ (proj : RateTriple → ℝ)
      (hproj_bound : ∀ u, |proj (τs u)| ≤ max |(τs u).1| (max |(τs u).2.1| |(τs u).2.2|)),
      |∑ u : Fin m, p u * proj (τs u) - (∑ u : Fin m, (k u : ℝ) * proj (τs u)) / (n : ℝ)| ≤ ε := by
    intro proj hproj_bound
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    have hrewrite : ∀ u : Fin m,
        p u * proj (τs u) - (k u : ℝ) * proj (τs u) / (n : ℝ) =
          (p u - (k u : ℝ) / (n : ℝ)) * proj (τs u) := by
      intro u; ring
    simp_rw [hrewrite]
    calc |∑ u : Fin m, (p u - (k u : ℝ) / (n : ℝ)) * proj (τs u)|
        ≤ ∑ u : Fin m, |(p u - (k u : ℝ) / (n : ℝ)) * proj (τs u)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : Fin m, |p u - (k u : ℝ) / (n : ℝ)| * |proj (τs u)| := by simp_rw [abs_mul]
      _ ≤ ∑ u : Fin m, (((m : ℝ) + 1) / (M : ℝ)) *
            max |(τs u).1| (max |(τs u).2.1| |(τs u).2.2|) := by
          refine Finset.sum_le_sum fun u _ => ?_
          exact mul_le_mul (hdiff_p u) (hproj_bound u) (abs_nonneg _) (by positivity)
      _ = (((m : ℝ) + 1) / (M : ℝ)) *
            ∑ u : Fin m, max |(τs u).1| (max |(τs u).2.1| |(τs u).2.2|) := by
          rw [← Finset.mul_sum]
      _ ≤ (((m : ℝ) + 1) / (M : ℝ)) * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp only [B]; linarith
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          have hM' := (div_lt_iff₀ hε).mp hM
          linarith
  have hτ1 : τ.1 = ∑ u : Fin m, p u * (τs u).1 := by
    rw [hτ_eq]; simp [Prod.fst_sum]
  have hτ2 : τ.2.1 = ∑ u : Fin m, p u * (τs u).2.1 := by
    rw [hτ_eq]; simp [Prod.fst_sum, Prod.snd_sum]
  have hτ12 : τ.2.2 = ∑ u : Fin m, p u * (τs u).2.2 := by
    rw [hτ_eq]; simp [Prod.snd_sum]
  have hsched' : N.triple n (N.prod1 f₁) (N.prod2 f₂) =
      (∑ u : Fin m, (k u : ℝ) * (τs u).1,
       ∑ u : Fin m, (k u : ℝ) * (τs u).2.1,
       ∑ u : Fin m, (k u : ℝ) * (τs u).2.2) := by
    rw [hsched]
    simp_rw [← hρeq]
  dsimp only
  rw [hsched', hτ1, hτ2, hτ12]
  exact ⟨hcoord (fun x => x.1) (fun u => le_max_left _ _),
         hcoord (fun x => x.2.1) (fun u => le_trans (le_max_left _ _) (le_max_right _ _)),
         hcoord (fun x => x.2.2) (fun u => le_trans (le_max_right _ _) (le_max_right _ _))⟩

/-! ### Lemma 2(1): Compactness, Convexity, and Achievability of `Q_TS^(1)` -/

/-- `𝒬_TS⁽¹⁾(𝒩) ⊆ 𝒞_Q^{1-prod}(𝒩)` for every degradable QMAC `𝒩` (proved directly via
    rational tensor-product schedules, which are product at both senders). -/
theorem QTS_subset_OneSidedCQ (N : QMACSystem) (hdeg : N.IsDegradable)
    (inp : QMACQuantumEntropyInputs N) :
    N.QTS ⊆ N.OneSidedCQ := by
  intro q hq
  rcases mem_iUnion₂.mp hq with ⟨τ, hτ, hqp⟩
  -- Use `Metric.mem_closure_iff` on `N.OneSidedCQ = closure (...)`.
  rw [QMACSystem.OneSidedCQ, CQRegion, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn, f₁, f₂, h1, h2, h12⟩ :=
    approx_convexHull_by_rational_schedule N hτ (show 0 < ε / 2 by linarith)
  set τn := N.triple n (N.prod1 f₁) (N.prod2 f₂)
  set τtilde : RateTriple := (τn.1 / (n : ℝ), τn.2.1 / (n : ℝ), τn.2.2 / (n : ℝ))
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hτn_nn : τn.Nonneg := inp.degradable_nonneg hdeg n (N.prod1 f₁) (N.prod2 f₂)
  have hτtilde_nn : τtilde.Nonneg :=
    ⟨div_nonneg hτn_nn.1 hnR.le, div_nonneg hτn_nn.2.1 hnR.le, div_nonneg hτn_nn.2.2 hnR.le⟩
  obtain ⟨hq'_mem, hq'_dist⟩ :=
    pentagon_perturb (show 0 ≤ ε / 2 by linarith) hqp hτtilde_nn h1 h2 h12
  let q' : ℝ × ℝ := (max (q.1 - ε / 2) 0, max (q.2 - ε / 2) 0)
  refine ⟨q', ?_, ?_⟩
  · refine mem_iUnion₂.mpr ⟨n, hn, ?_⟩
    rw [← scaleRegion_pentagon hn τn] at hq'_mem
    rcases hq'_mem with ⟨x, hx, hEq⟩
    refine ⟨x, subset_closure (subset_convexHull ℝ _ ?_), hEq⟩
    refine mem_iUnion₂.mpr ⟨τn, ?_, hx⟩
    exact ⟨N.prod1 f₁, N.prod2 f₂,
      Or.inl (by unfold QMACSystem.IsProd1; congr 1; funext t; exact (N.marg1_prod1 f₁ t).symm), rfl⟩
  · -- `dist q q' ≤ √((q.1 - q'.1)² + (q.2 - q'.2)²) ≤ √2 * (ε / 2) < ε`
    have hmax : dist q q' ≤ Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      apply max_le
      · calc |q.1 - q'.1| = Real.sqrt ((q.1 - q'.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.2 - q'.2)])
      · calc |q.2 - q'.2| = Real.sqrt ((q.2 - q'.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.1 - q'.1)])
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    calc dist q q' ≤ Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) := hmax
      _ ≤ Real.sqrt 2 * (ε / 2) := hq'_dist
      _ < 2 * (ε / 2) := by nlinarith
      _ = ε := by ring

/-- `𝒞_Q^{1-prod}(𝒩) ⊆ 𝒞_Q(𝒩)` always. -/
theorem OneSidedCQ_subset_CQ (N : QMACSystem) : N.OneSidedCQ ⊆ N.CQ := by
  refine closure_mono (iUnion₂_mono fun n _ => ?_)
  refine image_mono (closure_mono (convexHull_mono (iUnion₂_mono' fun τ hτ => ?_)))
  rcases hτ with ⟨ρ₁, ρ₂, _, rfl⟩
  exact ⟨N.triple n ρ₁ ρ₂, ⟨ρ₁, ρ₂, rfl⟩, Subset.rfl⟩

/-- **Lemma 2(1) (`lem:qts-props`)**: For every degradable QMAC `𝒩`, `𝒬_TS⁽¹⁾(𝒩)` is compact,
    convex, and satisfies `𝒬_TS⁽¹⁾(𝒩) ⊆ 𝒞_Q(𝒩)`. -/
theorem lemma2_part1_QTS_compact_convex_achievable (N : QMACSystem) (hdeg : N.IsDegradable)
    (inp : QMACQuantumEntropyInputs N) :
    IsCompact N.QTS ∧ Convex ℝ N.QTS ∧ N.QTS ⊆ N.CQ :=
  ⟨isCompact_QTSRegion inp.T1_compact,
   convex_QTSRegion N.T1,
   (QTS_subset_OneSidedCQ N hdeg inp).trans (OneSidedCQ_subset_CQ N)⟩

/-! ### Lemma 2(2) / Appendix A: Continuity Modulus and Finite-Polytope Computability -/

/-- `x ↦ negPLogP x` tends to `0` as `x → 0` from the right. -/
lemma tendsto_negPLogP_zero : Tendsto negPLogP (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Tendsto (fun x : ℝ => 2 * Real.sqrt x / Real.log 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun x : ℝ => 2 * Real.sqrt x / Real.log 2) :=
      (continuous_const.mul Real.continuous_sqrt).div_const _
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    simp only [negPLogP, not_le.mpr hx.1, ↓reduceIte, log2]
    have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.1]) (div_nonpos_of_nonpos_of_nonneg hlog_neg hlog2_pos.le)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    simp only [negPLogP, not_le.mpr hx.1, ↓reduceIte, log2]
    have hsq : Real.sqrt x > 0 := Real.sqrt_pos.mpr hx.1
    have h1 : -Real.log x = 2 * Real.log (1 / Real.sqrt x) := by
      rw [Real.log_div one_ne_zero hsq.ne', Real.log_one, zero_sub, Real.log_sqrt hx.1.le]; ring
    have h2 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x := by
      have := Real.log_le_sub_one_of_pos (div_pos one_pos hsq); linarith
    have h3 : -x * Real.log x ≤ 2 * Real.sqrt x := by
      calc -x * Real.log x = x * (-Real.log x) := by ring
        _ = x * (2 * Real.log (1 / Real.sqrt x)) := by rw [h1]
        _ ≤ x * (2 * (1 / Real.sqrt x)) := mul_le_mul_of_nonneg_left (by linarith) hx.1.le
        _ = 2 * Real.sqrt x := by
            have := Real.sq_sqrt hx.1.le; field_simp [hsq.ne']; linarith
    calc -x * (Real.log x / Real.log 2) = (-x * Real.log x) / Real.log 2 := by ring
      _ ≤ 2 * Real.sqrt x / Real.log 2 := div_le_div_of_nonneg_right h3 hlog2_pos.le

/-- `x ↦ binaryEntropy x` tends to `0` as `x → 0` from the right. -/
lemma tendsto_binaryEntropy_zero : Tendsto binaryEntropy (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h1 : Tendsto negPLogP (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_negPLogP_zero
  have h2 : Tendsto (fun x : ℝ => negPLogP (1 - x)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Tendsto (fun x : ℝ => -(1 - x) * log2 (1 - x)) (nhds 0) (nhds 0) := by
      have hsub : ContinuousAt (fun x : ℝ => -(1 - x) * (Real.log (1 - x) / Real.log 2)) 0 := by
        apply ContinuousAt.mul
        · exact (continuous_const.sub continuous_id).neg.continuousAt
        · apply ContinuousAt.div
          · exact (Real.continuousAt_log (by norm_num)).comp
              (continuous_const.sub continuous_id).continuousAt
          · exact continuousAt_const
          · exact ne_of_gt (Real.log_pos (by norm_num))
      simpa [log2] using hsub.tendsto
    have hnhds : Tendsto (fun x : ℝ => -(1 - x) * log2 (1 - x)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      hcont.mono_left nhdsWithin_le_nhds
    refine hnhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    have hpos : 0 < 1 - x := by linarith [hx.2]
    simp only [negPLogP, not_le.mpr hpos, ↓reduceIte]
  have hsum : Tendsto (fun x : ℝ => negPLogP x + negPLogP (1 - x))
      (nhdsWithin 0 (Ioi 0)) (nhds (0 + 0)) := h1.add h2
  rw [add_zero] at hsum
  exact hsum

/-- The Winter continuity modulus `ω(δ)` tends to `0` as `δ ↓ 0`. -/
theorem tendsto_winterModulus_zero (d1 d2 : ℕ) :
    Tendsto (winterModulus d1 d2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hr : Tendsto (fun δ : ℝ => 2 * Real.sqrt (2 * δ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun δ : ℝ => 2 * Real.sqrt (2 * δ)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun δ : ℝ => 2 * (2 * Real.sqrt (2 * δ)) * log2 ((d1 * d2 : ℕ) : ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (hr.const_mul 2).mul_const (log2 ((d1 * d2 : ℕ) : ℝ))
  have hratio_gt : Tendsto (fun δ : ℝ => 2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ)))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hden : Tendsto (fun δ : ℝ => 1 + 2 * Real.sqrt (2 * δ)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr
      have hdiv : Tendsto (fun δ : ℝ => 2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ)))
          (nhdsWithin 0 (Ioi 0)) (nhds (0 / 1)) := hr.div hden (by norm_num)
      simpa using hdiv
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδpos : 0 < δ := hδ
      have hrpos : 0 < 2 * Real.sqrt (2 * δ) := by positivity
      exact div_pos hrpos (add_pos one_pos hrpos)
  have hterm2 : Tendsto
      (fun δ : ℝ => (1 + 2 * Real.sqrt (2 * δ)) *
        binaryEntropy (2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ))))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hden : Tendsto (fun δ : ℝ => 1 + 2 * Real.sqrt (2 * δ)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr
    simpa using hden.mul (tendsto_binaryEntropy_zero.comp hratio_gt)
  have htot : Tendsto (winterModulus d1 d2) (nhdsWithin 0 (Ioi 0)) (nhds (0 + 0)) :=
    hterm1.add hterm2
  rw [add_zero] at htot
  exact htot

/-- Convex-hull transfer of `ℓ_∞` approximation between two sets of rate triples. -/
lemma convexHull_linf_approx {A B : Set RateTriple} {a : ℝ} (ha : 0 ≤ a)
    (happrox : ∀ τ ∈ A, ∃ τ' ∈ B,
      |τ.1 - τ'.1| ≤ a ∧ |τ.2.1 - τ'.2.1| ≤ a ∧ |τ.2.2 - τ'.2.2| ≤ a) :
    ∀ τ ∈ convexHull ℝ A, ∃ τ' ∈ convexHull ℝ B,
      |τ.1 - τ'.1| ≤ a ∧ |τ.2.1 - τ'.2.1| ≤ a ∧ |τ.2.2 - τ'.2.2| ≤ a := by
  intro τ hτ
  rw [convexHull_eq] at hτ
  rcases hτ with ⟨ι, t, w, z, hw0, hw1, hz, hcomb⟩
  have hchoice : ∀ i : ι, ∃ τ' : RateTriple,
      (i ∈ t → τ' ∈ B ∧ |((z i).1 - τ'.1)| ≤ a ∧ |((z i).2.1 - τ'.2.1)| ≤ a ∧
        |((z i).2.2 - τ'.2.2)| ≤ a) := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨τ', hτ'B, h1, h2, h12⟩ := happrox (z i) (hz i hi)
      exact ⟨τ', fun _ => ⟨hτ'B, h1, h2, h12⟩⟩
    · exact ⟨(0, 0, 0), fun h => absurd h hi⟩
  choose z' hz' using hchoice
  refine ⟨t.centerMass w z', ?_, ?_⟩
  · rw [convexHull_eq]
    exact ⟨ι, t, w, z', hw0, hw1, fun i hi => (hz' i hi).1, rfl⟩
  · rw [← hcomb, t.centerMass_eq_of_sum_1 z hw1, t.centerMass_eq_of_sum_1 z' hw1]
    have hcoord : ∀ (proj : RateTriple → ℝ)
        (hb : ∀ i ∈ t, |proj (z i) - proj (z' i)| ≤ a),
        |∑ i ∈ t, w i * proj (z i) - ∑ i ∈ t, w i * proj (z' i)| ≤ a := by
      intro proj hb
      rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ t, (w i * proj (z i) - w i * proj (z' i))|
          ≤ ∑ i ∈ t, |w i * proj (z i) - w i * proj (z' i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ t, w i * |proj (z i) - proj (z' i)| := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 i hi)]
        _ ≤ ∑ i ∈ t, w i * a :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hw0 i hi)
        _ = a := by rw [← Finset.sum_mul, hw1, one_mul]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨hcoord (fun x => x.1) (fun i hi => (hz' i hi).2.1),
           hcoord (fun x => x.2.1) (fun i hi => (hz' i hi).2.2.1),
           hcoord (fun x => x.2.2) (fun i hi => (hz' i hi).2.2.2)⟩

lemma winterModulus_nonneg (N : QMACSystem) (δ : ℝ) :
    0 ≤ winterModulus N.d1 N.d2 δ := by
  unfold winterModulus
  have hr0 : 0 ≤ 2 * Real.sqrt (2 * δ) := by positivity
  have hd12 : (1 : ℝ) ≤ ((N.d1 * N.d2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos N.hd1 N.hd2
  have hlog0 : 0 ≤ log2 ((N.d1 * N.d2 : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hd12) (Real.log_nonneg (by norm_num))
  have h1 : 0 ≤ 1 + 2 * Real.sqrt (2 * δ) := by linarith
  have hb0 : 0 ≤ binaryEntropy (2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ))) := by
    unfold binaryEntropy negPLogP
    have h0 : 0 ≤ 2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ)) := div_nonneg hr0 h1
    have hle1 : 2 * Real.sqrt (2 * δ) / (1 + 2 * Real.sqrt (2 * δ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ (if x ≤ 0 then 0 else -x * log2 x) := by
      intro x hx0 hx1
      split_ifs with h
      · exact le_rfl
      · push Not at h
        have hlx : log2 x ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx0 hx1)
            (Real.log_nonneg (by norm_num))
        nlinarith
    exact add_nonneg (hneg _ h0 hle1) (hneg _ (by linarith) (by linarith))
  exact add_nonneg (mul_nonneg (by positivity) hlog0) (mul_nonneg h1 hb0)

/-- Compactness yields a finite net of *actual* triples. This is an
existence result only. Obtaining it from a rational channel description
with an effective error bound is a separate algorithmic task. -/
noncomputable def finite_net_of_compact (N : QMACSystem) (hdeg : N.IsDegradable)
    (inp : QMACQuantumEntropyInputs N) : QTSContinuityInputs N where
  finite_net_approx := by
    classical
    intro δ η _ _ hη
    obtain ⟨t, hsub, hfin, hcover⟩ := inp.T1_compact.finite_cover_balls hη
    refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨x,y,rfl⟩ := hsub (hfin.mem_toFinset.mp hτ)
      exact inp.degradable_nonneg hdeg 1 x y
    · intro τ hτ
      obtain ⟨u, hu, hd⟩ := Set.mem_iUnion₂.mp (hcover hτ)
      refine ⟨u, hfin.mem_toFinset.mpr hu, ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
        Real.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have hh : η ≤ winterModulus N.d1 N.d2 δ + η := le_add_of_nonneg_left (winterModulus_nonneg N δ)
      exact ⟨hd.1.le.trans hh, hd.2.1.le.trans hh, hd.2.2.le.trans hh⟩
    · intro τ hτ
      exact ⟨τ, hsub (hfin.mem_toFinset.mp hτ), by simp [hη.le]⟩

/-- **Lemma 2(2) (`lem:qts-props`, Appendix A)**: For every degradable QMAC `𝒩` with
    `QMACQuantumEntropyInputs`, and every `ε > 0`, there exists a
    finite set `T_hat : Finset RateTriple` whose induced finite polytope
    `Q̂ = QTSRegion (T_hat : Set RateTriple)` approximates `𝒬_TS⁽¹⁾(𝒩)` within Euclidean
    Hausdorff distance `≤ ε`. -/
theorem lemma2_part2_QTS_computable (N : QMACSystem) (hdeg : N.IsDegradable)
    (inp : QMACQuantumEntropyInputs N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T_hat : Finset RateTriple),
      let Q_hat : Set (ℝ × ℝ) := QTSRegion (T_hat : Set RateTriple)
      (∀ q ∈ N.QTS, ∃ q' ∈ Q_hat, Real.sqrt ((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) ≤ ε) ∧
      (∀ q' ∈ Q_hat, ∃ q ∈ N.QTS, Real.sqrt ((q'.1 - q.1) ^ 2 + (q'.2 - q.2) ^ 2) ≤ ε) := by
  let cinp := finite_net_of_compact N hdeg inp
  have htarget : 0 < ε / (2 * Real.sqrt 2) := by positivity
  -- Choose `δ ∈ (0, 1/8]` with `winterModulus N.d1 N.d2 δ ≤ ε / (2 * √2)`.
  have hlim := tendsto_winterModulus_zero N.d1 N.d2
  have hmem : Iio (ε / (2 * Real.sqrt 2)) ∈ nhds (0 : ℝ) := Iio_mem_nhds htarget
  have hpre : (winterModulus N.d1 N.d2) ⁻¹' Iio (ε / (2 * Real.sqrt 2)) ∈ nhdsWithin 0 (Ioi 0) :=
    hlim hmem
  rw [Metric.mem_nhdsWithin_iff] at hpre
  rcases hpre with ⟨ρ, hρ_pos, hρ_sub⟩
  let δ : ℝ := min (1 / 8) (ρ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_in : δ ∈ Metric.ball (0 : ℝ) ρ ∩ Ioi 0 := by
    refine ⟨?_, hδ_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hwm_lt : winterModulus N.d1 N.d2 δ < ε / (2 * Real.sqrt 2) := hρ_sub hδ_in
  let η : ℝ := ε / (2 * Real.sqrt 2)
  have hη_pos : 0 < η := htarget
  obtain ⟨T_hat, hT_nn, happrox_fwd, happrox_bwd⟩ := cinp.finite_net_approx δ η hδ_pos hδ_le hη_pos
  refine ⟨T_hat, ?_, ?_⟩
  · -- Forward direction: every `q ∈ N.QTS` is within `√2 * (ω(δ) + η) ≤ ε` of `Q_hat`.
    intro q hq
    rcases mem_iUnion₂.mp hq with ⟨τ, hτ, hqp⟩
    let a : ℝ := winterModulus N.d1 N.d2 δ + η
    have ha_nonneg : 0 ≤ a := by
      have hwm_nn := winterModulus_nonneg N δ
      linarith
    have ha_le : Real.sqrt 2 * a ≤ ε := by
      have h1 : a ≤ ε / Real.sqrt 2 := by
        dsimp only [a, η]
        have : ε / (2 * Real.sqrt 2) + ε / (2 * Real.sqrt 2) = ε / Real.sqrt 2 := by ring
        linarith
      calc Real.sqrt 2 * a ≤ Real.sqrt 2 * (ε / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    obtain ⟨τ_hat, hτ_hat_mem, h1, h2, h12⟩ :=
      convexHull_linf_approx ha_nonneg (fun τ hτ => by
        obtain ⟨τ', hτ'm, h1', h2', h12'⟩ := happrox_fwd τ hτ
        exact ⟨τ', Finset.mem_coe.mpr hτ'm, h1', h2', h12'⟩) τ hτ
    -- Every element of `convexHull ℝ T_hat` is nonnegative.
    have hτ_hat_nn : τ_hat.Nonneg := by
      have hsub : convexHull ℝ (T_hat : Set RateTriple) ⊆ { x : RateTriple | x.Nonneg } := by
        refine convexHull_min (fun x hx => hT_nn x (Finset.mem_coe.mp hx)) ?_
        intro x hx y hy u v hu hv _
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · nlinarith [hx.1, hy.1]
        · nlinarith [hx.2.1, hy.2.1]
        · nlinarith [hx.2.2, hy.2.2]
      exact hsub hτ_hat_mem
    obtain ⟨hq'_mem, hq'_dist⟩ := pentagon_perturb ha_nonneg hqp hτ_hat_nn h1 h2 h12
    exact ⟨(max (q.1 - a) 0, max (q.2 - a) 0),
           mem_iUnion₂.mpr ⟨τ_hat, hτ_hat_mem, hq'_mem⟩,
           hq'_dist.trans ha_le⟩
  · -- Backward direction: every `q' ∈ Q_hat` is within `√2 * η = ε / 2 ≤ ε` of `N.QTS`.
    intro q' hq'
    rcases mem_iUnion₂.mp hq' with ⟨τ_hat, hτ_hat, hq'p⟩
    obtain ⟨τ, hτ_mem, h1, h2, h12⟩ :=
      convexHull_linf_approx hη_pos.le (fun τ' hτ' => by
        obtain ⟨τ₀, hτ₀m, h1', h2', h12'⟩ := happrox_bwd τ' (Finset.mem_coe.mp hτ')
        exact ⟨τ₀, hτ₀m, by rwa [abs_sub_comm], by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩)
        τ_hat hτ_hat
    have hτ_nn : τ.Nonneg := by
      have hsub : convexHull ℝ N.T1 ⊆ { x : RateTriple | x.Nonneg } := by
        refine convexHull_min (fun x hx => by
          rcases hx with ⟨ρ₁, ρ₂, rfl⟩
          exact inp.degradable_nonneg hdeg 1 ρ₁ ρ₂) ?_
        intro x hx y hy u v hu hv _
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · nlinarith [hx.1, hy.1]
        · nlinarith [hx.2.1, hy.2.1]
        · nlinarith [hx.2.2, hy.2.2]
      exact hsub hτ_mem
    obtain ⟨hq_mem, hq_dist⟩ := pentagon_perturb hη_pos.le hq'p hτ_nn h1 h2 h12
    have hη_le : Real.sqrt 2 * η ≤ ε := by
      dsimp only [η]
      have hsq : Real.sqrt 2 * (ε / (2 * Real.sqrt 2)) = ε / 2 := by
        have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hne]
      linarith
    exact ⟨(max (q'.1 - η) 0, max (q'.2 - η) 0),
           mem_iUnion₂.mpr ⟨τ, hτ_mem, hq_mem⟩,
           hq_dist.trans hη_le⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
